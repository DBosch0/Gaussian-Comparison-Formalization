# Non-convex gradient descent via the causal MSR formulation + frozen interpolation.
#   GD:  w_{t+1} = w_t - eta r'(w_t) - eta X^T l'(X w_t; y),  t=0..M-1,  w_0 ~ N(0,s0^2)
#   non-convex double-well regulariser r(w)=lam/2 w^2 - a log cosh(b w)  (r''(0)=lam-a b^2<0)
#   non-convex Cauchy loss l(z;y)=log(1+(z-y)^2/2)
# Frozen path (stationary point = explicit causal recursion, duals vanish):
#   z_t     = sqrt(s) (X w_t)_i + sqrt(1-s) zeta_{i,t} - (1-s) sum_{t'<t} Gw[t,t'] u_{i,t'}          (L-rows)
#   u_t     = eta l'(z_t; y_i)
#   w_{t+1} = w_t - eta r'(w_t) - sqrt(s) (X^T u_t)_j - sqrt(1-s) xi_{j,t} - (1-s) alpha sum_{t'<=t} Gu[t,t'] w_{j,t'}   (R-rows)
# with zeta ~ N(0,C_w), xi ~ N(0, alpha C_u), Gw[t,t']=E dw_t/d(kick on w_{t'+1}), Gu[t,t']=E du_t/d(kick on z_{t'}) (DMFT fixed point).
import sys, numpy as np, time
M=int(sys.argv[1]) if len(sys.argv)>1 else 6
eta,alpha,lam,a_,b_,sig,s0=0.2,2.0,0.5,1.0,1.5,0.5,0.5
rp =lambda w: lam*w-a_*b_*np.tanh(b_*w)
rpp=lambda w: lam-a_*b_*b_/np.cosh(b_*w)**2
lp =lambda z,y: (z-y)/(1+(z-y)**2/2)
lpp=lambda z,y: (1-(z-y)**2/2)/(1+(z-y)**2/2)**2
lval=lambda z,y: np.log(1+(z-y)**2/2)
def msqrt(C):
    w,V=np.linalg.eigh((C+C.T)/2); return V*np.sqrt(np.clip(w,0,None))
# ------------------------------------------------------------------ DMFT fixed point (decoupled rows)
def rowL(zeta,y,Gw):
    N=len(y); z=np.zeros((N,M)); u=np.zeros((N,M))
    for t in range(M):
        z[:,t]=zeta[:,t]-u[:,:t]@Gw[t,:t]; u[:,t]=eta*lp(z[:,t],y)
    return z,u
def rowR(xi,w0,Gu):
    N=len(w0); w=np.zeros((N,M+1)); w[:,0]=w0
    for t in range(M):
        w[:,t+1]=w[:,t]-eta*rp(w[:,t])-xi[:,t]-alpha*(w[:,:t+1]@Gu[t,:t+1])
    return w
def respL(z,u,y,Gw):          # Gu[t,t'] = E du_t / d(kick on z_t')
    N=len(y); G=np.zeros((M,M))
    for tp in range(M):
        dz=np.zeros((N,M)); du=np.zeros((N,M))
        for t in range(tp,M):
            dz[:,t]=(1.0 if t==tp else 0.0)-du[:,:t]@Gw[t,:t]; du[:,t]=eta*lpp(z[:,t],y)*dz[:,t]
        G[:,tp]=du.mean(0)
    return G
def respR(w,Gu):              # Gw[t,t'] = E dw_t / d(kick on w_{t'+1})
    N=len(w); G=np.zeros((M,M))
    for tp in range(M):
        dw=np.zeros((N,M+1)); dw[:,tp+1]=1.0
        for t in range(tp+1,M):
            dw[:,t+1]=dw[:,t]-eta*rpp(w[:,t])*dw[:,t]-alpha*(dw[:,:t+1]@Gu[t,:t+1])
        G[:,tp]=dw[:,:M].mean(0)
    return G
def solve_dmft(N=200000,seed=0):
    rng=np.random.default_rng(seed); ZL=rng.standard_normal((N,M)); ZR=rng.standard_normal((N,M))
    y=sig*rng.standard_normal(N); w0=s0*rng.standard_normal(N)
    Cw=np.eye(M)*s0**2; Cu=np.zeros((M,M)); Gw=np.zeros((M,M)); Gu=np.zeros((M,M))
    for it in range(4*M+4):
        z,u=rowL(ZL@msqrt(Cw).T,y,Gw); w=rowR(ZR@msqrt(alpha*Cu).T,w0,Gu)
        Gu_n=respL(z,u,y,Gw); Gw_n=respR(w,Gu)
        Cw_n=w[:,:M].T@w[:,:M]/N; Cu_n=u.T@u/N
        dif=max(abs(Cw_n-Cw).max(),abs(Cu_n-Cu).max(),abs(Gw_n-Gw).max(),abs(Gu_n-Gu).max())
        Cw,Cu,Gw,Gu=Cw_n,Cu_n,Gw_n,Gu_n
        if dif<1e-12: break
    return dict(Cw=Cw,Cu=Cu,Gw=Gw,Gu=Gu,w=w,z=z,u=u,y=y,dif=dif,it=it)
# ------------------------------------------------------------------ finite-n frozen path
def path(X,y,w0,zeta,xi,s,D,kick=None):
    n,p=X.shape; z=np.zeros((n,M)); u=np.zeros((n,M)); w=np.zeros((p,M+1)); w[:,0]=w0
    dz=np.zeros((n,M)); du=np.zeros((n,M)); dw=np.zeros((p,M+1))
    for t in range(M):
        z[:,t]=np.sqrt(s)*X@w[:,t]+np.sqrt(1-s)*zeta[:,t]-(1-s)*u[:,:t]@D['Gw'][t,:t]; u[:,t]=eta*lp(z[:,t],y)
        if kick is not None:
            dz[:,t]=np.sqrt(s)*X@dw[:,t]-(1-s)*du[:,:t]@D['Gw'][t,:t]+(kick[1] if kick[0]=='z' and kick[2]==t else 0); du[:,t]=eta*lpp(z[:,t],y)*dz[:,t]
        w[:,t+1]=w[:,t]-eta*rp(w[:,t])-np.sqrt(s)*X.T@u[:,t]-np.sqrt(1-s)*xi[:,t]-(1-s)*alpha*(w[:,:t+1]@D['Gu'][t,:t+1])
        if kick is not None:
            dw[:,t+1]=dw[:,t]-eta*rpp(w[:,t])*dw[:,t]-np.sqrt(s)*X.T@du[:,t]-(1-s)*alpha*(dw[:,:t+1]@D['Gu'][t,:t+1])+(kick[1] if kick[0]=='w' and kick[2]==t else 0)
    return z,u,w,dz,du,dw
def run(p,seed,D):
    n=int(alpha*p); rng=np.random.default_rng(10000+seed)
    X=rng.standard_normal((n,p))/np.sqrt(p); y=sig*rng.standard_normal(n); w0=s0*rng.standard_normal(p)
    zeta=rng.standard_normal((n,M))@msqrt(D['Cw']).T; xi=rng.standard_normal((p,M))@msqrt(alpha*D['Cu']).T
    rad_p=rng.choice([-1.0,1.0],p); rad_n=rng.choice([-1.0,1.0],n)
    out={}
    for s in [0.0,1.0]:
        z,u,w,_,_,_=path(X,y,w0,zeta,xi,s,D)
        Gw=np.zeros((M,M)); Gu=np.zeros((M,M))                 # Hutchinson estimates of the normalised responses
        for tp in range(M):
            _,_,_,_,_,dw=path(X,y,w0,zeta,xi,s,D,kick=('w',rad_p,tp)); Gw[:,tp]=(dw[:,:M]*rad_p[:,None]).mean(0)
            _,_,_,dz,du,_=path(X,y,w0,zeta,xi,s,D,kick=('z',rad_n,tp)); Gu[:,tp]=(du*rad_n[:,None]).mean(0)
        wM=w[:,M]
        out[s]=dict(Cw=w[:,:M].T@w[:,:M]/p,Cu=u.T@u/n,Gw=Gw,Gu=Gu,
            obs=dict(abs_wM=np.abs(wM).mean(), wM2=(wM**2).mean(), signflip=np.mean(wM*w0<0), trainloss=lval(z[:,M-1],y).mean(),
                     nonconvex_frac=np.mean((rpp(w[:,:M])<0).any(1)), Xw2=np.sum((X@wM)**2)/n))
    return out
if __name__=="__main__":
    ps=[int(a) for a in sys.argv[2].split(',')]; nseed=int(sys.argv[3])
    t0=time.time(); D=solve_dmft(); print("M=%d eta=%g | DMFT fixed point in %d iterations (%.0fs), dif=%.1e | r''(0)=%.2f, loss non-convex | DMFT predictions: E|w_M|=%.4f E w_M^2=%.4f P(sign flip)=%.4f train loss=%.4f"%(
        M,eta,D['it'],time.time()-t0,D['dif'],rpp(0.0),np.abs(D['w'][:,M]).mean(),(D['w'][:,M]**2).mean(),np.mean(D['w'][:,M]*D['w'][:,0]<0),lval(D['z'][:,M-1],D['y']).mean()),flush=True)
    print("   causality check: max|Gw upper/diag| = %.1e  max|Gu strictly upper| = %.1e"%(np.abs(np.triu(D['Gw'])).max(),np.abs(np.triu(D['Gu'],1)).max()))
    for p in ps:
        t0=time.time(); R=[run(p,s,D) for s in range(nseed)]
        def drift(key,ref):
            d=np.array([(r[1.0][key]-r[0.0][key]).ravel() for r in R]); m=d.mean(0); e=d.std(0)/np.sqrt(len(R)); i=np.abs(m).argmax()
            return abs(m[i])/np.abs(ref).max(), e[i]/np.abs(ref).max()
        print("p=%4d (%d seeds, %.0fs): rel. drift  C_w %.4f+-%.4f  C_u %.4f+-%.4f  G_w %.4f+-%.4f  G_u %.4f+-%.4f"%(p,nseed,time.time()-t0,
            *drift('Cw',D['Cw']),*drift('Cu',D['Cu']),*drift('Gw',D['Gw']),*drift('Gu',D['Gu'])),flush=True)
        for key in R[0][1.0]['obs']:
            a=np.array([r[1.0]['obs'][key]-r[0.0]['obs'][key] for r in R]); m1=np.mean([r[1.0]['obs'][key] for r in R])
            print("      obs %-15s E[zeta(x1)]=%+.5f   E[zeta(x1)-zeta(x0)] = %+.5f +- %.5f  (%.1f sigma)"%(key,m1,a.mean(),a.std()/np.sqrt(len(R)),abs(a.mean())/(a.std()/np.sqrt(len(R))+1e-15)),flush=True)
