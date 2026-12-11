# Masked (stochastic) gradient descent via the causal MSR formulation + frozen interpolation.
#   Data at step t: M_t o X with a rank-one 0/1 mask M_t = s_t c_t^T (s_t: minibatch of samples, c_t: subset of features).
#   SGD:  w_{t+1} = w_t - eta r'(w_t) - (eta/b) (M_t o X)^T l'((M_t o X) w_t; y)
#               = w_t - eta r'(w_t) - c_t o g_t,   g_t = X^T u_t,  u_t = (eta/b) s_t o l'(z_t; y),  z_t = X v_t,  v_t = c_t o w_t.
#   Masks: s_{t,i} ~ Bernoulli(b), c_{t,j} ~ Bernoulli(q), i.i.d., independent of X; they enter only as row inputs.
#   Same non-convex model as msrgd.py: double-well r(w)=lam/2 w^2 - a log cosh(b w), Cauchy loss l(z;y)=log(1+(z-y)^2/2).
# Frozen path (stationary point = explicit causal recursion, duals vanish):
#   z_t     = sqrt(s) (X v_t)_i + sqrt(1-s) zeta_{i,t} - (1-s) sum_{t'<t} Gv[t,t'] u_{i,t'}                    (L-rows)
#   g_t     = sqrt(s) (X^T u_t)_j + sqrt(1-s) xi_{j,t} + (1-s) alpha sum_{t'<=t} Gu[t,t'] v_{j,t'}              (R-rows)
# with zeta ~ N(0,C_v), xi ~ N(0, alpha C_u), Gv[t,t'] = E c_t c_t' dw_t/d(kick on w_{t'+1}), Gu[t,t'] = E du_t/d(kick on z_t').
# Usage: python3 msrsgd.py M b q p1,p2,... nseed      (b = batch fraction, q = feature-keep fraction; b=q=1 is msrgd.py)
import sys, numpy as np, time
M=int(sys.argv[1]) if len(sys.argv)>1 else 6
bfrac=float(sys.argv[2]) if len(sys.argv)>2 else 0.5
qfrac=float(sys.argv[3]) if len(sys.argv)>3 else 1.0
eta,alpha,lam,a_,b_,sig,s0=0.2,2.0,0.5,1.0,1.5,0.5,0.5
rp =lambda w: lam*w-a_*b_*np.tanh(b_*w)
rpp=lambda w: lam-a_*b_*b_/np.cosh(b_*w)**2
lp =lambda z,y: (z-y)/(1+(z-y)**2/2)
lpp=lambda z,y: (1-(z-y)**2/2)/(1+(z-y)**2/2)**2
lval=lambda z,y: np.log(1+(z-y)**2/2)
def msqrt(C):
    w,V=np.linalg.eigh((C+C.T)/2); return V*np.sqrt(np.clip(w,0,None))
def masks(rng,N,frac): return (rng.random((N,M))<frac).astype(float)
# ------------------------------------------------------------------ DMFT fixed point (decoupled rows)
def rowL(zeta,y,S,Gv):
    N=len(y); z=np.zeros((N,M)); u=np.zeros((N,M))
    for t in range(M):
        z[:,t]=zeta[:,t]-u[:,:t]@Gv[t,:t]; u[:,t]=(eta/bfrac)*S[:,t]*lp(z[:,t],y)
    return z,u
def rowR(xi,w0,C,Gu):
    N=len(w0); w=np.zeros((N,M+1)); v=np.zeros((N,M)); w[:,0]=w0
    for t in range(M):
        v[:,t]=C[:,t]*w[:,t]
        g=xi[:,t]+alpha*(v[:,:t+1]@Gu[t,:t+1])
        w[:,t+1]=w[:,t]-eta*rp(w[:,t])-C[:,t]*g
    return w,v
def respL(z,y,S,Gv):          # Gu[t,t'] = E du_t / d(kick on z_t')
    N=len(y); G=np.zeros((M,M))
    for tp in range(M):
        dz=np.zeros((N,M)); du=np.zeros((N,M))
        for t in range(tp,M):
            dz[:,t]=(1.0 if t==tp else 0.0)-du[:,:t]@Gv[t,:t]; du[:,t]=(eta/bfrac)*S[:,t]*lpp(z[:,t],y)*dz[:,t]
        G[:,tp]=du.mean(0)
    return G
def respR(w,C,Gu):            # Gv[t,t'] = E c_t c_t' dw_t / d(kick on w_{t'+1})
    N=len(w); G=np.zeros((M,M))
    for tp in range(M):
        dw=np.zeros((N,M+1)); dv=np.zeros((N,M)); dw[:,tp+1]=1.0
        for t in range(tp+1,M):
            dv[:,t]=C[:,t]*dw[:,t]
            dw[:,t+1]=dw[:,t]-eta*rpp(w[:,t])*dw[:,t]-C[:,t]*alpha*(dv[:,:t+1]@Gu[t,:t+1])
        dv[:,M-1]=C[:,M-1]*dw[:,M-1]
        G[:,tp]=(C[:,[tp]]*C[:,:M]*dw[:,:M]).mean(0)
    return G
def solve_dmft(N=200000,seed=0):
    rng=np.random.default_rng(seed); ZL=rng.standard_normal((N,M)); ZR=rng.standard_normal((N,M))
    y=sig*rng.standard_normal(N); w0=s0*rng.standard_normal(N); S=masks(rng,N,bfrac); C=masks(rng,N,qfrac)
    Cv=np.diag(qfrac*np.ones(M))*s0**2; Cu=np.zeros((M,M)); Gv=np.zeros((M,M)); Gu=np.zeros((M,M))
    for it in range(4*M+4):
        z,u=rowL(ZL@msqrt(Cv).T,y,S,Gv); w,v=rowR(ZR@msqrt(alpha*Cu).T,w0,C,Gu)
        Gu_n=respL(z,y,S,Gv); Gv_n=respR(w,C,Gu)
        Cv_n=v.T@v/N; Cu_n=u.T@u/N
        dif=max(abs(Cv_n-Cv).max(),abs(Cu_n-Cu).max(),abs(Gv_n-Gv).max(),abs(Gu_n-Gu).max())
        Cv,Cu,Gv,Gu=Cv_n,Cu_n,Gv_n,Gu_n
        if dif<1e-12: break
    return dict(Cv=Cv,Cu=Cu,Gv=Gv,Gu=Gu,w=w,z=z,u=u,y=y,dif=dif,it=it)
# ------------------------------------------------------------------ finite-n frozen path
def path(X,y,w0,S,C,zeta,xi,s,D,kick=None):
    n,p=X.shape; z=np.zeros((n,M)); u=np.zeros((n,M)); w=np.zeros((p,M+1)); v=np.zeros((p,M)); w[:,0]=w0
    dz=np.zeros((n,M)); du=np.zeros((n,M)); dw=np.zeros((p,M+1)); dv=np.zeros((p,M))
    for t in range(M):
        v[:,t]=C[:,t]*w[:,t]
        z[:,t]=np.sqrt(s)*X@v[:,t]+np.sqrt(1-s)*zeta[:,t]-(1-s)*u[:,:t]@D['Gv'][t,:t]; u[:,t]=(eta/bfrac)*S[:,t]*lp(z[:,t],y)
        g=np.sqrt(s)*X.T@u[:,t]+np.sqrt(1-s)*xi[:,t]+(1-s)*alpha*(v[:,:t+1]@D['Gu'][t,:t+1])
        w[:,t+1]=w[:,t]-eta*rp(w[:,t])-C[:,t]*g
        if kick is not None:
            dv[:,t]=C[:,t]*dw[:,t]
            dz[:,t]=np.sqrt(s)*X@dv[:,t]-(1-s)*du[:,:t]@D['Gv'][t,:t]+(kick[1] if kick[0]=='z' and kick[2]==t else 0)
            du[:,t]=(eta/bfrac)*S[:,t]*lpp(z[:,t],y)*dz[:,t]
            dg=np.sqrt(s)*X.T@du[:,t]+(1-s)*alpha*(dv[:,:t+1]@D['Gu'][t,:t+1])
            dw[:,t+1]=dw[:,t]-eta*rpp(w[:,t])*dw[:,t]-C[:,t]*dg+(kick[1]*C[:,t] if kick[0]=='w' and kick[2]==t else 0)
    return z,u,w,v,dz,du,dw,dv
def run(p,seed,D):
    n=int(alpha*p); rng=np.random.default_rng(10000+seed)
    X=rng.standard_normal((n,p))/np.sqrt(p); y=sig*rng.standard_normal(n); w0=s0*rng.standard_normal(p)
    S=masks(rng,n,bfrac); C=masks(rng,p,qfrac)
    zeta=rng.standard_normal((n,M))@msqrt(D['Cv']).T; xi=rng.standard_normal((p,M))@msqrt(alpha*D['Cu']).T
    rad_p=rng.choice([-1.0,1.0],p); rad_n=rng.choice([-1.0,1.0],n)
    out={}
    for s in [0.0,1.0]:
        z,u,w,v,_,_,_,_=path(X,y,w0,S,C,zeta,xi,s,D)
        Gv=np.zeros((M,M)); Gu=np.zeros((M,M))                 # Hutchinson estimates of the normalised responses
        for tp in range(M):
            *_,dw,dv=path(X,y,w0,S,C,zeta,xi,s,D,kick=('w',rad_p,tp)); Gv[:,tp]=(C[:,:M]*dw[:,:M]*rad_p[:,None]).mean(0)
            _,_,_,_,dz,du,_,_=path(X,y,w0,S,C,zeta,xi,s,D,kick=('z',rad_n,tp)); Gu[:,tp]=(du*rad_n[:,None]).mean(0)
        wM=w[:,M]
        out[s]=dict(Cv=v.T@v/p,Cu=u.T@u/n,Gv=Gv,Gu=Gu,
            obs=dict(abs_wM=np.abs(wM).mean(), wM2=(wM**2).mean(), signflip=np.mean(wM*w0<0), trainloss=lval(z[:,M-1],y).mean(),
                     nonconvex_frac=np.mean((rpp(w[:,:M])<0).any(1)), Xw2=np.sum((X@wM)**2)/n))
    return out
if __name__=="__main__":
    ps=[int(a) for a in sys.argv[4].split(',')]; nseed=int(sys.argv[5])
    t0=time.time(); D=solve_dmft()
    print("M=%d eta=%g batch fraction b=%g feature-keep fraction q=%g | DMFT fixed point in %d iterations (%.0fs), dif=%.1e | DMFT predictions: E|w_M|=%.4f E w_M^2=%.4f P(sign flip)=%.4f train loss=%.4f"%(
        M,eta,bfrac,qfrac,D['it'],time.time()-t0,D['dif'],np.abs(D['w'][:,M]).mean(),(D['w'][:,M]**2).mean(),np.mean(D['w'][:,M]*D['w'][:,0]<0),lval(D['z'][:,M-1],D['y']).mean()),flush=True)
    print("   causality check: max|Gv upper/diag| = %.1e  max|Gu strictly upper| = %.1e"%(np.abs(np.triu(D['Gv'])).max(),np.abs(np.triu(D['Gu'],1)).max()))
    for p in ps:
        t0=time.time(); R=[run(p,s,D) for s in range(nseed)]
        def drift(key,ref):
            d=np.array([(r[1.0][key]-r[0.0][key]).ravel() for r in R]); m=d.mean(0); e=d.std(0)/np.sqrt(len(R)); i=np.abs(m).argmax()
            return abs(m[i])/np.abs(ref).max(), e[i]/np.abs(ref).max()
        print("p=%4d (%d seeds, %.0fs): rel. drift  C_v %.4f+-%.4f  C_u %.4f+-%.4f  G_v %.4f+-%.4f  G_u %.4f+-%.4f"%(p,nseed,time.time()-t0,
            *drift('Cv',D['Cv']),*drift('Cu',D['Cu']),*drift('Gv',D['Gv']),*drift('Gu',D['Gu'])),flush=True)
        for key in R[0][1.0]['obs']:
            a=np.array([r[1.0]['obs'][key]-r[0.0]['obs'][key] for r in R]); m1=np.mean([r[1.0]['obs'][key] for r in R])
            print("      obs %-15s E[zeta(x1)]=%+.5f   E[zeta(x1)-zeta(x0)] = %+.5f +- %.5f  (%.1f sigma)"%(key,m1,a.mean(),a.std()/np.sqrt(len(R)),abs(a.mean())/(a.std()/np.sqrt(len(R))+1e-15)),flush=True)
