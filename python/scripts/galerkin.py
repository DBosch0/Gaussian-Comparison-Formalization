import jax, jax.numpy as jnp, numpy as np, sys
from numpy.polynomial import legendre as Lg
jax.config.update("jax_enable_x64", True)
p,n,K,creg,nseed=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5])
T,lam,sig,D,eta,phi=2.0,0.3,0.5,0.5,0.5,1.0
# orthonormal Legendre basis on [0,T]; m_l=int phi_l, G_lk=int phi_l Phi_k, PhiT_k=Phi_k(T)
tq,wq=Lg.leggauss(60); tq=(tq+1)*T/2; wq=wq*T/2
def phis(t): return np.array([np.sqrt((2*l+1)/T)*Lg.legval(2*t/T-1,[0]*l+[1]) for l in range(K)])
P=phis(tq)
Phi=np.array([[ (phis(np.linspace(0,tt,200))*np.gradient(np.linspace(0,tt,200))).sum(1) if tt>0 else np.zeros(K) for tt in tq]])[0].T
# accurate Phi via quadrature on sub-intervals
def Phi_at(tt):
    if tt==0: return np.zeros(K)
    x,w=Lg.leggauss(40); x=(x+1)*tt/2; w=w*tt/2; return (phis(x)*w).sum(1)
Phi=np.array([Phi_at(tt) for tt in tq]).T
m=(P*wq).sum(1); G=(P*wq)@Phi.T; PhiT=Phi_at(T)
def msqrt(Km):
    w,V=jnp.linalg.eigh(Km); return (V*jnp.sqrt(jnp.clip(w,1e-14)))@V.T
nmin=(p+n)*K; dim=2*nmin
def unpack(x):
    i=0; a=x[:p*K].reshape(p,K); i=p*K; r=x[i:i+n*K].reshape(n,K); i+=n*K
    z=x[i:i+p*K].reshape(p,K); i+=p*K; u=x[i:].reshape(n,K); return a,r,z,u
def LR(x,ws):
    a,r,z,u=unpack(x); Dt=-ws[:,None]*m[None,:]+a@G.T
    return jnp.concatenate([r,u],1), jnp.concatenate([z,Dt],1), a, Dt
def f(x,dat):
    ws,eps,X,Gam,g,hh,s1,s2=dat; a,r,z,u=unpack(x); L,R,_,Dt=LR(x,ws)
    DT=-ws+a@PhiT
    dyn=jnp.sum(z*a)+lam*jnp.sum(z*(Dt+ws[:,None]*m[None,:]))
    con=-jnp.sum(u*(eps[:,None]*m[None,:]+r))
    return (dyn+con-D*jnp.sum(z**2)-0.5*eta*jnp.sum(u**2)+0.5*phi*jnp.sum(DT**2)
            +0.5*creg*(jnp.sum(Dt**2)+jnp.sum(r**2)-jnp.sum(z**2)-jnp.sum(u**2))+jnp.sum(z*s1)+jnp.sum(u*s2))
def Omega(x,s,dat):
    ws,eps,X,Gam,g,hh,_,_=dat; L,R,_,_=LR(x,ws); A,B=msqrt(L.T@L),msqrt(R.T@R)
    Zt=jnp.trace(L.T@X@R)+jnp.trace(Gam@B@A)/np.sqrt(p)
    Ps=(jnp.trace(g.T@R@A)+jnp.trace(hh.T@L@B))/np.sqrt(p)
    return jnp.sqrt(s)*Zt+jnp.sqrt(1-s)*Ps+f(x,dat)
def Omega0(x,dat):
    ws,eps,X=dat[:3]; L,R,_,_=LR(x,ws); return jnp.trace(L.T@X@R)+f(x,dat)
grad=jax.jit(jax.grad(Omega)); hess=jax.jit(jax.hessian(Omega)); dsO=jax.jit(jax.grad(Omega,argnums=1))
def dCf(L,R,Lp,Rp):
    A,B,Ap,Bp=msqrt(L.T@L),msqrt(R.T@R),msqrt(Lp.T@Lp),msqrt(Rp.T@Rp)
    return (jnp.trace((L.T@Lp)@(R.T@Rp).T)+jnp.trace(B@A@Ap@Bp)-jnp.trace(A@(R.T@Rp)@Ap)-jnp.trace(B@(L.T@Lp)@Bp))/p
mix=jax.jit(jax.jacfwd(jax.jacrev(dCf,argnums=2),argnums=3))
def saddle(x,s,dat):
    for it in range(80):
        gr=np.asarray(grad(x,s,dat)); H=np.asarray(hess(x,s,dat)); dx=np.linalg.solve(H,-gr); g0=np.linalg.norm(gr); t=1.
        while t>1e-4 and np.linalg.norm(np.asarray(grad(x+t*dx,s,dat)))>(1-0.1*t)*g0: t*=.5
        x=x+t*dx
        if np.max(abs(t*dx))<1e-11: break
    return x,np.max(abs(np.asarray(grad(x,s,dat))))
svals=[1.0,0.75,0.5,0.25,0.0]; res=[]
for sd in range(nseed):
    rng=np.random.default_rng(100+sd)
    ws=rng.standard_normal(p); eps=sig*rng.standard_normal(n); X=rng.standard_normal((n,p))/np.sqrt(p)
    Gam=rng.standard_normal((2*K,2*K)); g=rng.standard_normal((p,2*K)); hh=rng.standard_normal((n,2*K))
    s1=rng.standard_normal((p,K)); s2=rng.standard_normal((n,K))
    dat=tuple(map(jnp.asarray,(ws,eps,X,Gam,g,hh,s1,s2)))
    x0=jnp.zeros(dim); x=jnp.asarray(np.linalg.solve(np.asarray(jax.hessian(Omega0)(x0,dat)),-np.asarray(jax.grad(Omega0)(x0,dat))))
    JL=np.asarray(jax.jacfwd(lambda y: LR(y,dat[0])[0].ravel())(x0)); JR=np.asarray(jax.jacfwd(lambda y: LR(y,dat[0])[1].ravel())(x0))
    row=[]
    for s in svals:
        x,rs=saddle(x,s,dat); H=np.asarray(hess(x,s,dat)); Hi=np.linalg.inv(H)
        L,R,_,_=LR(x,dat[0]); M=np.asarray(mix(L,R,L,R)).reshape(L.size,R.size)
        Tval=np.sum(M*(JL@Hi@JR.T))          # B[(H^{-1})_{LR}]
        Mx=JL.T@M@JR; Mx=Mx+Mx.T            # Hessian of Delta C in x' at the diagonal (x-coordinates)
        nuc=np.linalg.svd(Mx,compute_uv=False).sum()
        cond=min(np.linalg.eigvalsh(np.asarray(L.T@L)).min()/n,np.linalg.eigvalsh(np.asarray(R.T@R)).min()/p)
        row.append(dict(res=rs,T=Tval,bound=0.5*np.linalg.norm(Hi,2)*nuc,Hinv=np.linalg.norm(Hi,2),nuc=nuc,cond=cond,
                        val=float(Omega(x,s,dat)),dsO=float(dsO(x,s,dat)) if 0<s<1 else np.nan))
    res.append(row)
ok=[r for r in res if max(q['res'] for q in r)<1e-8]
print("p=%d n=%d K=%d creg=%g: converged %d/%d"%(p,n,K,creg,len(ok),len(res)))
for j,s in enumerate(svals):
    a=lambda key: np.array([r[j][key] for r in ok])
    T=a('T'); print("  s=%.2f  T=%+.4f±%.4f  bound=%.3f  ||H^-1||=%.2f  ||M||_*=%.3f  minGram=%.3f  E dOmega/ds=%s"%(
        s,T.mean(),T.std()/np.sqrt(len(T)),a('bound').mean(),a('Hinv').max(),a('nuc').mean(),a('cond').min(),
        "%+.3f±%.3f"%(a('dsO').mean(),a('dsO').std()/np.sqrt(len(T))) if 0<s<1 else "-"))
v=np.array([[r[0]['val'],r[-1]['val']] for r in ok])
print("  value/n=%.4f   (V(1)-V(0))=%+.3f±%.3f   integrated E T ds=%+.4f"%(v[:,0].mean()/n,(v[:,0]-v[:,1]).mean(),(v[:,0]-v[:,1]).std()/np.sqrt(len(v)),
      np.trapezoid([np.mean([r[j]['T'] for r in ok]) for j in range(len(svals))][::-1],svals[::-1])))
