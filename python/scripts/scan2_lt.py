import numpy as np, sys
from aostar import AO_star
def worst_law(lam0,a,shift,eps):
    lam=np.sort(lam0)-shift; k=int(np.ceil(eps*len(lam)))
    if k>0: lam[-k:]=-a          # top eps-mass moved to -a (worst case for coordinates that moved by > delta)
    return lam
def run(p,alpha,m,a,b,sy=0.5,s0=0.5,T0=200,T=8000,seed=0,delta=0.02,eps=0.005):
    rp=lambda w: m*w-(m+a)/b*np.tanh(b*w); rpp=lambda w: m-(m+a)/np.cosh(b*w)**2; L3=0.77*b*(m+a)
    L=(np.sqrt(alpha)+2)**2+m; eta=1.0/L
    rng=np.random.default_rng(seed+p); n=int(alpha*p); X=rng.standard_normal((n,p))/np.sqrt(p); y=sy*rng.standard_normal(n); w=s0*rng.standard_normal(p); w0=w.copy()
    for t in range(T):
        g=rp(w)+X.T@(X@w-y)
        if t==T0: gT0=np.sqrt((g**2).mean()); lamT0=rpp(w)
        if np.sqrt((g**2).mean())<1e-11 and t>T0: break
        w=w-eta*g
    lam=rpp(w); lmin=np.linalg.eigvalsh(X.T@X+np.diag(lam))[0]
    ao_end=AO_star(lam,alpha,ns=101)[0]; ao_marg=AO_star(worst_law(lamT0,a,L3*delta,eps),alpha,ns=101)[0]
    mu=ao_marg/2; ok=(mu>0) and (gT0<mu*delta*np.sqrt(eps))
    return lmin,t,ao_end,ao_marg,gT0,ok,np.mean(w*w0<0)
if __name__=='__main__':
  alpha=float(sys.argv[1])
  CFG={4:[(2,1.5,3)],8:[(3,4,4),(5,4,4),(5,5,4),(6,6,5),(8,6,5),(8,7,6)]}
  for (m,a,b) in CFG[int(alpha)]:
    r=[run(p,alpha,m,a,b) for p in [300,1200]]
    print("alpha=%g m=%g a=%g b=%g | lmin %.3f,%.3f | steps %d,%d | AO*(end) %+.3f,%+.3f | AO*(T0 worst, delta=.02, eps=.005) %+.3f,%+.3f | g_T0 %.1e,%.1e | trap ok %s,%s | flips %.3f,%.3f"%(
        alpha,m,a,b,r[0][0],r[1][0],r[0][1],r[1][1],r[0][2],r[1][2],r[0][3],r[1][3],r[0][4],r[1][4],r[0][5],r[1][5],r[0][6],r[1][6]),flush=True)
