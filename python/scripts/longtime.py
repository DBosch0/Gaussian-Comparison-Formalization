# Long-time limit of non-convex gradient descent: squared loss, double-well regulariser
#   r(w) = m/2 w^2 - (m+a)/b^2 log cosh(b w),  r'' = m - (m+a) sech^2(b w) in [-a, m),  r''(0) = -a,
#   y ~ N(0, 0.25), w_0 ~ N(0, 0.25), eta = 1/((sqrt(alpha)+2)^2 + m).
# Globally non-convex iff a > (sqrt(alpha)-1)^2 (Hessian at w=0 is X^T X - a).
# For each regime and p: smallest Hessian eigenvalue at the limit point, steps to convergence, the trapping criterion
# of Prop. (worst-case Gordon edge AO* at T0 with margins delta, eps, and the velocity condition), and observables
# (sign-flip fraction, mean w^2) at T = 25, 50, 100, 200, 400 and at convergence: the "double-limit table".
import sys, numpy as np, time
from aostar import AO_star
from scan2_lt import worst_law
REG={'rigorous':(8.0,6,3.5,4),'stable':(8.0,5,4.0,4),'marginal':(2.0,1,1.0,2)}
TS=[25,50,100,200,400]
def run(reg,p,seed,T0=400,delta=0.004,eps=2e-4,Tmax=40000):
    alpha,m,a,b=REG[reg]; rp=lambda w: m*w-(m+a)/b*np.tanh(b*w); rpp=lambda w: m-(m+a)/np.cosh(b*w)**2; L3=0.77*b*(m+a)
    eta=1.0/((np.sqrt(alpha)+2)**2+m); rng=np.random.default_rng(1000*seed+p); n=int(alpha*p)
    X=rng.standard_normal((n,p))/np.sqrt(p); y=0.5*rng.standard_normal(n); w=0.5*rng.standard_normal(p); w0=w.copy(); obs={}
    for t in range(Tmax):
        if t in TS: obs[t]=(np.mean(w*w0<0),np.mean(w**2))
        g=rp(w)+X.T@(X@w-y); gn=np.sqrt((g**2).mean())
        if t==T0: gT0=gn; lamT0=rpp(w)
        if t>max(T0,TS[-1]) and gn<1e-10: break
        w=w-eta*g
    obs['inf']=(np.mean(w*w0<0),np.mean(w**2)); lam=rpp(w)
    lmin=np.linalg.eigvalsh(X.T@X+np.diag(lam))[0]
    aoT0=AO_star(worst_law(lamT0,a,L3*delta,eps),alpha,ns=201)[0]; mu=aoT0/2
    return dict(lmin=lmin,steps=t,gT0=gT0,aoT0=aoT0,need=mu*delta*np.sqrt(eps),ok=bool(mu>0 and gT0<mu*delta*np.sqrt(eps)),obs=obs,lam=lam)
if __name__=="__main__":
    nseed=int(sys.argv[1]) if len(sys.argv)>1 else 3
    for reg in ['rigorous','stable','marginal']:
        alpha,m,a,b=REG[reg]
        print("=== regime %s: alpha=%g m=%g a=%g b=%g (global threshold (sqrt(alpha)-1)^2=%.2f)"%(reg,alpha,m,a,b,(np.sqrt(alpha)-1)**2),flush=True)
        for p in [300,1200,2400]:
            t0=time.time(); R=[run(reg,p,s) for s in range(nseed)]
            f=lambda k: (np.mean([r[k] for r in R]),np.std([r[k] for r in R]))
            pooled=AO_star(np.concatenate([r['lam'] for r in R]),alpha,ns=201)[0]
            print(" p=%4d (%.0fs): lambda_min(H(w_inf)) %.3f+-%.3f | steps %.0f+-%.0f | AO*(T0,worst) %+.3f | g_T0 %.1e (need < %.1e) | criterion holds in %d/%d | AO*(w_inf, pooled) %+.3f"%(
                p,time.time()-t0,*f('lmin'),*f('steps'),np.mean([r['aoT0'] for r in R]),np.mean([r['gT0'] for r in R]),np.mean([r['need'] for r in R]),sum(r['ok'] for r in R),nseed,pooled),flush=True)
            print("        sign flips at T=%s,inf: %s"%(",".join(map(str,TS))," ".join("%.4f"%np.mean([r['obs'][T][0] for r in R]) for T in TS+['inf'])),flush=True)
            print("        mean w^2   at T=%s,inf: %s"%(",".join(map(str,TS))," ".join("%.4f"%np.mean([r['obs'][T][1] for r in R]) for T in TS+['inf'])),flush=True)
