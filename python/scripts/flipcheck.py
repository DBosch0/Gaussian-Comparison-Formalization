# Seed-to-seed spread of the sign-flip fraction and mean w^2 at T=400, rigorous long-time regime (alpha=8,m=6,a=3.5,b=4),
# for comparison with the DMFT values (dmft_long.py: 0.5020, 0.0469).
import numpy as np, sys
alpha,m,a,b=8.0,6,3.5,4
rp=lambda w: m*w-(m+a)/b*np.tanh(b*w)
eta=1.0/((np.sqrt(alpha)+2)**2+m)
for p,ns in [(300,40),(1200,20),(2400,10)]:
    F=[];W=[]
    for seed in range(ns):
        rng=np.random.default_rng(777000+1000*seed+p); n=int(alpha*p)
        X=rng.standard_normal((n,p))/np.sqrt(p); y=0.5*rng.standard_normal(n); w=0.5*rng.standard_normal(p); w0=w.copy()
        for t in range(400): w=w-eta*(rp(w)+X.T@(X@w-y))
        F.append(np.mean(w*w0<0)); W.append(np.mean(w**2))
    F=np.array(F);W=np.array(W)
    print("p=%4d seeds=%d: sign flips %.4f +- %.4f (sd %.4f) | mean w^2 %.4f +- %.4f"%(p,ns,F.mean(),F.std(ddof=1)/np.sqrt(ns),F.std(ddof=1),W.mean(),W.std(ddof=1)/np.sqrt(ns)),flush=True)
