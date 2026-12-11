# Worst-case Gordon lower edge for Hessians X^T D X + diag(lam), D >= d0, X n x p with N(0,1/p) entries, alpha=n/p>1:
#   w.h.p., simultaneously for all lam in [-a,inf)^p whose empirical law stochastically dominates nu,
#   lambda_min >= AO*(nu) - o(1),
#   AO*(nu) = min_{s in [0,1]} [ d0 (sqrt(alpha)-s)^2 + phi(s) ],  phi(s) = sup_{theta>-inf nu} [ s^2 / E[G^2/(Lam+theta)] - theta ],
#   with (|G|,Lam) counter-monotone (largest |G| paired with smallest Lam), G ~ N(0,1).
import numpy as np
from scipy.stats import norm
from scipy.optimize import minimize_scalar
def AO_star(lam,alpha,d0=1.0,ns=201):
    lam=np.sort(np.asarray(lam,float)); N=len(lam)
    G2=norm.ppf(1-(np.arange(N)+0.5)/(2*N))**2            # |G| quantiles, descending, paired with ascending lam
    lmin=lam[0]
    def phi(s):
        if s==0: return lmin
        f=lambda u: -(s*s/np.mean(G2/(lam-lmin+np.exp(u)))+lmin-np.exp(u))   # theta = -lmin + e^u
        r=minimize_scalar(f,bounds=(-25,8),method='bounded',options={'xatol':1e-10})
        return -r.fun
    S=np.linspace(0,1,ns); vals=[d0*(np.sqrt(alpha)-s)**2+phi(s) for s in S]
    i=int(np.argmin(vals)); return vals[i],S[i]
if __name__=="__main__":
    a=2.0
    for c in [0.0,-0.5,1.0]: print("constant lam=%g: AO*=%.4f (exact (sqrt(a)-1)^2+c=%.4f)"%(c,AO_star(np.full(4000,c),a)[0],(np.sqrt(a)-1)**2+c))
    for eps in [0.0,0.01,0.05,0.2,1.0]:
        lam=np.where(np.arange(20000)<eps*20000,-1.0,0.8); print("two-point law: mass %.2f at -1, rest at 0.8: AO*=%+.4f"%(eps,AO_star(lam,a)[0]))
