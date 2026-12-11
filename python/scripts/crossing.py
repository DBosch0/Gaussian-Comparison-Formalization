# Exact zero-temperature level-crossing identity on Gram shells (finite index sets, generic f):
#   d/dt E V_t = (n/2) * lim_{h->0} E[ Pi(x1*,x2*) 1{G_t < h} ] / h,
# where R1*, R2* are the best and second-best outer candidates (phi(R) = max_L H_t(L,R)), x_i* = (argmax_L H_t(., R_i*), R_i*),
# and G_t = phi(R2*) - phi(R1*) >= 0 is the spacing. Inner ties contribute nothing on the shells.
# Integrated over t ~ U(0,1):  E V_1 - E V_0 = (n/2) lim_h E_t E[Pi 1{G<h}]/h.
import sys, numpy as np
from rsbcheck import setup, H
def run(k,p,NL,NR,NS,hs,seed=0):
    S=setup(k,p,NL,NR,seed); n=S['n']; rng=np.random.default_rng(seed+11)
    acc={h:[] for h in hs}; dV=[]
    for _ in range(NS):
        X=rng.standard_normal((n,p))/np.sqrt(p); g=rng.standard_normal((p,k)); h_=rng.standard_normal((n,k))
        dV.append(H(S,1.0,X,g,h_).max(0).min()-H(S,0.0,X,g,h_).max(0).min())
        t=rng.uniform(); Hm=H(S,t,X,g,h_); phi=Hm.max(0); o=np.argsort(phi); b1,b2=o[0],o[1]; G=phi[b2]-phi[b1]
        a1,a2=Hm[:,b1].argmax(),Hm[:,b2].argmax(); P=S['Pi'][a1,b1,a2,b2]
        for hh in hs: acc[hh].append(n/2*P*(G<hh)/hh)
    dV=np.array(dV); out=[(hh,np.mean(acc[hh]),np.std(acc[hh])/np.sqrt(NS)) for hh in hs]
    return dV.mean(),dV.std()/np.sqrt(NS),out
def nondeg(S):
    # Hypothesis of prop:crossing: the Gaussian vector (sqrt t Z(x) + sqrt(1-t) Psi_Q(x))_x is non-degenerate for t in (0,1).
    # Its covariance is t*Sigma_Z + (1-t)*Sigma_Psi with both PSD, so this holds for all t in (0,1) iff Sigma_Z + Sigma_Psi > 0,
    # i.e. iff the linear map (X,g,h) -> (Z(x),Psi_Q(x))_x has full row rank |I_L||I_R|.  Returns (rank, |I|, smallest singular value).
    L,R=S['L'],S['R']; NL,NR=len(L),len(R); n,p=S['n'],S['p']; alpha=n/p; rows=[]
    for a in range(NL):
        for b in range(NR):
            z=np.einsum('ik,jk->ij',L[a],R[b]).ravel()/np.sqrt(p)          # Z = <L R^T, X>, X = G/sqrt(p)
            pg=np.sqrt(alpha)*(R[b]@S['Ah']).ravel(); ph=(L[a]@S['Bh']).ravel()
            rows.append(np.concatenate([z,pg,ph]))
    A=np.array(rows); sv=np.linalg.svd(A,compute_uv=False)
    return int((sv>1e-8*sv[0]).sum()),A.shape[0],sv[-1]
if __name__=="__main__":
    if len(sys.argv)>1 and sys.argv[1]=="rank":       # non-degeneracy check only, for both families of sets
        for (p,NL,NR) in [(10,12,10),(20,40,40)]:
            for k in [1,2]:
                for seed in range(2):
                    rk,N,smin=nondeg(setup(k,p,NL,NR,seed))
                    print("p=%d n=%d |I_L|=%d |I_R|=%d k=%d set %d: rank %d of %d (np+(n+p)k=%d) -> hypothesis %s"
                          %(p,2*p,NL,NR,k,seed,rk,N,2*p*p+3*p*k,"holds" if rk==N else "FAILS"),flush=True)
        sys.exit()
    small=len(sys.argv)>1 and sys.argv[1]=="small"
    # default: |I_L|=|I_R|=40 at p=20 (sets of the middle block of tab:rsb), beyond the size allowed by the hypothesis;
    # "small": |I_L|=12, |I_R|=10 at p=10 (sets of the top block of tab:rsb), where the hypothesis can hold and is checked.
    p,NL,NR=(10,12,10) if small else (20,40,40)
    for k in [1,2]:
        for seed in range(2):
            if small:
                rk,N,smin=nondeg(setup(k,p,NL,NR,seed))
                print("k=%d set %d: p=%d n=%d |I_L|=%d |I_R|=%d: rank %d of %d, smallest singular value %.3e -> hypothesis %s"
                      %(k,seed,p,2*p,NL,NR,rk,N,smin,"holds" if rk==N else "FAILS"),flush=True)
            m,e,out=run(k,p,NL,NR,40000,[0.4,0.2,0.1],seed=seed)
            print("k=%d set %d: E V1 - E V0 = %.3f +- %.3f | crossing formula: "%(k,seed,m,e)+"  ".join("h=%.1f: %.3f+-%.3f"%o for o in out),flush=True)
