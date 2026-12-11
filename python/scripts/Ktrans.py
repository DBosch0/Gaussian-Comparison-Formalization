# Limit (s=0) block margins in the transformed variables z = z' + gamma a' (per coordinate), as K grows.
import numpy as np, warnings, sys, time
warnings.filterwarnings("ignore")
from limit import solve_limit
from scipy.linalg import solve_sylvester
alpha=2.0; lam,sig,D,eta,phi=0.3,0.5,0.5,0.5,1.0; creg=3.0
def Cmat(K,o,sgn,c=1.0):
    k=2*K; Ah,Bh,SL,SR=o['Ah'],o['Bh'],c*o['SL'],c*o['SR']
    Ik=np.eye(k); SA=np.linalg.inv(np.kron(Ah,Ik)+np.kron(Ik,Ah.T)); SB=np.linalg.inv(np.kron(Bh,Ik)+np.kron(Ik,Bh.T))
    Tp=np.zeros((k*k,k*k))
    for i in range(k):
        for j in range(k): Tp[i*k+j,j*k+i]=1
    def Mtr(S):
        M=np.zeros((k*k,k*k))
        for i in range(k):
            for j in range(k):
                for l in range(k): M[j*k+l,l*k+i]+=S[i,j]
        return (M+M.T)/2
    E=np.eye(4*k*k); sel=lambda q: E[q*k*k:(q+1)*k*k]
    Am=SA@(np.eye(k*k)+Tp)@sel(0); Bm=SB@(np.eye(k*k)+Tp)@sel(2)
    Q=-2*Am.T@Mtr(SL)@Am+sel(3).T@Am+Am.T@sel(3)-2*Bm.T@Mtr(SR)@Bm+sel(1).T@Bm+Bm.T@sel(1)
    return sgn*c*Q
def psd_sqrt(M):
    w,V=np.linalg.eigh((M+M.T)/2); return (V*np.sqrt(np.clip(w,0,None)))@V.T
def margin(K,o,C,Pn,Pp,bn,bp,c=1.0):
    k=2*K
    Sn=np.block([[o['KLn'],c*np.sqrt(alpha)*o['ELh']],[c*np.sqrt(alpha)*o['ELh'].T,alpha*np.eye(k)]])
    Sp=np.block([[o['KRp'],c*o['ERg']],[c*o['ERg'].T,np.eye(k)]])
    Fn,Fp=psd_sqrt(Sn),psd_sqrt(Sp)
    def ok(mu):
        A,B=bn-mu*np.eye(len(bn)),bp-mu*np.eye(len(bp))
        if np.linalg.eigvalsh(A).min()<=0 or np.linalg.eigvalsh(B).min()<=0: return False
        Un=np.kron(Fn,Pn@psd_sqrt(np.linalg.inv(A))); Up=np.kron(Fp,Pp@psd_sqrt(np.linalg.inv(B)))
        U=np.block([[Un,np.zeros((Un.shape[0],Up.shape[1]))],[np.zeros((Up.shape[0],Un.shape[1])),Up]])
        return np.linalg.eigvalsh(np.eye(U.shape[1])+U.T@C@U).min()>0
    lo,hi=-5.0,min(np.linalg.eigvalsh(bn).min(),np.linalg.eigvalsh(bp).min())
    if not ok(lo): return np.nan,hi
    for _ in range(40):
        mid=(lo+hi)/2
        if ok(mid): lo=mid
        else: hi=mid
    return lo,min(np.linalg.eigvalsh(bn).min(),np.linalg.eigvalsh(bp).min())
if __name__=='__main__':
    for K in [12,16]:
        t0=time.time(); k=2*K; I=np.eye(K); Z=np.zeros((K,K))
        o=solve_limit(K,alpha,creg,iters=20000); G,PhiT=o['G'],o['PhiT']
        S2=2*o['SR']; J=np.block([[Z,I],[G,Z]])
        Hp=np.block([[phi*np.outer(PhiT,PhiT)+creg*G.T@G, I+lam*G.T],[I+lam*G,-(2*D+creg)*I]])+J.T@S2@J   # per-coordinate p-side Hessian (a,z)
        Cmin=Cmat(K,o,1); Cmax=Cmat(K,o,-1)
        bn_min=creg*I+2*o['SL'][:K,:K]; Pr=np.vstack([I,Z])
        bn_max=-(-(eta+creg)*I+2*o['SL'][K:,K:]); Pu=np.vstack([Z,I])
        bp_max=-Hp[K:,K:]; Pz=np.vstack([I,Z])
        out=[]
        for gam in [0.0,0.1,0.25]:
            T=np.vstack([I,gam*I])                       # new min direction a' -> (a, z) = (a', gamma a')
            bp_min=T.T@Hp@T; Pp=J@T                      # embedding of a' into the R-row (z, G a)
            m_min,b_min=margin(K,o,Cmin,Pr,Pp,bn_min,bp_min)
            out.append("gamma=%.2f: min-block %.4f (bulk %.4f)"%(gam,m_min,b_min))
        m_max,b_max=margin(K,o,Cmax,Pu,Pz,bn_max,bp_max)
        print("K=%d | %s | max-block %.4f (bulk %.4f)  [%.0fs]"%(K," | ".join(out),m_max,b_max,time.time()-t0))
