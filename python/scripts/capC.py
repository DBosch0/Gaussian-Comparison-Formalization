# Direct check of the Gordon non-degeneracy condition (C_inf): Jacobian of the collective map Theta_inf at theta*,
# for BEN (K=3), by Monte Carlo over the row problems with common random numbers and central differences.
import sys, numpy as np, warnings; warnings.filterwarnings("ignore")
from scipy.linalg import solve_sylvester, sqrtm
from bencore import *
K=int(sys.argv[1]) if len(sys.argv)>1 else 3; M=int(sys.argv[2]) if len(sys.argv)>2 else 100000; alpha=2.0; k=2*K
o=dict(np.load("benlim_K%d_M200000_kap2.0_src1.npz"%K,allow_pickle=True))
b=basis(K); P,Pint,wq,G,PT=b['P'],b['Pint'],b['wq'],b['G'],b['PT']; I=np.eye(K); Z=np.zeros((K,K))
MW=(Pint*wq)@Pint.T; J=np.block([[G,Z],[Z,I]]); sd=srcsd(K)
rng=np.random.default_rng(42); eps=sigeps*rng.standard_normal(M); h=rng.standard_normal((M,k)); sv=rng.standard_normal((M,K))*sd
sy=lambda Y:(Y+Y.T)/2; psd=lambda S: np.real(sqrtm(sy(S)))
def Theta(th,y0):
    GL,GR,Mg,Mh=th; Ah=psd(GL); Bh=psd(GR)
    SL=solve_sylvester(Ah,Ah,sy(Mg))/np.sqrt(alpha); SR=alpha*solve_sylvester(Bh,Bh,sy(Mh))
    # p-side (linear): y=(a,rho), inputs (s_rho, g); R=J y
    Hp=np.block([[lam*MW+np.outer(PT,PT),I],[I,-lam*I]])+J.T@(2*SR)@J
    Bx=np.zeros((k,K+k)); Bx[K:,:K]=I; Bx[:,K:]=J.T@(np.sqrt(alpha)*Ah)
    Pi=J@(-np.linalg.solve(Hp,Bx)); var=np.r_[sd**2,np.ones(k)]
    GRn=(Pi*var)@Pi.T; Mgn=Pi[:,K:].T                       # E[rho rho^T], E[g rho^T]
    # n-side (nonlinear, batched Newton)
    y=y0.copy(); src=h@Bh.T
    for it in range(50):
        V1=y[:,:K]@P; V2=y[:,K:]@P
        g1=(wq*(-lstar1(V1)-eps[:,None]))@P.T+sv; g2=(wq*(lstar1(V2)+eps[:,None]))@P.T
        gr=np.concatenate([g1,g2],1)+src+2*y@SL.T
        D1=np.einsum('mq,kq,lq->mkl',wq*lstar2(V1),P,P); D2=np.einsum('mq,kq,lq->mkl',wq*lstar2(V2),P,P)
        Hm=np.zeros((M,k,k)); Hm[:,:K,:K]=-D1; Hm[:,K:,K:]=D2; Hm+=2*SL
        dy=-np.linalg.solve(Hm,gr[:,:,None])[:,:,0]; y=y+dy
        if np.abs(dy).max()<1e-12: break
    GLn=y.T@y/M; Mhn=h.T@y/M                                   # E[l l^T], E[h l^T]
    return (GLn,GRn,Mgn,Mhn),y
th0=(o['KLn'],o['KRp'],o['ERg'].T,o['ELh'].T)
iu=np.triu_indices(k)
def vec(th): return np.concatenate([th[0][iu],th[1][iu],th[2].ravel(),th[3].ravel()])
def unvec(v):
    n1=len(iu[0]); out=[]
    for j in range(2):
        S=np.zeros((k,k)); S[iu]=v[j*n1:(j+1)*n1]; S=S+np.triu(S,1).T; out.append(S)
    off=2*n1; out.append(v[off:off+k*k].reshape(k,k)); out.append(v[off+k*k:].reshape(k,k)); return tuple(out)
v0=vec(th0); y0=np.zeros((M,k))
T0,y0=Theta(th0,y0); r0=vec(T0)
print("K=%d M=%d  dim(theta)=%d | consistency |Theta(theta*)-theta*|/|theta*| = %.2e (Monte Carlo level)"%(K,M,len(v0),np.linalg.norm(r0-v0)/np.linalg.norm(v0)),flush=True)
D=np.zeros((len(v0),len(v0)))
for c in range(len(v0)):
    hstep=1e-4*max(1.0,abs(v0[c]))*0+1e-5
    e=np.zeros(len(v0)); e[c]=hstep
    Tp,_=Theta(unvec(v0+e),y0); Tm,_=Theta(unvec(v0-e),y0)
    D[:,c]=(vec(Tp)-vec(Tm))/(2*hstep)
sv_=np.linalg.svd(np.eye(len(v0))-D,compute_uv=False); ev=np.linalg.eigvals(D)
print("singular values of I - DTheta_inf(theta*): min %.4f  max %.4f  | spectral radius of DTheta_inf: %.4f | eigenvalue of DTheta closest to 1: %.4f"%(
    sv_.min(),sv_.max(),np.abs(ev).max(),ev[np.argmin(np.abs(ev-1))].real))
np.save("capC_D_K%d.npy"%K,D)
