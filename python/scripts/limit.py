# Large-n limit of the auxiliary problem (s=0): per-coordinate linear equations + k x k order parameters.
import numpy as np, sys
from numpy.polynomial import legendre as Lg
from scipy.linalg import solve_sylvester, sqrtm
def setup(K,T=2.0):
    tq,wq=Lg.leggauss(60); tq=(tq+1)*T/2; wq=wq*T/2
    phis=lambda t: np.array([np.sqrt((2*l+1)/T)*Lg.legval(2*t/T-1,[0]*l+[1]) for l in range(K)])
    def Phi_at(tt):
        x,w=Lg.leggauss(40); x=(x+1)*tt/2; w=w*tt/2; return (phis(x)*w).sum(1)
    P=phis(tq); Phi=np.array([Phi_at(t) for t in tq]).T
    return (P*wq).sum(1), (P*wq)@Phi.T, Phi_at(T)
def solve_limit(K,alpha,creg,srcsd=None,c=1.0,lam=0.3,sig=0.5,D=0.5,eta=0.5,phi=1.0,iters=4000,damp=0.3,verbose=False):
    m,G,PhiT=setup(K); k=2*K; I=np.eye(K); Z=np.zeros((K,K))
    Ssd=np.eye(K) if srcsd is None else np.diag(srcsd)
    Ah=np.eye(k); Bh=np.eye(k); SL=np.zeros((k,k)); SR=np.zeros((k,k))
    sy=lambda Y: (Y+Y.T)/2
    for it in range(iters):
        # p-side: unknown y=(a,z); inputs xi=(w*, s1[K], g[k]); R=(z, G a - w* m)
        J=np.block([[Z,I],[G,Z]]); R0=np.zeros((k,1+K+k)); R0[K:,0]=-m      # R = J y + R0 xi
        S2=c*2*SR
        Hf=np.block([[phi*np.outer(PhiT,PhiT)+creg*G.T@G, I+lam*G.T],[I+lam*G,-(2*D+creg)*I]])
        M=Hf+J.T@S2@J
        bx=np.zeros((k,1+K+k))                      # constant (xi-dependent) part of gradient
        bx[:K,0]=-phi*PhiT-creg*(G.T@m)               # a-eq: phi PhiT(-w*) + creg G^T(-w* m)
        bx[K:,1:1+K]=Ssd                              # z-eq: + s1 (colored)
        bx+=J.T@(S2@R0)                               # Psi term on fixed part of R
        bx[:,1+K:]+=J.T@(c*np.sqrt(alpha)*Ah)         # Psi source v = c sqrt(a) Ah g
        Ty=-np.linalg.solve(M,bx); Pi=J@Ty+R0         # R = Pi xi
        ERR=Pi@Pi.T; ERg=Pi[:,1+K:]
        # n-side: y=(r,u)=L; inputs xi=(eps, s2[K], h[k]); eps var sig^2
        Mn=np.block([[creg*I,-I],[-I,-(eta+creg)*I]])+c*2*SL
        bn=np.zeros((k,1+K+k)); bn[K:,0]=-m; bn[K:,1:1+K]=Ssd; bn[:,1+K:]=c*Bh
        Pin=-np.linalg.solve(Mn,bn); var=np.r_[sig**2,np.ones(K+k)]
        ELL=(Pin*var)@Pin.T; ELh=Pin[:,1+K:]
        Ahn=np.real(sqrtm(ELL)); Bhn=np.real(sqrtm(ERR))
        SLn=solve_sylvester(Ahn,Ahn,sy(ERg))/np.sqrt(alpha)
        SRn=alpha*solve_sylvester(Bhn,Bhn,sy(ELh))
        dif=max(abs(Ahn-Ah).max(),abs(Bhn-Bh).max(),abs(SLn-SL).max(),abs(SRn-SR).max())
        Ah,Bh,SL,SR=[(1-damp)*o+damp*nw for o,nw in [(Ah,Ahn),(Bh,Bhn),(SL,SLn),(SR,SRn)]]
        if dif<1e-12: break
    # bulk block margins
    S2=c*2*SR; SL2=c*2*SL
    Paa=phi*np.outer(PhiT,PhiT)+creg*G.T@G+G.T@S2[K:,K:]@G
    Nzz=-(2*D+creg)*I+S2[:K,:K]
    Prr=creg*I+SL2[:K,:K]; Nuu=-(eta+creg)*I+SL2[K:,K:]
    out=dict(it=it,dif=dif,Pa=np.linalg.eigvalsh(Paa).min(),Pr=np.linalg.eigvalsh(Prr).min(),
             Nz=-np.linalg.eigvalsh(Nzz).max(),Nu=-np.linalg.eigvalsh(Nuu).max(),
             KLn=ELL,KRp=ERR,Ty=Ty,Pin=Pin,SL=SL,SR=SR,ELh=ELh,ERg=ERg,Ah=Ah,Bh=Bh,G=G,PhiT=PhiT,condL=np.linalg.cond(ELL),condR=np.linalg.cond(ERR))
    return out
if __name__=="__main__":
    for creg in [1,3,10]:
        o=solve_limit(3,2.0,creg)
        print("creg=%g  iters=%d dif=%.1e | bulk margins: P_a=%.4f P_r=%.4f N_z=%.4f N_u=%.4f -> min %.4f | cond K_L=%.0f K_R=%.0f lmin(K_L)/n=%.4f lmin(K_R)/p=%.4f"%(
            creg,o['it'],o['dif'],o['Pa'],o['Pr'],o['Nz'],o['Nu'],min(o['Pa'],o['Pr'],o['Nz'],o['Nu']),o['condL'],o['condR'],
            np.linalg.eigvalsh(o['KLn']).min(),np.linalg.eigvalsh(o['KRp']).min()))
