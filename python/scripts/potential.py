# Scalarized matrix potential for ridge: verify identities at the certified fixed point; stability criterion alpha*rho(P_p P_n)^2 < 1.
import numpy as np, warnings
warnings.filterwarnings("ignore")
from limit import solve_limit, setup
alpha=2.0; lam,sig,D,eta,phi=0.3,0.5,0.5,0.5,1.0
def check(K,creg):
    o=solve_limit(K,alpha,creg,iters=20000); k=2*K; I=np.eye(K); Z=np.zeros((K,K)); G,PhiT=o['G'],o['PhiT']; m=setup(K)[0]
    Hn=np.block([[creg*I,-I],[-I,-(eta+creg)*I]])
    Hp=np.block([[phi*np.outer(PhiT,PhiT)+creg*G.T@G, I+lam*G.T],[I+lam*G,-(2*D+creg)*I]])
    J=np.block([[Z,I],[G,Z]])
    SL,SR=o['SL'],o['SR']
    Pn=np.linalg.inv(Hn+2*SL); Pp=J@np.linalg.inv(Hp+J.T@(2*SR)@J)@J.T
    e1=np.abs(SR-(-alpha/2)*Pn).max()/np.abs(SR).max(); e2=np.abs(SL-(-0.5)*Pp).max()/np.abs(SL).max()
    r=alpha*np.max(np.abs(np.linalg.eigvals(Pp@Pn)))**2
    # Q-equation: Q_L = Shat + alpha (Pn Pp) Q_L (Pn Pp)^T  with Shat >= 0 ; check residual and Shat positivity
    QL,QR=o['KLn'],o['KRp']
    Kn=np.sqrt(alpha)*Pn@Pp; resQ=QL-Kn@QL@Kn.T; Shat=resQ
    return e1,e2,r,np.linalg.eigvalsh((Shat+Shat.T)/2).min(),np.linalg.eigvalsh(QL).min()
print("identity checks at the fixed point and stability radius r(T) = alpha*rho(P_p P_n)^2:")
for creg in [1,3,10]:
    for K in [3,5,8]:
        e1,e2,r,smin,qmin=check(K,creg)
        print("  creg=%-3g K=%d: |Sigma_R+(a/2)P_n|=%.1e  |Sigma_L+(1/2)P_p|=%.1e   r(T)=%.4f   lmin(Q_L - T(Q_L))=%.2e (>0?)  lmin(Q_L)=%.1e"%(creg,K,e1,e2,r,smin,qmin))
