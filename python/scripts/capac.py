# Is the s=0 capacitance I+C W(0) (full Hessian, both blocks) the same as I - T on the collective space?
import numpy as np, warnings
warnings.filterwarnings("ignore")
from limit import solve_limit
from Ktrans import Cmat, psd_sqrt
alpha=2.0; lam,sig,D,eta,phi=0.3,0.5,0.5,0.5,1.0
for creg in [3.0,1.0]:
    K=3; k=6; o=solve_limit(K,alpha,creg,iters=20000); I=np.eye(K); Z=np.zeros((K,K)); G,PhiT=o['G'],o['PhiT']
    Hn=np.block([[creg*I,-I],[-I,-(eta+creg)*I]]); Hp=np.block([[phi*np.outer(PhiT,PhiT)+creg*G.T@G, I+lam*G.T],[I+lam*G,-(2*D+creg)*I]])
    J=np.block([[Z,I],[G,Z]])
    Bn=Hn+2*o['SL']; Bp=Hp+J.T@(2*o['SR'])@J                      # full per-coordinate bulk blocks (s=0)
    Mn=np.linalg.inv(Bn); Mp_R=J@np.linalg.inv(Bp)@J.T             # projected resolvents (embedding: n-side identity, p-side J)
    Sn=np.block([[o['KLn'],np.sqrt(alpha)*o['ELh']],[np.sqrt(alpha)*o['ELh'].T,alpha*np.eye(k)]])
    Sp=np.block([[o['KRp'],o['ERg']],[o['ERg'].T,np.eye(k)]])
    W=np.block([[np.kron(Sn,Mn),np.zeros((2*k*k,2*k*k))],[np.zeros((2*k*k,2*k*k)),np.kron(Sp,Mp_R)]])
    C=Cmat(K,o,1,1.0)
    ev=np.linalg.eigvals(-C@W); ev=ev[np.abs(ev)>1e-9]
    kap=np.linalg.eigvals(Mp_R@Mn); T_ev=np.array([alpha*a*b for a in kap for b in kap])
    capmin=np.min(np.abs(np.linalg.eigvals(np.eye(len(W))+C@W)))
    print("creg=%g: rank of CW: %d | largest |eig(-CW)| = %.4f ; spectral radius of T = %.4f ; min|eig(I+CW)| = %.4f ; 1-r(T) = %.4f"%(
        creg,len(ev),np.max(np.abs(ev)),np.max(np.abs(T_ev)),capmin,1-np.max(np.abs(T_ev))))
    print("   top |eig(-CW)|: %s"%np.round(np.sort(np.abs(ev))[::-1][:8],4))
    print("   top |eig(T)|  : %s"%np.round(np.sort(np.abs(T_ev))[::-1][:8],4))
