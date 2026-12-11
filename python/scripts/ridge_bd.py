# Block-definiteness of the frozen-path Hessian in (L,R) coords: min=(r,Dt), max=(u,z); claim P_s>=creg, N_s>=creg for all s, tau.
import sys, numpy as np, warnings; warnings.filterwarnings("ignore")
creg_in=float(sys.argv[1]); sys.argv=[sys.argv[0],"40",str(creg_in),"1"]; exec(open('guerra2.py').read().split("def Om_s")[0])
from numpy.linalg import inv, eigvalsh
k=2*K; Ji=inv(Jm); I=np.eye(K)
AL=lambda s: Hn_-(1-s)*Pp; AR=lambda s: Ji.T@Hp_@Ji-(1-s)*alpha*Pn
r_,u_=np.arange(K),np.arange(K,2*K); z_,D_=np.arange(K),np.arange(K,2*K)
sym=lambda M:(M+M.T)/2
print("creg=%g  det G=%.3e"%(creg,np.linalg.det(G)))
print("  sign pattern of responses: min eig Pn_rr=%.3f (>0)  max eig Pn_uu=%.3f (<0)  max eig Pp_zz=%.3f (<0)  min eig Pp_DtDt=%.3f (>0)"%(
  eigvalsh(sym(Pn[np.ix_(r_,r_)])).min(),eigvalsh(sym(Pn[np.ix_(u_,u_)])).max(),eigvalsh(sym(Pp[np.ix_(z_,z_)])).max(),eigvalsh(sym(Pp[np.ix_(D_,D_)])).min()))
worstP=worstN=np.inf; worstgap=np.inf
for s in np.linspace(0,1,101):
    A,B=AL(s),AR(s)
    Pmin=np.block([[A[np.ix_(r_,r_)],np.zeros((K,K))],[np.zeros((K,K)),B[np.ix_(D_,D_)]]])   # min block (r,Dt): X never couples r-Dt
    Nmax=-np.block([[A[np.ix_(u_,u_)],np.zeros((K,K))],[np.zeros((K,K)),B[np.ix_(z_,z_)]]])
    worstP=min(worstP,eigvalsh(sym(Pmin)).min()); worstN=min(worstN,eigvalsh(sym(Nmax)).min())
    for tau in np.concatenate([np.linspace(0,10,201),[30,100,1e3]]):
        Kt=np.block([[A,tau*np.eye(k)],[tau*np.eye(k),B]]); worstgap=min(worstgap,np.abs(eigvalsh(sym(Kt))).min())
print("  min over s of lambda_min(P_s)=%.4f  lambda_min(N_s)=%.4f   (creg=%g)   min over s,tau of gap in (L,R) coords = %.4f"%(worstP,worstN,creg,worstgap))
print("  cross blocks r-u, z-Dt are min-max:  |A_L[r,u]|=%.2f |A_R[z,Dt]|=%.2f ; coupling tau*(r.z + u.Dt)"%(np.abs(AL(1)[np.ix_(r_,u_)]).max(),np.abs(AR(1)[np.ix_(z_,D_)]).max()))
