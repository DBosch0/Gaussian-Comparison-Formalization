# Deterministic (MP-level) Gram identity Gamma_s = Q for all s, and exact pencil criterion for the all-X gap bound. y~=(L,R) coordinates.
import sys, numpy as np, warnings; warnings.filterwarnings("ignore")
creg_in=float(sys.argv[1]); pp=40
sys.argv=[sys.argv[0],str(pp),str(creg_in),"1"]; exec(open('guerra2.py').read().split("def Om_s")[0])
import jax, jax.numpy as jnp
from numpy.linalg import inv, eigvals, norm
k=2*K; Ji=inv(Jm)
AL=lambda s: Hn_-(1-s)*Pp
AR=lambda s: Ji.T@Hp_@Ji-(1-s)*alpha*Pn
Kt=lambda s,sg: np.block([[AL(s),np.sqrt(s)*sg*np.eye(k)],[np.sqrt(s)*sg*np.eye(k),AR(s)]])
# source covariances: L-rows c=(0, -eps m + s2); R-rows from f at the point R=0, mapped to rho-coords
BLf=np.zeros((k,k)); BLf[K:,K:]=sig**2*np.outer(m,m)+np.eye(K)
def gradR(ws,s1):
    a=np.outer(ws,m)@np.linalg.inv(G.T); x=np.concatenate([a.ravel(),np.zeros(n*K),np.zeros(p*K),np.zeros(n*K)])
    dat=(jnp.asarray(ws),jnp.zeros(n),None,None,None,None,jnp.asarray(s1),jnp.zeros((n,K)))
    gx=np.asarray(jax.grad(f)(jnp.asarray(x),dat)); ga=gx[:p*K].reshape(p,K); gz=gx[p*K+n*K:2*p*K+n*K].reshape(p,K)
    return np.hstack([ga,gz])@Ji                      # rows: grad_rho = J^{-T} grad_xi
u=gradR(np.ones(p),np.zeros((p,K)))[0]; S1=np.zeros((p,K)); S1[:K]=np.eye(K); V=gradR(np.zeros(p),S1)[:K]
BRf=np.outer(u,u)+V.T@V
# MP quadrature for sigma^2
a_,b_=np.sqrt(alpha)-1,np.sqrt(alpha)+1; x_,w_=np.polynomial.legendre.leggauss(600)
lam_=(x_+1)/2*(b_**2-a_**2)+a_**2; wl=w_*(b_**2-a_**2)/2*np.sqrt((b_**2-lam_)*(lam_-a_**2))/(2*np.pi*lam_)
def Gram(s):
    BL=BLf+(1-s)*QR; BR=BRf+(1-s)*alpha*QL; B=np.block([[BL,np.zeros((k,k))],[np.zeros((k,k)),BR]])
    GL=(1-1/alpha)*inv(AL(s))@BL@inv(AL(s)); GR=np.zeros((k,k))
    for l_,w in zip(lam_,wl):
        Ki=inv(Kt(s,np.sqrt(l_))); Y=Ki@B@Ki; GL+=w*Y[:k,:k]/alpha; GR+=w*Y[k:,k:]
    return GL,GR
print("creg=%g  (|Q_L|=%.3f |Q_R|=%.3f)"%(creg,norm(QL),norm(QR)))
for s in [0,0.25,0.5,0.75,1.0]:
    GL,GR=Gram(s); print("  s=%.2f  |Gamma_L(s)-Q_L| = %.1e   |Gamma_R(s)-Q_R| = %.1e"%(s,norm(GL-QL),norm(GR-QR)))
# all-X gap bound: K~_s(tau) singular for some tau>=0  <=>  A_L(s)A_R(s) has an eigenvalue in [0,inf)
worst=np.inf
for s in np.linspace(0,1,2001):
    ev=eigvals(AL(s)@AR(s)); d=np.where(ev.real>=0,np.abs(ev.imag),np.abs(ev)).min(); worst=min(worst,d)
print("  min_s dist(spec(A_L A_R), [0,inf)) = %.3e   (A_L invertible: min|eig A_L| = %.3f)"%(worst,min(np.abs(np.linalg.eigvalsh(AL(s))).min() for s in np.linspace(0,1,201))))
print("  spec(A_L(1)A_R(1)) =",np.round(np.sort_complex(eigvals(AL(1)@AR(1))),3))
