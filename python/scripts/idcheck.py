# Monte-Carlo check of the exact integration-by-parts identities (O1) Gram-type observable, (O2) response observable, (V) value,
# for the BEN frozen path with ARBITRARY frozen parameters (identities hold for any S_L,S_R,A^,B^).
import sys, numpy as np, warnings; warnings.filterwarnings("ignore")
from bencore import *
K=2; k=2*K; alpha=2.0; p=int(sys.argv[1]); n=int(alpha*p); NS=int(sys.argv[2]); s=float(sys.argv[3]); d=(n+p)*k
b=basis(K); P,Pint,wq,G,PT=b['P'],b['Pint'],b['wq'],b['G'],b['PT']; I=np.eye(K); Z0=np.zeros((K,K))
J=np.block([[G,Z0],[Z0,I]]); Ji=np.linalg.inv(J); MW=(Pint*wq)@Pint.T
HpR=Ji.T@np.block([[lam*MW+np.outer(PT,PT),I],[I,-lam*I]])@Ji
r0=np.random.default_rng(7); sym=lambda M:(M+M.T)/2
SL=np.block([[-0.25*I,0.1*r0.standard_normal((K,K))],[np.zeros((K,K)),0.2*I]]); SL=sym(SL+np.triu(SL,1).T*0)
SR=sym(np.block([[0.3*I,0.15*r0.standard_normal((K,K))],[np.zeros((K,K)),-0.3*I]]))
Ah=sym(0.2*np.eye(k)+0.05*r0.standard_normal((k,k))); Bh=sym(0.3*np.eye(k)+0.05*r0.standard_normal((k,k)))
l3=lambda v: -3*kap*v*(1+v*v)**-2.5; l4=lambda v: 3*kap*(4*v*v-1)*(1+v*v)**-3.5
Xk=lambda X: np.kron(X,np.eye(k))
S0=np.zeros((d,d)); S0[:n*k,:n*k]=np.kron(np.eye(n),2*SL); S0[n*k:,n*k:]=np.kron(np.eye(p),2*SR)
Cpsi=np.zeros((d,d)); Cpsi[:n*k,:n*k]=np.kron(np.eye(n),Bh.T@Bh); Cpsi[n*k:,n*k:]=np.kron(np.eye(p),alpha*Ah.T@Ah)
def Sfull(A,part='all'):
    out=np.zeros((d,d)); AL=A[:n*k,:n*k].reshape(n,k,n,k); AR=A[n*k:,n*k:].reshape(p,k,p,k)
    if part in('all','d'):
        out[:n*k,:n*k]=np.kron(np.eye(n),np.einsum('jaj b->ab'.replace(' ',''),AR)/p); out[n*k:,n*k:]=np.kron(np.eye(p),np.einsum('iaib->ab',AL)/p)
    if part in('all','o'):
        ARL=A[n*k:,:n*k].reshape(p,k,n,k); B=np.einsum('jaib->iajb',ARL).reshape(n*k,p*k)/p   # block (L_i,R_j)=A_{R_j,L_i}
        out[:n*k,n*k:]=B; out[n*k:,:n*k]=B.T
    return out
def Wmat(L,R,part='all'):
    out=np.zeros((d,d))
    if part in('all','d'):
        out[:n*k,:n*k]=np.kron(np.eye(n),R.T@R/p); out[n*k:,n*k:]=np.kron(np.eye(p),L.T@L/p)
    if part in('all','o'):
        B=np.einsum('ja,ib->iajb',R,L).reshape(n*k,p*k)/p; out[:n*k,n*k:]=B; out[n*k:,:n*k]=B.T
    return out
def T3vec(L,v):  # matrix grad^3 f [v]  (row-local on L rows)
    V1=L[:,:K]@P; V2=L[:,K:]@P; vv=v[:n*k].reshape(n,k); M=np.zeros((d,d))
    c1=-(wq*l3(V1))*(vv[:,:K]@P); c2=(wq*l3(V2))*(vv[:,K:]@P)
    B1=np.einsum('iq,aq,bq->iab',c1,P,P); B2=np.einsum('iq,aq,bq->iab',c2,P,P)
    for i in range(n): M[i*k:i*k+K,i*k:i*k+K]=B1[i]; M[i*k+K:(i+1)*k,i*k+K:(i+1)*k]=B2[i]
    return M
def T3contr(L,N):  # w_c = sum_ab T_abc N_ab
    V1=L[:,:K]@P; V2=L[:,K:]@P; w=np.zeros(d)
    Nd=np.array([N[i*k:(i+1)*k,i*k:(i+1)*k] for i in range(n)])
    q1=np.einsum('aq,iab,bq->iq',P,Nd[:,:K,:K],P); q2=np.einsum('aq,iab,bq->iq',P,Nd[:,K:,K:],P)
    w1=(-(wq*l3(V1))*q1)@P.T; w2=((wq*l3(V2))*q2)@P.T; w[:n*k]=np.hstack([w1,w2]).ravel(); return w
def T4(L,A,N):
    V1=L[:,:K]@P; V2=L[:,K:]@P; tot=0.0
    Ad=np.array([A[i*k:(i+1)*k,i*k:(i+1)*k] for i in range(n)]); Nd=np.array([N[i*k:(i+1)*k,i*k:(i+1)*k] for i in range(n)])
    for sl,sg,V in [(slice(0,K),-1,V1),(slice(K,k),1,V2)]:
        a=np.einsum('aq,iab,bq->iq',P,Ad[:,sl,sl],P); c=np.einsum('aq,iab,bq->iq',P,Nd[:,sl,sl],P); tot+=sg*np.sum(wq*l4(V)*a*c)
    return tot
def Tcal(L,A,Hi,N):
    lamv,Zv=np.linalg.eigh(A); return sum(lv*np.trace(T3vec(L,z)@Hi@T3vec(L,z)@N) for lv,z in zip(lamv,Zv.T) if abs(lv)>1e-14)
def sample(rng):
    X=rng.standard_normal((n,p))/np.sqrt(p); eps=sigeps*rng.standard_normal(n); g=rng.standard_normal((p,k)); hh=rng.standard_normal((n,k))
    sd=srcsd(K); sr=rng.standard_normal((p,K))*sd; sv=rng.standard_normal((n,K))*sd; bR=np.hstack([np.zeros((p,K)),sr])
    psi=np.concatenate([(hh@Bh).ravel(),(np.sqrt(alpha)*g@Ah).ravel()])
    def grad_hess(L,R):
        V1=L[:,:K]@P; V2=L[:,K:]@P
        g1=((-lstar1(V1)-eps[:,None])*wq)@P.T+sv; g2=((lstar1(V2)+eps[:,None])*wq)@P.T
        gL=np.sqrt(s)*X@R+np.hstack([g1,g2])+2*(1-s)*L@SL; gR=np.sqrt(s)*X.T@L+R@HpR+bR+2*(1-s)*R@SR
        gr=np.concatenate([gL.ravel(),gR.ravel()])+np.sqrt(1-s)*psi
        D1=np.einsum('mq,kq,lq->mkl',wq*lstar2(V1),P,P); D2=np.einsum('mq,kq,lq->mkl',wq*lstar2(V2),P,P)
        H=np.zeros((d,d))
        for i in range(n): H[i*k:i*k+K,i*k:i*k+K]=-D1[i]; H[i*k+K:(i+1)*k,i*k+K:(i+1)*k]=D2[i]
        H[n*k:,n*k:]=np.kron(np.eye(p),HpR); H+=(1-s)*S0; C=np.sqrt(s)*Xk(X); H[:n*k,n*k:]=C; H[n*k:,:n*k]=C.T
        return gr,H
    L=np.zeros((n,k)); R=np.zeros((p,k))
    for it in range(40):
        gr,H=grad_hess(L,R); dx=np.linalg.solve(H,-gr); L=L+dx[:n*k].reshape(n,k); R=R+dx[n*k:].reshape(p,k)
        if np.abs(dx).max()<1e-13: break
    gr,H=grad_hess(L,R); Hi=np.linalg.inv(H); x=np.concatenate([L.ravel(),R.ravel()])
    Xm=np.zeros((d,d)); Xm[:n*k,n*k:]=Xk(X); Xm[n*k:,:n*k]=Xk(X).T
    dsg=Xm@x/(2*np.sqrt(s))-psi/(2*np.sqrt(1-s))-S0@x; dsx=-Hi@dsg
    # observables
    ThL=sym(np.random.default_rng(11).standard_normal((k,k))); ThR=sym(np.random.default_rng(12).standard_normal((k,k)))
    gPhi=np.concatenate([(2*L@ThL/n).ravel(),(2*R@ThR/p).ravel()]); H2Phi=np.zeros((d,d)); H2Phi[:n*k,:n*k]=np.kron(np.eye(n),2*ThL/n); H2Phi[n*k:,n*k:]=np.kron(np.eye(p),2*ThR/p)
    Pi=np.zeros((d,d)); Pi[:n*k,:n*k]=np.kron(np.eye(n),ThL/n); Pi[n*k:,n*k:]=np.kron(np.eye(p),ThR/p)
    W=Wmat(L,R); Kx=Hi@W@Hi; KQ=Hi@Cpsi@Hi; Dlt=Sfull(Hi)+S0
    # (O1)
    u=Hi@gPhi; lhs1=gPhi@dsx
    t1=[u@Dlt@x, -0.5*np.trace(T3vec(L,u)@(Kx-KQ)), 0.5*np.trace(H2Phi@(Kx-KQ))]
    # (O2)
    N=Hi@Pi@Hi; dsH=Xm/(2*np.sqrt(s))-S0+T3vec(L,dsx); lhs2=-np.trace(N@dsH)
    w=T3contr(L,N); v=Hi@w
    C1=0.0
    for i in range(n):
        for j in range(p):
            Ex=np.zeros(d); Ex[i*k:(i+1)*k]=R[j]; Ex[n*k+j*k:n*k+(j+1)*k]=L[i]; q=Hi@Ex
            M=Hi@T3vec(L,q)@N; C1+=np.trace(M[n*k+j*k:n*k+(j+1)*k,i*k:(i+1)*k])+np.trace(M[i*k:(i+1)*k,n*k+j*k:n*k+(j+1)*k])
    C1/=p
    t2=[np.trace(N@Dlt), -v@Dlt@x, 0.5*np.trace(T3vec(L,v)@(Kx-KQ)), -0.5*T4(L,Kx-KQ,N), Tcal(L,Kx,Hi,N)-Tcal(L,KQ,Hi,N), -2*C1]
    # (V)
    Zv=np.trace(L.T@X@R); Sx=0.5*x@S0@x; lhsv=Zv/(2*np.sqrt(s))-psi@x/(2*np.sqrt(1-s))-Sx
    tv=[-0.5*np.trace(Hi@(W-Cpsi)), -Sx]
    return lhs1,t1,lhs2,t2,lhsv,tv
rng=np.random.default_rng(int(1e6*s)+p); out=[sample(rng) for _ in range(NS)]
def rep(name,lhs,terms,labels):
    lhs=np.array(lhs); T=np.array(terms); rhs=T.sum(1); dif=lhs-rhs
    print("%s: E[LHS]=%+.5f +- %.5f   E[RHS]=%+.5f   E[LHS-RHS]=%+.5f +- %.5f  (%.1f sigma)"%(name,lhs.mean(),lhs.std()/np.sqrt(len(lhs)),rhs.mean(),dif.mean(),dif.std()/np.sqrt(len(dif)),abs(dif.mean())/(dif.std()/np.sqrt(len(dif)))))
    print("      terms: "+"  ".join("%s=%+.5f"%(l,m) for l,m in zip(labels,T.mean(0))))
    for i,l in enumerate(labels):   # sensitivity: flipping one term's sign
        dd=lhs-(rhs-2*T[:,i]); print("      flip %-6s -> discrepancy %.1f sigma"%(l,abs(dd.mean())/(dd.std()/np.sqrt(len(dd)))),end=";")
    print()
print("p=%d n=%d K=%d s=%.2f  N=%d samples"%(p,n,K,s,NS))
rep("(O1) Gram obs ",[o[0] for o in out],[o[1] for o in out],["dS","d3f","d2Phi"])
rep("(O2) response ",[o[2] for o in out],[o[3] for o in out],["trNdS","vdSx","d3f","d4f","T33","-2C1"])
rep("(V)  value    ",[o[4] for o in out],[o[5] for o in out],["trHW","Onsag"])
