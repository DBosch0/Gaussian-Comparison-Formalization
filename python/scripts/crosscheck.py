# Size of the crossing terms (S_o partial transpose, low-rank R in W, C1) vs n, for normalised Gram/response observables.
import sys, numpy as np
pp=int(sys.argv[1]); NS=int(sys.argv[2]); sys.argv=['idcheck.py',str(pp),'1','0.5']
exec(open('idcheck.py').read().split("def sample(rng):")[0])
def sample(rng):
    X=rng.standard_normal((n,p))/np.sqrt(p); eps=sigeps*rng.standard_normal(n); g=rng.standard_normal((p,k)); hh=rng.standard_normal((n,k))
    sd=srcsd(K); sr=rng.standard_normal((p,K))*sd; sv=rng.standard_normal((n,K))*sd; bR=np.hstack([np.zeros((p,K)),sr])
    psi=np.concatenate([(hh@Bh).ravel(),(np.sqrt(alpha)*g@Ah).ravel()]); L=np.zeros((n,k)); R=np.zeros((p,k))
    for it in range(40):
        V1=L[:,:K]@P; V2=L[:,K:]@P
        g1=((-lstar1(V1)-eps[:,None])*wq)@P.T+sv; g2=((lstar1(V2)+eps[:,None])*wq)@P.T
        gL=np.sqrt(s)*X@R+np.hstack([g1,g2])+2*(1-s)*L@SL; gR=np.sqrt(s)*X.T@L+R@HpR+bR+2*(1-s)*R@SR
        gr=np.concatenate([gL.ravel(),gR.ravel()])+np.sqrt(1-s)*psi
        D1=np.einsum('mq,kq,lq->mkl',wq*lstar2(V1),P,P); D2=np.einsum('mq,kq,lq->mkl',wq*lstar2(V2),P,P)
        H=np.zeros((d,d))
        for i in range(n): H[i*k:i*k+K,i*k:i*k+K]=-D1[i]; H[i*k+K:(i+1)*k,i*k+K:(i+1)*k]=D2[i]
        H[n*k:,n*k:]=np.kron(np.eye(p),HpR); H+=(1-s)*S0; C=np.sqrt(s)*Xk(X); H[:n*k,n*k:]=C; H[n*k:,:n*k]=C.T
        dx=np.linalg.solve(H,-gr); L=L+dx[:n*k].reshape(n,k); R=R+dx[n*k:].reshape(p,k)
        if np.abs(dx).max()<1e-13: break
    Hi=np.linalg.inv(H); x=np.concatenate([L.ravel(),R.ravel()])
    ThL=sym(np.random.default_rng(11).standard_normal((k,k))); ThR=sym(np.random.default_rng(12).standard_normal((k,k)))
    gPhi=np.concatenate([(2*L@ThL/n).ravel(),(2*R@ThR/p).ravel()]); H2Phi=np.zeros((d,d)); H2Phi[:n*k,:n*k]=np.kron(np.eye(n),2*ThL/n); H2Phi[n*k:,n*k:]=np.kron(np.eye(p),2*ThR/p)
    Pi=np.zeros((d,d)); Pi[:n*k,:n*k]=np.kron(np.eye(n),ThL/n); Pi[n*k:,n*k:]=np.kron(np.eye(p),ThR/p)
    u=Hi@gPhi; N=Hi@Pi@Hi; v=Hi@T3contr(L,N); So=Sfull(Hi,'o'); Ko=Hi@Wmat(L,R,'o')@Hi; Kd=Hi@(Wmat(L,R,'d')-Cpsi)@Hi; Sd=Sfull(Hi,'d')+S0
    O1x=u@So@x+0.5*np.trace(H2Phi@Ko)-0.5*np.trace(T3vec(L,u)@Ko)
    O1d=u@Sd@x+0.5*np.trace(H2Phi@Kd)-0.5*np.trace(T3vec(L,u)@Kd)
    # C1 (vectorised over rows): q_ij = Hi[:,L_i] R_j + Hi[:,R_j] L_i
    V1=L[:,:K]@P; V2=L[:,K:]@P; a1=-(wq*l3(V1)); a2=(wq*l3(V2)); C1=0.0; Nr=N[:n*k].reshape(n,k,d)
    for i in range(n):
        for j in range(p):
            q=Hi[:,i*k:(i+1)*k]@R[j]+Hi[:,n*k+j*k:n*k+(j+1)*k]@L[i]; qq=q[:n*k].reshape(n,k)
            c1=a1*(qq[:,:K]@P); c2=a2*(qq[:,K:]@P)
            Dq=np.zeros((n,k,k)); Dq[:,:K,:K]=np.einsum('iq,aq,bq->iab',c1,P,P); Dq[:,K:,K:]=np.einsum('iq,aq,bq->iab',c2,P,P)
            DN=np.einsum('rab,rbm->ram',Dq,Nr).reshape(n*k,d)              # (D_q N)[L rows,:]
            M_RL=Hi[n*k+j*k:n*k+(j+1)*k,:n*k]@DN[:,i*k:(i+1)*k]; M_LR=Hi[i*k:(i+1)*k,:n*k]@DN[:,n*k+j*k:n*k+(j+1)*k]
            C1+=np.trace(M_RL)+np.trace(M_LR)
    C1/=p
    O2x=np.trace(N@So)-v@So@x+0.5*np.trace(T3vec(L,v)@Ko)-0.5*T4(L,Ko,N)+Tcal(L,Ko,Hi,N)-2*C1
    O2d=np.trace(N@Sd)-v@Sd@x
    return O1x,O1d,O2x,O2d,C1
rng=np.random.default_rng(5+pp); r=np.array([sample(rng) for _ in range(NS)])
print("p=%3d n=%3d: RMS crossing part  O1: %.2e  O2: %.2e  (C1 alone %.2e) | RMS first-order part  O1: %.2e  O2: %.2e"%(p,n,*np.sqrt((r[:,[0,2,4]]**2).mean(0)),*np.sqrt((r[:,[1,3]]**2).mean(0))),flush=True)
