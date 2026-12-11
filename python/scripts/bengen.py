# BEN with a general smooth convex separable regulariser r (nonlinear R-rows), plus observable comparison s=0 vs s=1.
#   r(w) = LAMR/2 w^2 + GAMMA (sqrt(1+w^2)-1)          (strongly convex iff LAMR>0)
# Rows of R in xi-coordinates xi=(a,rho): a = Legendre coeffs of w', w(t)=a.Phi(t);  R_row = J xi  with J=diag(G,I).
# usage: python3 bengen.py K M p1,p2,... nseed        env: GAMMA (default 1), LAMR (default 0.3), KAP, SRCSCALE
import sys, os, time, numpy as np, warnings; warnings.filterwarnings("ignore")
from scipy.linalg import sqrtm, solve_sylvester
from bencore import *
GAM=float(os.environ.get("GAMMA","1.0")); LAMR=float(os.environ.get("LAMR",str(lam)))
r0=lambda w: LAMR/2*w*w+GAM*(np.sqrt(1+w*w)-1)
r1=lambda w: LAMR*w+GAM*w/np.sqrt(1+w*w)
r2=lambda w: LAMR+GAM/(1+w*w)**1.5
sy=lambda Y:(Y+Y.T)/2; psd=lambda S: np.real(sqrtm(sy(S)))
alpha=2.0
def setup(K):
    b=basis(K); I=np.eye(K); Z=np.zeros((K,K)); J=np.block([[b['G'],Z],[Z,I]]); return b,J
def prow(Xi,b,K):
    """value, gradient, Hessian of f^R per row (xi=(a,rho)), without sources/Onsager."""
    P,Pint,wq,PT=b['P'],b['Pint'],b['wq'],b['PT']; a=Xi[:,:K]; rho=Xi[:,K:]
    W=a@Pint; Rt=rho@P; aT=a@PT
    val=(wq*(r0(W)-r0(-Rt))).sum(1)+(rho*a).sum(1)+0.5*aT**2
    ga=(wq*r1(W))@Pint.T+rho+PT[None,:]*aT[:,None]; gr=(wq*r1(-Rt))@P.T+a
    m=len(Xi); H=np.zeros((m,2*K,2*K))
    H[:,:K,:K]=np.einsum('mq,kq,lq->mkl',wq*r2(W),Pint,Pint)+np.outer(PT,PT); H[:,K:,K:]=-np.einsum('mq,kq,lq->mkl',wq*r2(-Rt),P,P)
    H[:,:K,K:]=np.eye(K); H[:,K:,:K]=np.eye(K)
    return val,np.concatenate([ga,gr],1),H
def nrow(Y,eps,b,K):
    P,wq=b['P'],b['wq']; V1=Y[:,:K]@P; V2=Y[:,K:]@P
    val=(wq*(-lstar(V1)+lstar(V2)-eps[:,None]*(V1-V2))).sum(1)
    g1=(wq*(-lstar1(V1)-eps[:,None]))@P.T; g2=(wq*(lstar1(V2)+eps[:,None]))@P.T
    H=np.zeros((len(Y),2*K,2*K)); H[:,:K,:K]=-np.einsum('mq,kq,lq->mkl',wq*lstar2(V1),P,P); H[:,K:,K:]=np.einsum('mq,kq,lq->mkl',wq*lstar2(V2),P,P)
    return val,np.concatenate([g1,g2],1),H
def newton_rows(fun,Y,lin,Q2,maxit=60):
    """saddle of rows: fun(Y)->(val,grad,H) plus linear term lin (rows) plus quadratic Y Q2 Y^T (Q2 symmetric)."""
    for it in range(maxit):
        _,g,H=fun(Y); g=g+lin+2*Y@Q2; H=H+2*Q2
        dY=-np.linalg.solve(H,g[:,:,None])[:,:,0]; Y=Y+dY
        if np.abs(dY).max()<1e-12: break
    _,g,H=fun(Y); return Y,H+2*Q2
def solve_limit_gen(K,M=100000,seed=0,iters=400,damp=0.3,verbose=False):
    b,J=setup(K); k=2*K; sd=srcsd(K); rng=np.random.default_rng(seed)
    eps=sigeps*rng.standard_normal(M); h=rng.standard_normal((M,k)); sv=rng.standard_normal((M,K))*sd
    g=rng.standard_normal((M,k)); sr=rng.standard_normal((M,K))*sd
    Ah=np.eye(k)*0.3; Bh=np.eye(k)*0.3; SL=np.zeros((k,k)); SR=np.zeros((k,k)); Y=np.zeros((M,k)); Xi=np.zeros((M,k))
    for it in range(iters):
        linp=np.hstack([np.zeros((M,K)),sr])+np.sqrt(alpha)*(g@Ah.T)@J          # rows: J^T (sqrt(a) Ah g) + (0,s_rho)
        Xi,Hp=newton_rows(lambda U: prow(U,b,K),Xi,linp,J.T@SR@J)
        R=Xi@J.T; ERR=R.T@R/M; ERg=R.T@g/M; chiR=np.einsum('ab,mbc,dc->ad',J,np.linalg.inv(Hp),J)/M
        linn=np.hstack([sv,np.zeros((M,K))])+h@Bh.T
        Y,Hn=newton_rows(lambda U: nrow(U,eps,b,K),Y,linn,SL)
        ELL=Y.T@Y/M; ELh=Y.T@h/M; chiL=np.linalg.inv(Hn).mean(0)
        Ahn,Bhn=psd(ELL),psd(ERR); SLn=-0.5*sy(chiR); SRn=-0.5*alpha*sy(chiL)
        dif=max(abs(Ahn-Ah).max(),abs(Bhn-Bh).max(),abs(SLn-SL).max(),abs(SRn-SR).max())
        Ah,Bh,SL,SR=[(1-damp)*o+damp*nw for o,nw in [(Ah,Ahn),(Bh,Bhn),(SL,SLn),(SR,SRn)]]
        if verbose and it%20==0: print(it,dif,flush=True)
        if dif<1e-10: break
    # Stein identities E[R g^T] = -sqrt(alpha) chi_R A^, E[L h^T] = -chi_L B^ (Monte Carlo check, relative)
    stein=max(abs(ERg+np.sqrt(alpha)*chiR@Ah).max()/abs(ERg).max(),abs(ELh+chiL@Bh).max()/abs(ELh).max())
    return dict(Ah=Ah,Bh=Bh,SL=SL,SR=SR,QL=ELL,QR=ERR,chiL=chiL,chiR=chiR,dif=dif,it=it,stein=stein,
                # row-law samples for the s=0 side of observables (exact law of the decoupled rows)
                Ysamp=Y[:20000],Xisamp=Xi[:20000])
if __name__=="__main__":
    K=int(sys.argv[1]); M=int(sys.argv[2]); ps=[int(x) for x in sys.argv[3].split(',')]; nseed=int(sys.argv[4]); k=2*K
    tag="K%d_M%d_gam%s_lamr%s_kap%s_src%s"%(K,M,GAM,LAMR,os.environ.get("KAP","2.0"),os.environ.get("SRCSCALE","1"))
    fn="bengen_%s.npz"%tag
    if os.path.exists(fn): o=dict(np.load(fn))
    else:
        t0=time.time(); o=solve_limit_gen(K,M); np.savez(fn,**o); print("limit solved in %.0fs, it=%d dif=%.1e"%(time.time()-t0,o['it'],o['dif']),flush=True)
    b,J=setup(K); P,Pint,wq,PT=b['P'],b['Pint'],b['wq'],b['PT']; Ji=np.linalg.inv(J)
    Ah,Bh,SL,SR,QL,QR,chiL0,chiR0=[o[x] for x in ['Ah','Bh','SL','SR','QL','QR','chiL','chiR']]
    const=0.5*(np.trace(chiR0@QL)+np.trace(chiL0@QR))
    print("GAMMA=%g LAMR=%g | mu=min(LAMR,1/A)=%.2f | Stein (MC, rel) %.1e | sign pattern: SL_v1 max %.3f  SL_v2 min %.3f  SR_W min %.3f  SR_rho max %.3f | c*=%.5f"%(
        GAM,LAMR,min(LAMR,1/A_),o['stein'],np.linalg.eigvalsh(SL[:K,:K]).max(),np.linalg.eigvalsh(SL[K:,K:]).min(),np.linalg.eigvalsh(SR[:K,:K]).min(),np.linalg.eigvalsh(SR[K:,K:]).max(),const),flush=True)
    # ---------- observables (functions of the saddle and row inputs; X-free unless stated) ----------
    th=np.random.default_rng(3).standard_normal(k); th/=np.linalg.norm(th)
    def wT(Xi): return Xi[:,:K]@PT                     # w_j(T)
    phiT=np.array([np.sqrt((2*l+1)/T) for l in range(K)])            # phi_l(T)
    def resT(Y): return lstar1(Y[:,:K]@phiT)                           # residual at t=T: r = (psi*)'(v1(T))
    def observables(L,R,Xi,X=None,eps=None):
        n,p=len(L),len(R); GR=R.T@R/p; GL=L.T@L/n; f=np.tanh(R@th); wt=wT(Xi); rt=resT(L)
        out=dict(logdet=np.log(np.linalg.det(np.eye(k)+GR))+np.log(np.linalg.det(np.eye(k)+GL)),        # smooth, non-separable
                 tanh_mean=f.mean(),                                                                           # separable, smooth
                 abs_wT=np.abs(wt).mean(),                                                                     # separable, Lipschitz, non-smooth
                 pair=(f.sum()**2-(f*f).sum())/(p*(p-1)),                                                      # two-row U-statistic (chaos)
                 res2=(rt**2).mean(),                                                                          # training residual via BEN variable v1
                 row1=np.tanh(R[0]@th),                                                                        # single coordinate (exchangeability)
                 nfluct=n*((GL-QL)[0,0])**2+p*((GR-QR)[0,0])**2)                                               # un-normalised fluctuation (negative control)
        if X is not None:
            out['XR']=np.sum((X@R)**2)/n                                          # X-dependent (negative control)
            out['res2_X']=np.mean((X@wt-eps)**2)                                                               # residual recomputed with X (negative control)
        return out
    def run(p,seed):
        n=int(alpha*p); rng=np.random.default_rng(1000+seed)
        X=rng.standard_normal((n,p))/np.sqrt(p); eps=sigeps*rng.standard_normal(n)
        g=rng.standard_normal((p,k)); hh=rng.standard_normal((n,k)); sd=srcsd(K); sr=rng.standard_normal((p,K))*sd; sv=rng.standard_normal((n,K))*sd
        S0xi=J.T@SR@J
        def parts(Y,Xi,s):
            R=Xi@J.T
            vn,gn,Hn=nrow(Y,eps,b,K); vp,gp,Hp=prow(Xi,b,K)
            linn=np.hstack([sv,np.zeros((n,K))])+np.sqrt(1-s)*hh@Bh.T
            linp=np.hstack([np.zeros((p,K)),sr])+np.sqrt(1-s)*np.sqrt(alpha)*(g@Ah.T)@J
            val=np.sqrt(s)*np.sum(Y*(X@R))+vn.sum()+vp.sum()+np.sum(linn*Y)+np.sum(linp*Xi)+(1-s)*(np.sum((Y@SL)*Y)+np.sum((Xi@S0xi)*Xi))
            gY=gn+linn+2*(1-s)*Y@SL+np.sqrt(s)*X@R; gX=gp+linp+2*(1-s)*Xi@S0xi+np.sqrt(s)*(X.T@Y)@J
            d=(n+p)*k; H=np.zeros((d,d))
            for i in range(n): H[i*k:(i+1)*k,i*k:(i+1)*k]=Hn[i]+2*(1-s)*SL
            for j in range(p): H[n*k+j*k:n*k+(j+1)*k,n*k+j*k:n*k+(j+1)*k]=Hp[j]+2*(1-s)*S0xi
            C=np.sqrt(s)*np.kron(X,J); H[:n*k,n*k:]=C; H[n*k:,:n*k]=C.T
            return val,np.concatenate([gY.ravel(),gX.ravel()]),H
        Y=np.zeros((n,k)); Xi=np.zeros((p,k)); res={}
        for s in [0.0,1.0]:
            for it in range(60):
                v,gr,H=parts(Y,Xi,s); dx=np.linalg.solve(H,-gr); g0=np.linalg.norm(gr); t=1.0
                while True:
                    Y2=Y+t*dx[:n*k].reshape(n,k); X2=Xi+t*dx[n*k:].reshape(p,k)
                    if np.linalg.norm(parts(Y2,X2,s)[1])<=(1-0.1*t)*g0 or t<1e-4 or g0<1e-12: break
                    t*=0.5
                Y,Xi=Y2,X2
                if np.abs(t*dx).max()<1e-11: break
            v,gr,H=parts(Y,Xi,s); Hi=np.linalg.inv(H); R=Xi@J.T
            # transform to (L,R) coordinates for block margin + responses
            T_=np.eye((n+p)*k);
            for j in range(p): T_[n*k+j*k:n*k+(j+1)*k,n*k+j*k:n*k+(j+1)*k]=Ji
            HLR=T_.T@H@T_
            imin=np.r_[np.concatenate([i*k+np.arange(K,k) for i in range(n)]),n*k+np.concatenate([j*k+np.arange(K) for j in range(p)])]
            imax=np.r_[np.concatenate([i*k+np.arange(K) for i in range(n)]),n*k+np.concatenate([j*k+np.arange(K,k) for j in range(p)])]
            bm=min(np.linalg.eigvalsh(HLR[np.ix_(imin,imin)]).min(),np.linalg.eigvalsh(-HLR[np.ix_(imax,imax)]).min())
            cL=sum(Hi[i*k:(i+1)*k,i*k:(i+1)*k] for i in range(n))/n
            cR=sum(J@Hi[n*k+j*k:n*k+(j+1)*k,n*k+j*k:n*k+(j+1)*k]@J.T for j in range(p))/p
            res[s]=dict(V=v,res=np.abs(gr).max(),bm=bm,GL=Y.T@Y/n,GR=R.T@R/p,cL=cL,cR=cR,obs=observables(Y,R,Xi,X,eps))
        return res
    for p in ps:
        rows=[]; t0=time.time()
        for sd_ in range(nseed): rows.append(run(p,sd_))
        n=int(alpha*p)
        dV=np.array([(r[1.0]['V']-r[0.0]['V'])/n for r in rows])
        dG=np.array([max(np.abs(r[1.0]['GL']-r[0.0]['GL']).max()/np.abs(QL).max(),np.abs(r[1.0]['GR']-r[0.0]['GR']).max()/np.abs(QR).max()) for r in rows])
        dGm=np.mean([np.r_[((r[1.0]['GL']-r[0.0]['GL'])/np.abs(QL).max()).ravel(),((r[1.0]['GR']-r[0.0]['GR'])/np.abs(QR).max()).ravel()] for r in rows],0)
        dGs=np.std([np.r_[((r[1.0]['GL']-r[0.0]['GL'])/np.abs(QL).max()).ravel(),((r[1.0]['GR']-r[0.0]['GR'])/np.abs(QR).max()).ravel()] for r in rows],0)/np.sqrt(nseed)
        dX=np.mean([np.r_[((r[1.0]['cL']-r[0.0]['cL'])/np.abs(chiL0).max()).ravel(),((r[1.0]['cR']-r[0.0]['cR'])/np.abs(chiR0).max()).ravel()] for r in rows],0)
        dXs=np.std([np.r_[((r[1.0]['cL']-r[0.0]['cL'])/np.abs(chiL0).max()).ravel(),((r[1.0]['cR']-r[0.0]['cR'])/np.abs(chiR0).max()).ravel()] for r in rows],0)/np.sqrt(nseed)
        i=np.abs(dGm).argmax(); j=np.abs(dX).argmax()
        print("p=%3d (%d seeds, %.0fs): (V1-V0)/n=%.5f+-%.5f vs c*=%.5f | Gram drift %.4f+-%.4f | resp drift %.4f+-%.4f | block margin %.3f | res %.0e"%(
            p,nseed,time.time()-t0,dV.mean(),dV.std()/np.sqrt(nseed),const,abs(dGm[i]),dGs[i],abs(dX[j]),dXs[j],min(min(r[s]['bm'] for s in (0,1)) for r in rows),max(max(r[s]['res'] for s in (0,1)) for r in rows)),flush=True)
        for key in rows[0][1.0]['obs']:
            a=np.array([r[1.0]['obs'][key]-r[0.0]['obs'][key] for r in rows]); m1=np.mean([r[1.0]['obs'][key] for r in rows])
            print("      obs %-9s  E[zeta(x1)]=%+.5f   E[zeta(x1)-zeta(x0)] = %+.5f +- %.5f  (%.1f sigma)"%(key,m1,a.mean(),a.std()/np.sqrt(nseed),abs(a.mean())/(a.std()/np.sqrt(nseed)+1e-15)),flush=True)
