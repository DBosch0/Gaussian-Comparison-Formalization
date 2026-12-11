# Frozen-order-parameter interpolation for BEN (nonlinear loss), in (L,R)=((v1,v2),(Wc,rho)) coordinates.
# Omega_s = sqrt(s) tr(L^T X R) + sqrt(1-s)[sqrt(a) tr(g^T R Ah) + tr(h^T L Bh)] + f(L,R) + (1-s)[tr(L SL L^T)+tr(R SR R^T)]
import sys, os, numpy as np, warnings, time; warnings.filterwarnings("ignore")
from bencore import *
from limit_ben import solve_limit_ben
K=int(sys.argv[1]); M=int(sys.argv[2]); alpha=2.0; k=2*K; sy=lambda Y:(Y+Y.T)/2
fn="benlim_K%d_M%d_kap%s_src%s.npz"%(K,M,os.environ.get("KAP","2.0"),os.environ.get("SRCSCALE","1"))
if os.path.exists(fn): o=dict(np.load(fn,allow_pickle=True))
else:
    t0=time.time(); o=solve_limit_ben(K,alpha=alpha,M=M,iters=400); o={kk:v for kk,v in o.items() if not isinstance(v,(int,float)) or True}
    np.savez(fn,**{kk:np.asarray(v) for kk,v in o.items() if kk not in('y','h','Hm')},chiL=np.linalg.inv(o['Hm']).mean(0)); o=dict(np.load(fn,allow_pickle=True))
    print("limit solved in %.0fs, dif=%.1e it=%d"%(time.time()-t0,float(o['dif']),int(o['it'])))
b=basis(K); P,Pint,wq,G,PT=b['P'],b['Pint'],b['wq'],b['G'],b['PT']; I=np.eye(K); Z=np.zeros((K,K))
Ah,Bh,SL,SR,QL,QR=[np.asarray(o[x]) for x in ['Ah','Bh','SL','SR','KLn','KRp']]; SL,SR=sy(SL),sy(SR)
ONS=float(os.environ.get('ONS','1')); SLo,SRo=ONS*SL,ONS*SR
print('KAP=%s SRCSCALE=%s ONS=%g | eig Q_L:'%(os.environ.get('KAP','2.0'),os.environ.get('SRCSCALE','1'),ONS),np.round(np.linalg.eigvalsh(QL),4),' eig Q_R:',np.round(np.linalg.eigvalsh(QR),4))
J=np.block([[G,Z],[Z,I]]); Ji=np.linalg.inv(J); MW=(Pint*wq)@Pint.T
HpR=Ji.T@np.block([[lam*MW+np.outer(PT,PT),I],[I,-lam*I]])@Ji          # p-row Hessian in R coords (Wc,rho)
chiL0=np.asarray(o['chiL']); chiR0=np.linalg.inv(HpR+2*SR)
iv1,iv2,iW,ir=np.arange(K),np.arange(K,k),np.arange(K),np.arange(K,k)
print("K=%d M=%d | sign pattern: SL_v1v1 max=%.3f(<=0) SL_v2v2 min=%.3f(>=0) SR_WW min=%.3f(>=0) SR_rr max=%.3f(<=0)"%(K,M,
  np.linalg.eigvalsh(SL[np.ix_(iv1,iv1)]).max(),np.linalg.eigvalsh(SL[np.ix_(iv2,iv2)]).min(),np.linalg.eigvalsh(SR[np.ix_(iW,iW)]).min(),np.linalg.eigvalsh(SR[np.ix_(ir,ir)]).max()))
print("   Stein identities: |SL + chiR0/2| = %.1e  |SR + a chiL0/2| = %.1e  (|SL|=%.2f |SR|=%.2f)"%(np.abs(SL+chiR0/2).max(),np.abs(SR+alpha*chiL0/2).max(),np.abs(SL).max(),np.abs(SR).max()))
const=-np.trace(SL@QL)-np.trace(SR@QR)/alpha
def run(p,seed):
    n=int(alpha*p); rng=np.random.default_rng(seed)
    X=rng.standard_normal((n,p))/np.sqrt(p); eps=sigeps*rng.standard_normal(n)
    g=rng.standard_normal((p,k)); hh=rng.standard_normal((n,k)); sd=srcsd(K); sr=rng.standard_normal((p,K))*sd; sv=rng.standard_normal((n,K))*sd
    bR=np.hstack([np.zeros((p,K)),sr])
    def parts(L,R,s):
        V1=L[:,:K]@P; V2=L[:,K:]@P
        fn_=((-lstar(V1)+lstar(V2)-eps[:,None]*(V1-V2))*wq).sum()+np.sum(sv*L[:,:K])
        fp_=0.5*np.sum((R@HpR)*R)+np.sum(bR*R)
        val=np.sqrt(s)*np.trace(L.T@X@R)+np.sqrt(1-s)*(np.sqrt(alpha)*np.trace(g.T@R@Ah)+np.trace(hh.T@L@Bh))+fn_+fp_+(1-s)*(np.sum((L@SLo)*L)+np.sum((R@SRo)*R))
        g1=((-lstar1(V1)-eps[:,None])*wq)@P.T+sv; g2=((lstar1(V2)+eps[:,None])*wq)@P.T
        gL=np.sqrt(s)*X@R+np.sqrt(1-s)*hh@Bh+np.hstack([g1,g2])+2*(1-s)*L@SLo
        gR=np.sqrt(s)*X.T@L+np.sqrt(1-s)*np.sqrt(alpha)*g@Ah+R@HpR+bR+2*(1-s)*R@SRo
        D1=np.einsum('mq,kq,lq->mkl',wq*lstar2(V1),P,P); D2=np.einsum('mq,kq,lq->mkl',wq*lstar2(V2),P,P)
        Hn=np.zeros((n,k,k)); Hn[:,:K,:K]=-D1; Hn[:,K:,K:]=D2; Hn+=2*(1-s)*SLo
        H=np.zeros(((n+p)*k,(n+p)*k)); 
        for i in range(n): H[i*k:(i+1)*k,i*k:(i+1)*k]=Hn[i]
        H[n*k:,n*k:]=np.kron(np.eye(p),HpR+2*(1-s)*SRo); C=np.sqrt(s)*np.kron(X,np.eye(k)); H[:n*k,n*k:]=C; H[n*k:,:n*k]=C.T
        return val,np.concatenate([gL.ravel(),gR.ravel()]),H
    def saddle(L,R,s):
        for it in range(50):
            v,gr,H=parts(L,R,s); dx=np.linalg.solve(H,-gr); g0=np.linalg.norm(gr); t=1.0
            while t>1e-4:
                L2=L+t*dx[:n*k].reshape(n,k); R2=R+t*dx[n*k:].reshape(p,k)
                if np.linalg.norm(parts(L2,R2,s)[1])<=(1-0.1*t)*g0 or g0<1e-12: break
                t*=0.5
            L,R=L2,R2
            if np.abs(t*dx).max()<1e-11: break
        v,gr,H=parts(L,R,s); return L,R,v,np.abs(gr).max(),H
    L=np.zeros((n,k)); R=np.zeros((p,k)); out={}
    mn=np.r_[iv2,]; 
    idx_min=np.r_[np.concatenate([i*k+iv2 for i in range(n)]),n*k+np.concatenate([j*k+iW for j in range(p)])]
    idx_max=np.r_[np.concatenate([i*k+iv1 for i in range(n)]),n*k+np.concatenate([j*k+ir for j in range(p)])]
    for s in [0.0,0.5,1.0]:
        L,R,v,res,H=saddle(L,R,s); Hi=np.linalg.inv(H)
        cL=sum(Hi[i*k:(i+1)*k,i*k:(i+1)*k] for i in range(n))/n; cR=sum(Hi[n*k+j*k:n*k+(j+1)*k,n*k+j*k:n*k+(j+1)*k] for j in range(p))/p
        dG=max(np.abs(L.T@L/n-QL).max()/np.abs(QL).max(),np.abs(R.T@R/p-QR).max()/np.abs(QR).max())
        dX=max(np.abs(cL-chiL0).max()/np.abs(chiL0).max(),np.abs(cR-chiR0).max()/np.abs(chiR0).max())
        bm=min(np.linalg.eigvalsh(H[np.ix_(idx_min,idx_min)]).min(),np.linalg.eigvalsh(-H[np.ix_(idx_max,idx_max)]).min())
        out[s]=(v,res,dG,dX,bm,L.T@L/n,R.T@R/p,cL,cR)
    return out
for p in [int(a) for a in sys.argv[3].split(',')]:
    nseed=int(sys.argv[4]); rows=[]; drift=[]; driftc=[]
    for sd in range(nseed):
        o_=run(p,1000+sd); n=int(alpha*p)
        drift.append(np.r_[((o_[1.0][5]-o_[0.0][5])/np.abs(QL).max()).ravel(),((o_[1.0][6]-o_[0.0][6])/np.abs(QR).max()).ravel()])
        driftc.append(np.r_[((o_[1.0][7]-o_[0.0][7])/np.abs(chiL0).max()).ravel(),((o_[1.0][8]-o_[0.0][8])/np.abs(chiR0).max()).ravel()])
        rows.append([(o_[1.0][0]-o_[0.0][0])/n]+[o_[s][2] for s in (0,.5,1)]+[o_[s][3] for s in (0,.5,1)]+[min(o_[s][4] for s in (0,.5,1)),max(o_[s][1] for s in (0,.5,1))])
    r=np.array(rows)
    print("p=%3d (%d seeds): (V1-V0)/n = %.5f +- %.5f vs const %.5f | Gram dev s=0,.5,1: %.3f %.3f %.3f | response dev: %.3f %.3f %.3f | min block margin %.3f (mu=%.2f) | res %.0e"%(
        p,nseed,r[:,0].mean(),r[:,0].std()/np.sqrt(nseed),const,*r[:,1:4].mean(0),*r[:,4:7].mean(0),r[:,7].min(),min(lam,1/A_),r[:,8].max()),flush=True)
    d=np.array(drift); dc=np.array(driftc); i=np.abs(d.mean(0)).argmax(); j=np.abs(dc.mean(0)).argmax()
    print("        drift E[Gamma_1-Gamma_0] (max entry, rel): %.4f +- %.4f   drift E[chi_1-chi_0]: %.4f +- %.4f"%(abs(d.mean(0)[i]),d.std(0)[i]/np.sqrt(len(d)),abs(dc.mean(0)[j]),dc.std(0)[j]/np.sqrt(len(dc))),flush=True)
