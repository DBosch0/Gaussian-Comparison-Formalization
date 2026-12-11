# Zero-temperature k=2 orbit model, exact inner maximisation:  L = L0 O(theta), R = R0 O(phi), Q_L = Q_R = I.
#   H_t = sqrt(t n) tr(G O(phi-theta)) + sqrt((1-t) n)[tr(A O(phi)) + tr(B O(theta))] + n c1 cos(theta+phi) - n c2 cos(phi)
#   is P(phi) cos(theta) + S(phi) sin(theta) + C(phi), so max_theta H = C + sqrt(P^2+S^2) exactly; V_t = min_phi of that.
# Prediction (second-order Laplace expansion):  E V_t = n(c1-c2) + 1/c1 - (2+2t)/c2 + o(1),
#   hence E V_1 - E V_0 -> -2/c2 < 0: Gordon's inequality fails at finite n for k=2, by O(1).
# Variance reduction: subtract r_t(0) = H_t(0,0) - f(0,0), which has mean zero.
import sys, numpy as np
def V(t,n,c1,c2,G,A,B,phi):
    g1,g2=G[0,0]+G[1,1],G[1,0]-G[0,1]; a1,a2=A[0,0]+A[1,1],A[1,0]-A[0,1]; b1,b2=B[0,0]+B[1,1],B[1,0]-B[0,1]
    st,su=np.sqrt(t*n),np.sqrt((1-t)*n); c,s=np.cos(phi),np.sin(phi)
    P=n*c1*c+st*(g1*c+g2*s)+su*b1
    S=-n*c1*s+st*(g1*s-g2*c)+su*b2
    C=su*(a1*c+a2*s)-n*c2*c
    val=C+np.sqrt(P*P+S*S); i=np.argmin(val)
    # local refinement around the grid minimiser
    d=phi[1]-phi[0]; loc=phi[i]+np.linspace(-d,d,201); c,s=np.cos(loc),np.sin(loc)
    P=n*c1*c+st*(g1*c+g2*s)+su*b1; S=-n*c1*s+st*(g1*s-g2*c)+su*b2; C=su*(a1*c+a2*s)-n*c2*c
    v=(C+np.sqrt(P*P+S*S)).min()
    return v-(st*g1+su*(a1+b1))          # subtract r_t(0)
if __name__=="__main__":
    NS=int(sys.argv[1]) if len(sys.argv)>1 else 20000; c1,c2=1.0,1.0
    phi=np.linspace(-np.pi,np.pi,1<<15,endpoint=False)
    print("c1=c2=1; prediction E V_t - n(c1-c2) -> 1/c1 - (2+2t)/c2, i.e. t=0: -1, t=0.5: -2, t=1: -3; E V_1 - E V_0 -> -2/c2 = -2")
    for n in [100,400,1600,6400,25600]:
        rng=np.random.default_rng(n); res={0.0:[],0.5:[],1.0:[]}; d=[]
        for _ in range(NS):
            G,A,B=rng.standard_normal((3,2,2))
            vs={t:V(t,n,c1,c2,G,A,B,phi)-n*(c1-c2) for t in res}
            for t in res: res[t].append(vs[t])
            d.append(vs[1.0]-vs[0.0])
        d=np.array(d)
        print("n=%6d: "%n+"  ".join("t=%.1f: %+.3f+-%.3f"%(t,np.mean(v),np.std(v)/np.sqrt(NS)) for t,v in res.items())
              +"   | E V1 - E V0 = %+.3f +- %.3f"%(d.mean(),d.std()/np.sqrt(NS)),flush=True)
