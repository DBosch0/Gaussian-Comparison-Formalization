import pickle, numpy as np, sys
out=sum([pickle.load(open("idc_%d.pkl"%i,"rb")) for i in range(4)],[])
def rep(name,lhs,terms,labels):
    lhs=np.array(lhs); T=np.array(terms); rhs=T.sum(1); dif=lhs-rhs; se=dif.std()/np.sqrt(len(dif))
    print("%s E[LHS]=%+.5f  E[RHS]=%+.5f  E[LHS-RHS]=%+.5f +- %.5f (%.1f sigma)"%(name,lhs.mean(),rhs.mean(),dif.mean(),se,abs(dif.mean())/se))
    print("     term means: "+"  ".join("%s=%+.5f"%(l,m) for l,m in zip(labels,T.mean(0))))
    print("     drop/flip each term -> |discrepancy| in sigma: "+"  ".join("%s %.1f/%.1f"%(l,abs((lhs-rhs+T[:,i]).mean())/((lhs-rhs+T[:,i]).std()/np.sqrt(len(lhs))),abs((lhs-rhs+2*T[:,i]).mean())/((lhs-rhs+2*T[:,i]).std()/np.sqrt(len(lhs)))) for i,l in enumerate(labels)))
print("N=%d samples, p=3 n=6 K=2 s=0.5, kappa=8, arbitrary frozen parameters"%len(out))
rep("(O1) Gram     ",[o[0] for o in out],[o[1] for o in out],["dS","d3f","d2Phi"])
rep("(O2) response ",[o[2] for o in out],[o[3] for o in out],["trNdS","vdSx","d3f","d4f","T33","-2C1"])
rep("(V)  value    ",[o[4] for o in out],[o[5] for o in out],["trHW","Onsag"])
