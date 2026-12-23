# Consistency check for Theorem 3.5 (C12); not part of any proof. Synthetic random trees only.
# Run: python3 numerics/hr_check.py  (fixed seed). Part (2) chooses h, K, u, q as in the proof.
# Check C12: (1) hr-ordered weights => no violation in random general martingale trees;
# (2) explicit necessity tree gives violation whenever ratio condition fails.
import numpy as np
rng=np.random.default_rng(7)
def tree(N,branch):
    paths=[(1.0,[0.0])]
    for t in range(N):
        new=[]
        for pr,pa in paths:
            d=rng.normal(size=branch)*rng.choice([0.1,1,5]); w=rng.random(branch)+1e-3; p=w/w.sum(); d-= (p*d).sum()
            for j in range(branch): new.append((pr*p[j],pa+[pa[-1]+d[j]]))
        paths=new
    pr=np.array([q for q,_ in paths]); P=np.array([pa for _,pa in paths]); return pr,P
def maxviol(pr,P,mu,nu):
    a=P@mu; b=P@nu; Ks=np.concatenate([a,b])
    return max((pr*np.maximum(a-K,0)).sum()-(pr*np.maximum(b-K,0)).sum() for K in Ks)
def tails(w): return np.cumsum(w[::-1])[::-1]
def hr_ok(mu,nu):
    Tm,Tn=tails(mu),tails(nu)
    if abs(Tm[0]-Tn[0])>1e-12: return False
    N=len(mu)-1
    return all(Tn[k]*Tm[l]<=Tn[l]*Tm[k]+1e-12 for k in range(0,N+1) for l in range(k+1,N+1))
# (1) sufficiency
worst=0; cnt=0
for trial in range(3000):
    N=int(rng.integers(2,5)); mu=rng.random(N+1)*(rng.random(N+1)<0.8)
    if mu.sum()==0: continue
    mu/=mu.sum()
    # build nu hr-greater: T_nu(k)=r_k T_mu(k) with r nondecreasing, r_0=1, then fix to valid tails
    Tm=tails(mu); r=np.concatenate([[1],np.cumsum(rng.random(N)*rng.choice([0,1],N))+1])
    Tn=np.minimum(r*Tm,1.0); Tn[0]=1.0
    Tn=np.minimum.accumulate(Tn)  # tails nonincreasing
    nu=Tn-np.concatenate([Tn[1:],[0]])
    if (nu< -1e-12).any() or not hr_ok(mu,nu): continue
    pr,P=tree(N,int(rng.integers(2,4)))
    worst=max(worst,maxviol(pr,P,mu,nu)); cnt+=1
print('sufficiency: tested',cnt,'max violation',worst)
# (2) necessity construction
bad=0; tested=0
for trial in range(3000):
    N=int(rng.integers(2,6)); mu=rng.random(N+1); nu=rng.random(N+1); nu*=mu.sum()/nu.sum()
    Tm,Tn=tails(mu),tails(nu)
    pairs=[(k,l) for k in range(1,N+1) for l in range(k+1,N+1) if Tn[k]*Tm[l]>Tn[l]*Tm[k]+1e-9]
    if not pairs: continue
    k,l=pairs[0]; a,a2,b,b2=Tm[k],Tm[l],Tn[k],Tn[l]
    # h, K, u, q exactly as in the proof of Theorem 3.5 (necessity, case k>=1)
    if b2==0: h=2*a/a2+1; K=0.5*(a2*h-a)
    else:
        if a2>b2: h=max(b/b2,(a-b)/(a2-b2))+1
        elif a2==b2: h=b/b2+1
        else: h=0.5*(b/b2+(b-a)/(b2-a2))
        K=b2*h-b
    u=min(1.0,K/b) if b>0 else 1.0; q=u/(1+u)  # u=q/(1-q), b*u<=K
    # paths: X=u (1-q): Y=0 ; X=-1 (q): Y=+-h
    S=[]; prs=[]
    for X,pX,Ys in [(u,1-q,[0.0]),(-1.0,q,[h,-h])]:
        for Y in Ys:
            path=np.zeros(N+1); path[k:]+=X; path[l:]+=Y
            S.append(path); prs.append(pX/len(Ys))
    v=maxviol(np.array(prs),np.array(S),mu,nu); tested+=1
    if v<=1e-12: bad+=1
print('necessity: tested',tested,'constructions without violation',bad)
