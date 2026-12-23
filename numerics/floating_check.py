# Numerical consistency check for Corollary 4.7(a) (C13); not part of the proof.
# Exact enumeration, iid 3-point mean-one returns, random weights with head sums H_mu <= H_nu, equal totals:
# floating call (S_N - lam A)^+ and put (lam A - S_N)^+ on mu must not exceed those on nu.
import itertools, random
import numpy as np
random.seed(1); np.random.seed(1)
def price(mu, lam, ups, probs, s0=1.0, kind='call'):
    N=len(mu)-1; tot=0.0
    for path in itertools.product(range(len(ups)), repeat=N):
        p=1.0; S=[s0]
        for j in path: p*=probs[j]; S.append(S[-1]*ups[j])
        A=sum(m*s for m,s in zip(mu,S))
        tot+=p*(max(S[-1]-lam*A,0) if kind=='call' else max(lam*A-S[-1],0))
    return tot
fails=0; trials=0
for t in range(400):
    N=random.choice([2,3,4,5])
    # random 3-point return law with mean 1
    r=np.sort(np.random.uniform(0.3,2.0,3)); w=np.random.dirichlet([1,1,1])
    # adjust to mean 1 by rescaling returns
    r=r/(w@r)
    mu=np.random.dirichlet(np.ones(N+1)); nu=np.random.dirichlet(np.ones(N+1))
    Hm=np.cumsum(mu); Hn=np.cumsum(nu)
    if not np.all(Hm<=Hn+1e-12): mu,nu=nu,mu; Hm,Hn=Hn,Hm
    if not np.all(Hm<=Hn+1e-12): continue
    trials+=1
    for lam in [0.5,1.0,1.5]:
        for kind in ['call','put']:
            a=price(mu,lam,r,w,kind=kind); b=price(nu,lam,r,w,kind=kind)
            if a>b+1e-10: fails+=1; print('FAIL',N,kind,lam,a,b)
print('trials',trials,'fails',fails)
