"""Small-chain spectral-return comparison with the derived free-pair law."""
import itertools
import numpy as np

g=np.pi+32
for v in (3,5,7):
    for parity in (0,1):
        basis=[b for b in range(1<<v) if b.bit_count()%2==parity]
        lookup={b:i for i,b in enumerate(basis)}
        H=np.zeros((len(basis),len(basis)))
        for k,b in enumerate(basis):
            H[k,k]=g*(v-2*b.bit_count())
            for i in range(v):
                j=(i+1)%v
                if ((b>>i)^(b>>j))&1:
                    H[lookup[b^(1<<i)^(1<<j)],k]+=1
        Es,vec=np.linalg.eigh(H)
        weights=np.abs(vec.T@np.ones(len(basis))/np.sqrt(len(basis)))**2
        ks=2*np.pi*(np.arange(v)+(0 if parity else .5))/v
        ks=ks[(ks>1e-14)&(ks<np.pi-1e-14)]
        assert len(ks)==(v-1)//2
        probs=np.cos(ks/2)**2
        deltas=-4*g+4*np.cos(ks)
        E0=g*v+parity*(-2*g+2)
        err=0.
        for t in (0.,.071,.35,1.2,4.73):
            observed=np.dot(weights,np.exp(1j*t*Es))
            predicted=np.exp(1j*t*E0)*np.prod(1-probs+probs*np.exp(1j*t*deltas))
            err=max(err,abs(observed-predicted))
        assert err<5e-12
        print(f'V={v}, parity={parity}: spectral-return agreement, error < 5e-12')
print('Both parity sectors agree at all 30 checks; averaged model only.')
