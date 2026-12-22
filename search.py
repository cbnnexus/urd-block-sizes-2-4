"""Construct the two layers separately, then join them. Python 3.10+."""
from random import Random
from itertools import combinations
from time import monotonic

class Search:
    def __init__(self,n,seed=0,seconds=30):
        self.n=n
        self.until=monotonic()+seconds
        self.rng=Random(seed)
        m=self.m=6*n
        self.H=list(range(m))
        self.plus=[[((x+y)%18+18*((x//18+y//18)%3) if n==9 else (x+y)%m)
                    for y in self.H] for x in self.H]
        self.neg=[row.index(0) for row in self.plus]
        self.sub=[self.plus[i] for i in self.neg] # sub[x][y] = y-x
        self.inv=next(i for i in self.H if i and i==self.neg[i])
        self.du=[min(i,self.neg[i]) for i in self.H]
        self.D=sorted(set(self.du)-{0,self.inv})
        self.diff=[[self.du[y] for y in row] for row in self.sub]
        self.t=n//4
        self.k=n-4*self.t
        self.b=n-2*self.t-2*self.k
        self.r=n-4
        self.small=[i%6 if n!=9 else (i%2+2*(i//18)) for i in self.H]
        self.L=2*n
        self.big=[i%self.L for i in self.H]
        self.ker=[i for i in self.H if not self.big[i]]
        self.ker6=[i for i in self.H if not self.small[i]]
        self.special=next(i for i in self.D if not self.big[i])
        self.lifts=[[i for i in self.H if self.small[i]==j] for j in range(6)]
        self.iter=0

    def timecheck(self):
        if monotonic()>self.until:
            raise TimeoutError

    def half(self):
        rng=self.rng
        while True:
            self.timecheck()
            self.iter+=1
            # Three two-point pieces projecting bijectively together onto the small quotient.
            small=[(0,self.special)]
            taken={0,self.small[self.special]}
            rem=[i for i in range(6) if i not in taken]
            rng.shuffle(rem)
            small.extend((rng.choice(self.lifts[x]),rng.choice(self.lifts[y])) for x,y in (rem[:2],rem[2:]))
            filled={self.diff[x][y] for x,y in small}
            if len(filled)<3 or self.inv in filled: continue
            free=set(self.D)-filled
            pure=[]
            triples=[]
            unused=set(range(self.L))
            for size in [4]*self.t+[3]*self.k:
                # Aim for an attainable even/odd split, retaining r odd differences.
                evens=sum(d%2==0 for d in free)
                high=evens-self.b-6*(self.t-len(pure)-(size==4))-3*(self.k-len(triples)-(size==3))
                low=evens-2*(self.t-len(pure)-(size==4))-(self.k-len(triples)-(size==3))
                # Avoid many unplaced even differences at the end.
                goal=max(high, min(low, round((evens-0.6*self.b)*size*(size-1)/2 /
                    (6*(self.t-len(pure))+3*(self.k-len(triples))))))
                choices=(2,3,6) if size==4 else (1,3)
                weights=[i for i in choices if high<=i<=low]
                if not weights: break
                wanted=rng.choices(weights,[1/(1+abs(goal-i))**2 for i in weights])[0]
                odds=[x for x in unused if x%2]
                evs=list(unused-set(odds))
                first={6:0,3:1,2:2}[wanted] if size==4 else int(wanted==1)
                count=first if rng.randrange(2) else size-first
                if count>len(odds) or size-count>len(evs): break
                for _ in range(120):
                    block=[x+rng.choice(self.ker) for x in rng.sample(odds,count)+rng.sample(evs,size-count)]
                    ds={self.diff[x][y] for x,y in combinations(block,2)}
                    if len(ds)!=size*(size-1)//2 or not ds<=free: continue
                    free-=ds
                    unused.difference_update(self.big[x] for x in block)
                    (pure if size==4 else triples).append(block)
                    break
                else: break
            else:
                # Match leftover residues into edges, with k isolated points.
                even=[i for i in free if i%2==0]
                odd=[i for i in free if i%2]
                if not len(even)<=self.b:continue
                pool={d:[(x,self.plus[x][d]) for x in unused if self.big[self.plus[x][d]] in unused] for d in free}
                if any(not pool[d] for d in even):continue
                for l in pool.values():rng.shuffle(l)
                even.sort(key=lambda d:len(pool[d]))
                rng.shuffle(odd)
                def pair(rest,i,j,out):
                    if len(out)==self.b:
                        if i==len(even):
                            return (pure,triples,[(x,) for x in sorted(rest)],out,small,
                                    sorted(free-{self.diff[x][y] for x,y in out}))
                        return None
                    for a in ([i] if i<len(even) else range(j,len(odd))):
                        d=even[a] if i<len(even) else odd[a]
                        for x,y in pool[d]:
                            u=self.big[y]
                            if x in rest and u in rest:
                                ans=pair(rest-{x,u},i+(i<len(even)),j if i<len(even) else a+1,out+[(x,y)])
                                if ans:return ans
                    return None
                ans=pair(unused,0,0,[])
                if ans:return ans

