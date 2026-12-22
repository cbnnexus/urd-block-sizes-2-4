from itertools import combinations
from search import Search
from time import monotonic

class Join(Search):
    nodes=tries=partials=0

    def small_tile(self, a, b, mask):
        # For n <= 14 the small solver branches on unused layer
        # differences and simply keeps the last two cross differences.
        bits = [1 << i for i in self.H]
        rows = [[] for _ in range(2*self.r)]
        available = [i for i in self.H if bits[i] & mask]
        for ix, x in enumerate(a):
            for iy, y in enumerate(b, self.r):
                if x == y:
                    continue
                ab = (1 << ix) | (1 << iy)
                for t in available:
                    z = self.plus[t][y]
                    q = bits[z] | bits[self.sub[x][t]] | bits[self.sub[x][z]]
                    if q & mask != q:
                        continue
                    row = (q | bits[t], ab, ([0, x], [t, z]))
                    rows[ix].append(row)
                    rows[iy].append(row)
        start = self.nodes

        def rec(left, spots):
            self.nodes += 1
            if not spots:
                return [], [i for i in available if bits[i] & left]
            if self.nodes - start > 4000:
                return None
            best = 100000
            test = spots
            while test:
                p = test & -test
                test -= p
                choices = []
                for q, ab, bk in rows[p.bit_length()-1]:
                    if ab & spots == ab and q & left == q:
                        choices.append((q, ab, bk))
                        if len(choices) >= best:
                            break
                if not choices:
                    return None
                if len(choices) < best:
                    selected = choices
                    best = len(choices)
            for q, ab, bk in selected:
                ans = rec(left ^ q, spots ^ ab)
                if ans:
                    ans[0].append(bk)
                    return ans

        return rec(mask, (1 << (2*self.r))-1)


    def tile(self,a,b,mask):
        if self.n < 17:
            return self.small_tile(a,b,mask)
        # Each rectangle has four cross offsets t,t+y,t-x,t+y-x.
        # x,y are odd so the sum of the even offsets equals that of
        # the odd ones in the group. The two remaining offsets must
        # account for the entire discrepancy.
        available=[i for i in self.H if (mask>>i)&1]
        balance=0
        for i in available:
            balance=(self.sub if i%2 else self.plus)[i][balance]
        evencount=sum(i%2==0 for i in available)-2*self.r
        rows=[]
        incidence=[0]*(2*self.r+self.m+1)
        def insert(indices,value):
            flag=1<<len(rows)
            code=0
            for i in indices:
                incidence[i]|=flag
                code|=1<<i
            rows.append((indices,code,value))

        off=2*self.r
        for i,j in combinations(available,2):
            if (i%2)+(j%2)!=2-evencount:continue
            if self.plus[self.neg[i] if i%2 else i][self.neg[j] if j%2 else j]==balance:
                insert((off+i,off+j,off+self.m),(i,j))
        if not rows:return None
        for ix,x in enumerate(a):
            for iy,y in enumerate(b,self.r):
                if x==y:continue
                for t in available:
                    z=self.plus[t][y]
                    u=self.sub[x][t]
                    w=self.sub[x][z]
                    if (mask>>z)&(mask>>u)&(mask>>w)&1:
                        insert((ix,iy,off+t,off+z,off+u,off+w),([0,x],[t,z]))
        start=self.nodes
        def rec(cols,free):
            self.nodes+=1
            if not cols:return [],[]
            if self.nodes-start>15000:return None
            best=1000000
            check=cols
            while check:
                bit=check&-check
                check-=bit
                opts=incidence[bit.bit_length()-1]&free
                q=opts.bit_count()
                if q==0:return None
                if q<best:
                    selected=opts
                    best=q
                    if q==1:break
            while selected:
                bit=selected&-selected
                selected-=bit
                indices,code,value=rows[bit.bit_length()-1]
                remove=0
                for i in indices:remove|=incidence[i]
                ans=rec(cols^code,free&~remove)
                if ans:
                    if len(indices)==3:return ans[0],list(value)
                    ans[0].append(value)
                    return ans
        return rec((mask<<off)|((1<<off)-1)|(1<<(off+self.m)),(1<<len(rows))-1)

    def match(self,A,B):
        # Each group allows arbitrary global translation of the right half,
        # then independent kernel shifts for its individual pieces.
        a0,a1,a2,a3,a4,a5=A
        b0,b1,b2,b3,b4,b5=B
        bits=[1<<i for i in self.H]
        full=(1<<self.m)-1
        even=sum(bits[::2])
        # Only relative cross differences matter. Fix the big group at 0,
        # choose alignment of the small one, and try all short blocks.
        targets=[]
        def pieces(aa,bb,ker,shift):
            base=len(targets)
            for x in aa:
                choices=[]
                for i,y in enumerate(bb):
                    for u in ker:
                        add=self.plus[self.plus[u][shift]]
                        z=[add[j] for j in y]
                        q=0
                        for f in x:
                            for g in z:
                                q|=bits[self.sub[f][g]]
                        if q.bit_count()==len(x)*len(z):
                            choices.append((q,1<<(base+i),(x,z)))
                self.rng.shuffle(choices)
                targets.append(choices)
        pieces(a3,b3,self.ker,0)
        pieces(a1,b2,self.ker,0)
        pieces(a2,b1,self.ker,0)
        if not all(targets):return
        big=len(targets)
        small=[]
        for i in range(6):
            pieces(a4,b4,self.ker6,self.lifts[i][0])
            small.append(targets[big:])
            del targets[big:]
        self.rng.shuffle(small)
        short=[(bits[i]|bits[self.plus[self.inv][i]],i) for i in self.H if i<self.plus[self.inv][i]]
        self.rng.shuffle(short)
        start=self.tries
        first=self.partials
        def rec(rows,mask,used,blocks,second):
            self.tries+=1
            if self.tries%2048==0:self.timecheck()
            if self.tries-start>10000 or self.partials-first>45:return
            if not rows:
                if not second:
                    for rr in small:
                        ans=rec(rr,mask,0,blocks,True)
                        if ans:return ans
                    return
                for q,d in short:
                    if q&mask!=q:continue
                    left=mask^q
                    if not 2*self.r<=(left&even).bit_count()<=2*self.r+2:continue
                    self.partials+=1
                    ans=self.tile(a5,b5,left)
                    if ans:
                        rect,leave=ans
                        return blocks,rect,leave,d
                return
            best=10**6
            for i,row in enumerate(rows):
                c=[]
                for q,p,bk in row:
                    if not used&p and mask&q==q:
                        c.append((q,p,bk))
                        if len(c)>=best:break
                if not c:return
                if len(c)<best:
                    best=len(c)
                    choice=c
                    index=i
            rest=rows[:index]+rows[index+1:]
            for q,p,bk in choice:
                ans=rec(rest,mask^q,used|p,blocks+[bk],second)
                if ans:return ans
        result=rec(targets,full,0,[],False)
        if result:
            blocks,rect,leave,d=result
            pure=[(x,[]) for x in a0]+[([] ,y) for y in b0]
            def enc(x,y):
                return [2*i for i in x]+[2*i+1 for i in y]
            groups=[[self.L,[enc(*z) for z in pure+blocks[:big]]],[6,[enc(*z) for z in blocks[big:]]]]
            groups.extend([2,[enc(*z)]] for z in rect)
            return dict(groups=groups,matchings=leave,short=enc([0,self.inv],[d,self.plus[d][self.inv]]))

    def solve(self):
        while True:
            out=self.match(self.half(),self.half())
            if out:return out


if __name__ == "__main__":
    from verify import certificate, read
    expected = read("starters.json")
    for n in (9, 10, 11, 13, 14, 17):
        start = monotonic()
        j = Join(n, 0, 20)
        recipe = j.solve()
        certificate(12*n, recipe)
        same = recipe == expected[str(12*n)]
        print(12*n, round(monotonic()-start, 4), "seconds,", j.nodes,
              "nodes, identical starter" if same else "nodes, alternative starter")
