"""Independent small-range cross-check using explicit graph searches."""
from itertools import product, combinations
from exhaustive import analyze
from collections import deque

def check(c,n,m,y):
    def cell(s,a):
        x=c[s*m+a];return None if x<0 else divmod(x,y)
    def reach(s,E):
        seen={s};q=[s]
        while q:
            u=q.pop()
            for a in E:
                v=cell(u,a)
                if v is not None and v[0] not in seen:seen.add(v[0]);q.append(v[0])
        return seen
    def equal(s,t,E):
        seen={(s,t)};q=[(s,t)]
        while q:
            u,v=q.pop()
            for a in E:
                x,z=cell(u,a),cell(v,a)
                if (x is None)!=(z is None):return False
                if x is None:continue
                if x[1]!=z[1]:return False
                pair=(x[0],z[0])
                if pair not in seen:seen.add(pair);q.append(pair)
        return True
    def obs(s,a):
        v=cell(s,a);return None if v is None else v[1]
    def sep(s):return {(a,b) for a,b in combinations(range(m),2) if obs(s,a)!=obs(s,b)}
    def meet(s,t,E):return any(equal(u,v,E) for u in reach(s,E) for v in reach(t,E))
    E=tuple(range(m));f=set()
    for s in range(n):
        for t in reach(s,E):
            g,l=sep(t)-sep(s),sep(s)-sep(t)
            if g:f|={'gain','gain_loss' if l else 'gain_stable'}
            if l:
                f.add('loss')
                if any(l&sep(u) for u in reach(t,E)):f.add('loss_regain')
    for s,t in combinations(range(n),2):
        if not reach(s,E)&reach(t,E):f.add('state_nonmeeting')
        if not meet(s,t,E):f.add('predictive_nonmeeting')
        if all(obs(s,a)==obs(t,a) for a in E) and not equal(s,t,E):f.add('hidden_state')
        if any(cell(s,a) is not None and cell(t,a) is not None and cell(s,a)[0]==cell(t,a)[0] for a in E):f.add('irreversible_merge')
        for k in range(1,m):
            for old in combinations(E,k):
                if reach(s,old)&reach(t,old) and not reach(s,E)&reach(t,E):f.add('state_meeting_lost_on_extension')
                if meet(s,t,old) and not meet(s,t,E):f.add('predictive_meeting_lost_on_extension')
    def step(s,a,b):
        x=cell(s,a)
        if x is None:return None
        z=cell(x[0],b);return None if z is None else z[0]
    if any(step(s,a,b)!=step(s,b,a) for s in range(n) for a,b in combinations(E,2)):f.add('noncommuting')
    return f
if __name__=='__main__':
    total=0
    for n,m,y in [(2,2,2),(2,3,2),(3,1,2)]:
        for c in product(range(-1,n*y),repeat=n*m):
            assert check(c,n,m,y)==analyze(c,n,m,y),(n,m,y,c)
            total+=1
    print('Independent cross-check passed:',total,'worlds')
