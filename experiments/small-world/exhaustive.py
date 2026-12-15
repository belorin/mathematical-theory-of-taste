#!/usr/bin/env python3
"""Enumerate labelled partial deterministic Mealy machines, kernel-closure model.
-1 means unavailable; 0..n*y-1 encodes next_state*y + output.
All state/experience/response labels retained; no isomorphism quotient.
"""
from itertools import product, combinations
from collections import Counter
import json
from pathlib import Path

METRICS = ('gain','loss','gain_stable','gain_loss','loss_regain','noncommuting','irreversible_merge','state_nonmeeting','predictive_nonmeeting','hidden_state','predictive_meeting_lost_on_extension','state_meeting_lost_on_extension')

def analyze(cells,n,m,y):
    dest=tuple(-1 if x<0 else x//y for x in cells)
    obs=tuple(-1 if x<0 else x%y for x in cells)
    pairs=list(combinations(range(n),2))
    epairs=list(combinations(range(m),2))
    def reach(actions):
        r=[(1<<s) for s in range(n)]
        for s in range(n):
            for a in actions:
                t=dest[s*m+a]
                if t>=0:r[s]|=1<<t
        for k in range(n):
            for s in range(n):
                if r[s]>>k&1:r[s]|=r[k]
        return r
    def equiv(actions):
        # Partition refinement to equality of all finite response traces and domains.
        cls=[0]*n
        while True:
            sig=[tuple((obs[s*m+a],-1 if dest[s*m+a]<0 else cls[dest[s*m+a]]) for a in actions) for s in range(n)]
            lookup={}
            new=[lookup.setdefault(v,len(lookup)) for v in sig]
            if new==cls:return cls
            cls=new
    def pm(r,cls,s,t):
        return any(cls[i]==cls[j] for i in range(n) if r[s]>>i&1 for j in range(n) if r[t]>>j&1)
    full=tuple(range(m)); r=reach(full); cls=equiv(full)
    mask=[sum(1<<i for i,(a,b) in enumerate(epairs) if obs[s*m+a]!=obs[s*m+b]) for s in range(n)]
    flags=set()
    for s in range(n):
        for t in range(n):
            if not r[s]>>t&1:continue
            gain=mask[t]&~mask[s]; loss=mask[s]&~mask[t]
            if gain:flags.add('gain');flags.add('gain_loss' if loss else 'gain_stable')
            if loss:
                flags.add('loss')
                if any((mask[u]&loss) for u in range(n) if r[t]>>u&1):flags.add('loss_regain')
    for a,b in epairs:
        for s in range(n):
            sa=dest[s*m+a];sb=dest[s*m+b]
            ab=-1 if sa<0 else dest[sa*m+b];ba=-1 if sb<0 else dest[sb*m+a]
            if ab!=ba:flags.add('noncommuting')
    for s,t in pairs:
        if not r[s]&r[t]:flags.add('state_nonmeeting')
        if not pm(r,cls,s,t):flags.add('predictive_nonmeeting')
        if obs[s*m:(s+1)*m]==obs[t*m:(t+1)*m] and cls[s]!=cls[t]:flags.add('hidden_state')
        if any(dest[s*m+a]>=0 and dest[s*m+a]==dest[t*m+a] for a in full):flags.add('irreversible_merge')
    # All nonempty proper subsets of experiences; both worlds use identical old cells.
    for k in range(1,m):
        for actions in combinations(full,k):
            old=reach(actions);oc=equiv(actions)
            for s,t in pairs:
                if old[s]&old[t] and not r[s]&r[t]:flags.add('state_meeting_lost_on_extension')
                if pm(old,oc,s,t) and not pm(r,cls,s,t):flags.add('predictive_meeting_lost_on_extension')
    return flags

def main():
    result={}; examples={}
    for n,m,y in sorted([(n,m,y) for n in range(1,4) for m in range(1,3) for y in range(1,3)]+[(n,3,y) for n in range(1,3) for y in range(1,3)]):
        counts={k:Counter() for k in ('partial_allowed','total','total_both_outputs')}
        for cells in product(range(-1,n*y),repeat=n*m):
            f=analyze(cells,n,m,y)
            grades=['partial_allowed']
            if -1 not in cells:
                grades.append('total')
                if len({x%y for x in cells})==y:grades.append('total_both_outputs')
            for grade in grades:
                counts[grade]['worlds']+=1;counts[grade].update(f)
                for flag in f:
                    key=(grade,flag);rank=(n,m,y,sum(x>=0 for x in cells),cells)
                    if key not in examples or rank<examples[key]:examples[key]=rank
        assert counts['partial_allowed']['worlds']==(1+n*y)**(n*m)
        assert counts['total']['worlds']==(n*y)**(n*m)
        assert not counts['partial_allowed']['state_meeting_lost_on_extension']
        if m<=2:assert not counts['partial_allowed']['gain_loss']
        result[f'{n},{m},{y}']={g:{'worlds':c['worlds'],**{f:c[f] for f in METRICS}} for g,c in counts.items()}
    out={'counts':result,'minimal_examples':{f'{g}/{f}':{'n':v[0],'m':v[1],'y':v[2],'defined':v[3],'cells':v[4]} for (g,f),v in sorted(examples.items())}}
    path=Path(__file__).with_name('results.json');path.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:result[k] for k in ('3,2,2','2,3,2')},indent=2));print('Total enumerated:',sum(r['partial_allowed']['worlds'] for r in result.values()))
if __name__=='__main__':main()
