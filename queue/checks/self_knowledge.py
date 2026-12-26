"""어긋난 답의 까닭 2: causes.py에 '자기 취향을 잘못 앎'(m)과 '스스로 고르게 하기'(고)를 더한다.

사람 = (x, c, f, l, m), 2*2*2*3*3 = 72종. x, c, f, l은 causes.py와 같다.
  m=0 안다, 1 잘못 알지만 한 번 들으면 바로 안다, 2 들어도 계속 거꾸로 안다.
말은 자기 앎을 따르고 거짓이면 뒤집힌다. 고름은 거짓과 상관없이 자기 앎을 따르며, 고르기만 하고 듣지는 않는다.
"""
import itertools, math
from functools import lru_cache
P=list(itertools.product((0,1),(0,1),(0,1),(0,1,2),(0,1,2)))
def see(p,n,a):
    x,c,f,l,m=p; now=x^(c&n&1); bel=now^(m==2 or (m==1 and n==0))
    if a=='말': return bel^(l>0)
    if a=='고': return bel
    if a=='들': return now
    if a=='답': return 1^(l==2)
    if a=='함': return (int(n>0)&(1-f))^(l==2)
def worst(goal,acts,maxE,H=9):
    @lru_cache(None)
    def ok(S,n,h):
        if len({goal(p) for p in S})==1: return ()
        if h==0: return None
        for a in acts:
            if a=='들' and n>=maxE: continue
            by={}
            for p in S: by.setdefault(see(p,n,a),[]).append(p)
            if len(by)==1 and a!='들': continue
            subs=[ok(tuple(v),n+(a=='들'),h-1) for v in by.values()]
            if all(s is not None for s in subs): return (a,)+max(subs,key=len)
        return None
    for h in range(H+1):
        r=ok(tuple(P),0,h)
        if r is not None: return h,''.join(r)
if __name__=="__main__":
    full='말고들답함'
    G={"전부":lambda p:p,"처음의 호불호":lambda p:p[0],"변함":lambda p:p[1],"잊음":lambda p:p[2],"거짓":lambda p:p[3],"거짓인가":lambda p:p[3]>0,"자기 앎":lambda p:p[4],"처음에 자기를 아는가":lambda p:p[4]>0}
    print(len(P),"종, 하한",math.ceil(math.log2(len(P))))
    for g,f in G.items(): print(g,{E:worst(f,full,E) for E in (0,1,2,3)})
    print("고름이 없으면",{g:worst(f,'말들답함',3) for g,f in G.items()})
    print("말이 없으면",{g:worst(f,'고들답함',3) for g,f in G.items()})
    def sig(p,plan):
        n=0;o=[]
        for a in plan: o.append(see(p,n,a)); n+=a=='들'
        return tuple(o)
    for L in (7,8):
        q=[''.join(w) for w in itertools.product(full,repeat=L) if len({sig(p,w) for p in P})==len(P)]
        print("미리 정한 차례",L,len(q),q[:4],"들려주기 최소",min((w.count('들') for w in q),default=None))
        if q: break
    # 들려주기 한 번: 말고들말고답함 이 남기는 뭉치
    for plan in ('말고들고답함','고들말고답함들'):
        by={}
        for p in P: by.setdefault(sig(p,plan),[]).append(p)
        print(plan,"뭉치 크기",sorted(map(len,by.values())),"예",next((v for v in by.values() if len(v)>1),None))
