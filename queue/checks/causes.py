"""어긋난 답의 까닭: 곡 하나를 두고 변함, 잊음, 거짓을 가르는 가장 짧은 질문 묶음.

사람 = (처음의 호불호 x, 변함 c, 잊음 f, 거짓 l). 2*2*2*3 = 24종.
  c=1: 들을 때마다 호불호가 뒤집힌다.  f=1: 함께 들은 일을 물으면 없었다고 여긴다.
  l=0 정직, 1 취향만 거꾸로 말함, 2 무엇이든 거꾸로 말함.
관측: 말(지금 좋아하나) 들(들려주고 진짜 반응을 봄, 그 뒤 변함) 답(답을 아는 질문) 함(함께 들었지?)
"""
import itertools, math
from functools import lru_cache
P=list(itertools.product((0,1),(0,1),(0,1),(0,1,2)))
def see(p,n,a):           # n = 지금까지 들은 횟수
    x,c,f,l=p; now=x^(c&n&1)
    if a=='말': return now^(l>0)
    if a=='들': return now
    if a=='답': return 1^(l==2)
    if a=='함': return (int(n>0) & (1-f))^(l==2)
def worst(goal,acts,maxE):
    """어떤 답이 나와도 goal을 아는 데 필요한 최소 관측 수와 그 방법(첫 가지). 안 되면 None."""
    @lru_cache(None)
    def ok(S,n,h):
        if len({goal(p) for p in S})==1: return ()
        if h==0: return None
        for a in acts:
            if a=='들' and n>=maxE: continue
            by={}
            for p in S: by.setdefault(see(p,n,a),[]).append(p)
            subs=[ok(tuple(v),n+(a=='들'),h-1) for v in by.values()]
            if all(s is not None for s in subs): return (a,)+max(subs,key=len)
        return None
    for h in range(9):
        r=ok(tuple(P),0,h)
        if r is not None: return h,r
    return None
G={"전부":lambda p:p,"처음의 호불호":lambda p:p[0],"변함":lambda p:p[1],"잊음":lambda p:p[2],"거짓":lambda p:p[3]}
full='말들답함'
print("24종, 하한",math.ceil(math.log2(len(P))))
for g,f in G.items(): print(g,{E:worst(f,full,E) for E in (0,1,2)})
for drop in full: print("없이:",drop,worst(G["전부"],full.replace(drop,''),3))
def sig(p,plan):
    n=0;o=[]
    for a in plan: o.append(see(p,n,a)); n+=a=='들'
    return tuple(o)
plans=[q for q in itertools.product(full,repeat=5) if len({sig(p,q) for p in P})==len(P)]
print("순서를 미리 정한 다섯 관측으로 24종을 모두 가르는 묶음",len(plans),"한 번만 들려주는 것",[''.join(q) for q in plans if q.count('들')==1])
# 같은 질문의 답이 어긋남: 말, 들, 말
for plan in ('말들말','들들','말들'):
    print(plan,"의 처음과 끝이 어긋난 사람의 (변함,거짓):",sorted({(p[1],p[3]) for p in P if sig(p,plan)[0]!=sig(p,plan)[-1]}))
# 동전: 말과 들의 결과가 아무렇게나 나오는 사람(변함과 무관). 어떤 기록도 이 사람을 배제하지 못하는가
bad=0
for p in P:
    for h in range(1,8):
        for plan in itertools.product(full,repeat=h):
            n=0; same=False
            for l in (0,1,2):
                for f in (0,1):
                    m=0; good=True
                    for a,o in zip(plan,sig(p,plan)):
                        if a in '답함' and see((0,0,f,l),m,a)!=o: good=False;break
                        m+=a=='들'
                    same|=good
            bad+=not same
print("동전을 던지는 사람을 배제한 기록",bad)
