"""개인 상수: 상수를 알면 질문이 얼마나 줄고, 상수 자체는 질문으로 알 수 있는가 (상태 2 이하, 작품 2, 반응 2)."""
from pathlib import Path
import itertools
src=Path(__file__).with_name('questions.py').read_text(encoding='utf-8')
exec(src[:src.index('run(2,1')])
k=2; T=types(2,k); idx={m:i for i,m in enumerate(T)}
nxt=[[idx[rooted(m,m[0][a][1],k)] for a in range(k)] for m in T]
row=[tuple(e[0] for e in m[0]) for m in T]
def movers(m): return tuple(any(m[s][a][1]!=s for s in range(len(m))) for a in range(k))
def small(m): return all(sum(x!=y for x,y in zip([e[0] for e in m[s]],[e[0] for e in m[m[s][a][1]]]))<=1 for s in range(len(m)) for a in range(k))
def cover(M,f,H=8):
    """겪게 하는 횟수 h마다, 지금의 반응은 마음껏 물을 때 f를 확실히 아는 최대 수."""
    memo={}; L={i:f(T[i]) for i in M}
    def best(S,h):
        if len({L[i] for _,i in S})==1: return len(S)
        if h==0: return 0
        if (S,h) in memo: return memo[S,h]
        b=0
        for a in range(k):
            N={}
            for q,i in S: N.setdefault(row[nxt[q][a]],[]).append((nxt[q][a],i))
            b=max(b,sum(best(tuple(x),h-1) for x in N.values()))
        memo[S,h]=b; return b
    G={}
    for i in M: G.setdefault(row[i],[]).append((i,i))
    return [sum(best(tuple(g),h) for g in G.values()) for h in range(H+1)]
A=range(len(T))
F={"울타리 없음":lambda m:True,"변하지 않는다":lambda m:len(m)==1,"문이 없다":lambda m:not door(m),
   "움직이는 작품은 하나 이하":lambda m:sum(movers(m))<=1,"한 번에 한 작품의 반응만 변한다":small}
print("상수를 미리 알 때, 어떤 취향체인지 확실히 아는 수")
for n,f in F.items():
    M=[i for i in A if f(T[i])]; print(" ",n,len(M),cover(M,lambda m:m))
print("상수 자체를 확실히 아는 수 (148종 전체에서)")
for n,f in list(F.items())[1:]: print(" ",n,cover(A,f))
print("  움직이는 작품의 수",cover(A,lambda m:sum(movers(m))))
print("기억하는 과거 m번(순서와 그때의 반응까지). 새로 겪게 하지 않고 처음의 문을 아는 수: 작품열마다 최소, 최대")
for m in range(6):
    r=[]
    for w in itertools.product(range(k),repeat=m):
        G={}
        for i in A:
            q=i; h=[row[q]]
            for a in w: q=nxt[q][a]; h.append(row[q])
            G.setdefault(tuple(h),[]).append(door(T[i]))
        r.append(sum(len(g) for g in G.values() if len(set(g))==1))
    print("  ",m,min(r),max(r))
