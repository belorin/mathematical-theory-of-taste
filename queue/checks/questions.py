# 한 사람 = (기계, 지금 상태). 작품 k개, 반응 2가지, 상태 n개 이하. 반응으로 구별되지 않는 상태는 하나로 합친다.
import sys, itertools, time
from functools import lru_cache
sys.setrecursionlimit(10**6)
def canon(d,o,s,n,k):
    c=[o[i] for i in range(n)]; 
    while True:
        sig=[(c[i],tuple(c[d[i][a]] for a in range(k))) for i in range(n)]
        ids={}; c2=[ids.setdefault(x,len(ids)) for x in sig]
        if len(set(c2))==len(set(c)): break
        c=c2
    rep={}
    for i in range(n): rep.setdefault(c2[i],i)
    order={c2[s]:0}; q=[c2[s]]; rows=[]
    for x in q:
        r=[]
        for a in range(k):
            y=c2[d[rep[x]][a]]
            if y not in order: order[y]=len(order); q.append(y)
            r.append((o[rep[x]][a],order[y]))
        rows.append(tuple(r))
    return tuple(rows)
def rooted(m,s,k):
    return canon([[m[i][a][1] for a in range(k)] for i in range(len(m))],[tuple(m[i][a][0] for a in range(k)) for i in range(len(m))],s,len(m),k)
def reach(m):
    n=len(m); R=[[i==j or any(e[1]==j for e in m[i]) for j in range(n)] for i in range(n)]
    for x in range(n):
        for i in range(n):
            for j in range(n): R[i][j]=R[i][j] or (R[i][x] and R[x][j])
    return R
def shape(m):
    R=reach(m); n=len(m)
    return min(tuple(tuple(R[p[i]][p[j]] for j in range(n)) for i in range(n)) for p in itertools.permutations(range(n)))
def door(m): return not all(all(r) for r in reach(m))
def types(n,k):
    T=set(); cell=list(itertools.product((0,1),range(n)))
    for m in itertools.product(itertools.product(cell,repeat=k),repeat=n):
        T.add(canon([[e[1] for e in r] for r in m],[tuple(e[0] for e in r) for r in m],0,n,k))
    return sorted(T,key=lambda m:(len(m),m))
def run(n,k,H,resetH):
    t0=time.time(); T=types(n,k); idx={m:i for i,m in enumerate(T)}
    step=[[(m[0][a][0],idx[rooted(m,m[0][a][1],k)]) for a in range(k)] for m in T]
    print(f"\n== 상태<={n} 작품 {k}: 가릴 수 있는 취향체 {len(T)}종, 모양 {len(set(map(shape,T)))}가지, 문 있음 {sum(map(door,T))}",flush=True)
    for name,f in (("전체",lambda m:m),("모양",shape),("문",door)):
        L=[f(m) for m in T]; ids={}; L=[ids.setdefault(x,len(ids)) for x in L]
        memo={}
        def best(S,h):   # S: (지금,처음 이름표)->수. h번 더 물어 이름표를 확실히 안 취향체의 최대 수
            tot=sum(c for _,c in S)
            if len({l for (_,l),_ in S})==1: return tot
            by={}
            for (q,l),c in S: by.setdefault(q,set()).add(l)
            S=tuple(x for x in S)
            if h==0: return 0
            if all(len(v)>1 for v in by.values()): return 0
            key=(S,h)
            if key in memo: return memo[key]
            b=0
            for a in range(k):
                N=({},{})
                for (q,l),c in S:
                    r,t=step[q][a]; N[r][(t,l)]=N[r].get((t,l),0)+c
                b=max(b,sum(best(tuple(sorted(x.items())),h-1) for x in N if x))
            memo[key]=b; return b
        S0=tuple(sorted(((i,L[i]),1) for i in range(len(T))))
        # 첫 질문이 이미 가려 버리는 짝
        lost=[]
        for a in range(k):
            seen={}; w=None
            for i in range(len(T)):
                e=step[i][a]
                if e in seen and L[seen[e]]!=L[i]: w=(T[seen[e]],T[i]); break
                seen.setdefault(e,i)
            lost.append(w)
        print(name,"한 생애, 질문 h번에 확실히 아는 수:",end=" ")
        for h in range(H+1):
            memo.clear(); print(best(S0,h),end=" ",flush=True)
            if time.time()-t0>500: break
        print("\n   첫 질문마다 영영 잃는 짝:",lost)
    # 복제본(처음으로 되돌리기)이 있을 때 어느 둘을 가르는 데 필요한 최대 길이
    cl=[0]*len(T); d=0
    while len(set(cl))<len(T):
        ids={}; cl=[ids.setdefault(tuple((step[i][a][0],cl[step[i][a][1]]) for a in range(k)),len(ids)) for i in range(len(T))]; d+=1
    print("복제본이 있으면: 길이",d,"의 모든 작품열로 전부 구별",f"[{time.time()-t0:.0f}s]",flush=True)
run(2,1,6,0); run(3,1,9,0); run(2,2,14,0)
