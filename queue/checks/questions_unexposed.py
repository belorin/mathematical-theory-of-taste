import sys; src=open(__import__('pathlib').Path(__file__).with_name('questions.py'), encoding='utf-8').read()
exec(src[:src.index('run(2,1')])
k=2; T=types(2,k); idx={m:i for i,m in enumerate(T)}
nxt=[[idx[rooted(m,m[0][a][1],k)] for a in range(k)] for m in T]
row=[tuple(e[0] for e in m[0]) for m in T]   # 겪게 하지 않고 물어 얻는 지금의 반응 전부
for name,f in (("전체",lambda m:m),("문",door)):
    L=[f(m) for m in T]; memo={}
    def best(S,h):
        if len({l for _,l,_ in S})==1: return len(S)
        if h==0: return 0
        if (S,h) in memo: return memo[S,h]
        b=0
        for a in range(k):
            N={}
            for q,l,i in S: N.setdefault(row[nxt[q][a]],[]).append((nxt[q][a],l,i))
            b=max(b,sum(best(tuple(x),h-1) for x in N.values()))
        memo[S,h]=b; return b
    G={}
    for i in range(len(T)): G.setdefault(row[i],[]).append((i,L[i],i))
    print(name,len(T),[sum(best(tuple(g),h) for g in G.values()) for h in range(13)])
    for r,g in G.items():
        for a in range(k):
            s={}
            for q,l,i in g:
                t=nxt[q][a]
                if t in s and s[t][0]!=l: print("  지금 반응",r,"에서",'ab'[a],"가 합치는 짝",T[s[t][1]],T[i]); break
                s.setdefault(t,(l,i))
