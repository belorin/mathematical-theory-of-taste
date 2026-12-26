"""두 사람의 만남 (상태 2 이하, 작품 2, 반응 2의 148종, 지도는 서로 달라도 된다).
따로: 각자 다른 작품을 겪어도 된다. 함께: 같은 작품을 같은 순서로 겪는다.
만남 '취향' = 지금의 반응이 모두 같다. 만남 '사람' = 앞으로도 모든 반응이 같다."""
from pathlib import Path
from collections import Counter
src=Path(__file__).with_name('questions.py').read_text(encoding='utf-8')
exec(src[:src.index('run(2,1')])
k=2; T=types(2,k); idx={m:i for i,m in enumerate(T)}
nxt=[[idx[rooted(m,m[0][a][1],k)] for a in range(k)] for m in T]
row=[tuple(e[0] for e in m[0]) for m in T]
def bfs(starts,step,goal):
    seen=set(starts); cur=list(starts); d=0
    while cur:
        if any(goal(x) for x in cur): return d
        cur=[y for x in cur for y in step(x)]; cur=[y for y in dict.fromkeys(cur) if y not in seen]; seen|=set(cur); d+=1
goals={"취향":lambda x:row[x[0]]==row[x[1]],"사람":lambda x:x[0]==x[1]}
both=lambda x:[(nxt[x[0]][a],nxt[x[1]][a]) for a in range(k)]
apart=lambda x:[(nxt[x[0]][a],x[1]) for a in range(k)]+[(x[0],nxt[x[1]][a]) for a in range(k)]
n=len(T); print("서로 다른 짝",n*(n-1)//2)
for g,f in goals.items():
    C=Counter()
    for i in range(n):
        for j in range(i):
            C[bfs([(i,j)],apart,f),bfs([(i,j)],both,f)]+=1
    tot=lambda q:sum(c for key,c in C.items() if q(*key))
    print(g,"이미",tot(lambda a,b:a==0),"| 따로 가능",tot(lambda a,b:a is not None),"| 함께 가능",tot(lambda a,b:b is not None),"| 따로만",tot(lambda a,b:a is not None and b is None),"| 걸음(따로,함께)",sorted(C.items(),key=str))
    ex=next(((T[i],T[j]) for i in range(n) for j in range(i) if len(T[i])==len(T[j])==2 and row[i]!=row[j] and bfs([(i,j)],apart,f)==1 and bfs([(i,j)],both,f) is None),None)
    print("  따로만 되는 예",ex)
