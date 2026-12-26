"""안건의 순서와 평균의 착시 (상태 2 이하, 작품 2, 반응 2의 148종).
서로 다른 짝에게 a, b를 두 순서로 겪게 한 뒤 지금의 반응이 같은지 본다."""
from pathlib import Path
from collections import Counter
src=Path(__file__).with_name('questions.py').read_text(encoding='utf-8')
exec(src[:src.index('run(2,1')])
k=2; T=types(2,k); idx={m:i for i,m in enumerate(T)}
nxt=[[idx[rooted(m,m[0][a][1],k)] for a in range(k)] for m in T]
row=[tuple(e[0] for e in m[0]) for m in T]
n=len(T); C=Counter()
end=lambda i,w: end(nxt[i][w[0]],w[1:]) if w else i
for i in range(n):
    for j in range(i):
        C[(row[i]==row[j],)+tuple(row[end(i,w)]==row[end(j,w)] for w in ((0,1),(1,0)))]+=1
print("서로 다른 짝",sum(C.values()),"순서가 가른 짝",sum(c for (s,x,y),c in C.items() if x!=y))
for s in (True,False):
    print("처음 반응이",'같은' if s else '다른',"짝",sum(c for q,c in C.items() if q[0]==s),
      "| 어느 순서로든 갈림",C[s,False,False],"| 순서에 달림",C[s,True,False]+C[s,False,True],"| 어느 순서로든 함께",C[s,True,True])
d=Counter(row[nxt[i][0]][1]-row[i][1] for i in range(n))
print("a를 겪은 뒤 b에 대한 반응: 싫다→좋다",d[1],"좋다→싫다",d[-1],"그대로",d[0])
