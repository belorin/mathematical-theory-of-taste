#!/usr/bin/env python3
"""바탕 글 「수리취향학 0.1」의 계산과 세계 (queue/claude-barriers.md 1절의 네 세계, 8절).

(1) 글에 적힌 수를 다시 계산하고, 글에 그 수가 그대로 적혀 있는지 본다.
(2) §4의 A·B 세계: 어디에 이를 수 있고, 함께 겪으면 어떻게 되는가.
(3) §9의 C: 언제 길을 열고, 새 구별은 언제 생기는가.
(4) §20.1의 네 세계: 완전 도달을 막는 것은 분리와 비가역 둘뿐인가.
"""
from collections import deque
from fractions import Fraction
from itertools import product
from pathlib import Path
from common import emit, need

TEXT = (Path(__file__).resolve().parents[2] / "archive/wiki/mathematical-theory-of-taste.md"
        ).read_text(encoding="utf-8")


def says(*parts):
    """바탕 글에 이 표현들이 그대로 있는가."""
    return all(p in TEXT for p in parts)


# 상태는 (q, m). 선호 q는 1/d을 한 칸으로 잰다.
def step(d, s, e):
    q, m = s
    return {"A": (q + d * m, m + 1), "B": (q, m - 1), "C": (q + 1, m)}[e]


def run(d, s, w):
    for e in w:
        s = step(d, s, e)
    return s


def numbers():
    """글에 적힌 수."""
    # §3: 계량만으로(브리오스키 공식) 곡률을 다시 구한다. E=1+v², F=uv, G=1+u².
    def det3(a):
        return (a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1])
                - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
                + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]))
    half = Fraction(1, 2)
    for u, v in product(range(-4, 5), repeat=2):
        E, F, G = 1 + v * v, u * v, 1 + u * u
        Eu, Ev, Gu, Gv, Fu, Fv = 0, 2 * v, 2 * u, 0, v, u
        a = [[-half * 2 + 1 - half * 2, half * Eu, Fu - half * Ev],
             [Fv - half * Gu, E, F], [half * Gv, F, G]]
        b = [[0, half * Ev, half * Gu], [half * Ev, E, F], [half * Gu, F, G]]
        K = Fraction(det3(a) - det3(b)) / (E * G - F * F) ** 2
        need(K == Fraction(-1, (1 + u * u + v * v) ** 2), "§3 곡률 = -1/(1+u²+v²)²")
    length = lambda x, y: 2 * x * x + 2 * x * y + 2 * y * y  # (1,1)에서의 계량 [[2,1],[1,2]]
    need((length(1, 1), length(1, -1)) == (6, 2) and says("`[[2,1],[1,2]]`", "`6ε²`, `2ε²`"),
         "§3 같은 크기의 두 변화의 길이 6과 2")
    # §4
    need((step(1, (0, 1), "A"), step(1, (0, -1), "A")) == ((1, 2), (-1, 0))
         and says("`T_A(s₁)=(1,2)`", "`T_A(s₂)=(−1,0)`"), "§4 같은 A, 다른 도착")
    need((run(1, (0, 0), "AB"), run(1, (0, 0), "BA")) == ((0, 0), (-1, 0))
         and says("`(0,0) → (0,1) → (0,0)`", "`(0,0) → (0,−1) → (−1,0)`"), "§4 순서에 따른 도착")
    # §5: R₁(q,m) = (q, q+m)의 계량
    J = [[1, 0], [1, 1]]
    g = [[sum(J[k][i] * J[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    need(g == [[2, 1], [1, 1]] and g[0][0] * g[1][1] - g[0][1] * g[1][0] == 1
         and says("`g₁=[[2,1],[1,1]]`", "행렬식은 1"), "§5 계량과 행렬식")
    # §9: 깊이 6 이내의 도달 상태
    def within(works, depth):
        seen = layer = {(0, 0)}
        for _ in range(depth):
            layer = {step(2, s, e) for s in layer for e in works} - seen
            seen = seen | layer
        return seen
    old, new = within("AB", 6), within("ABC", 6)
    need((len(old), len(new)) == (68, 117) and old <= new and says("68개에서 117개로"),
         "§9 깊이 6 이내의 도달 상태 68개와 117개")
    return dict(reach_depth_6=[len(old), len(new)])


def shortest(d, s, t, works="AB", limit=12):
    """s에서 t까지 가장 짧은 경험열의 길이(상자 없이 한 겹씩)."""
    seen, layer = {s}, {s}
    for k in range(limit + 1):
        if t in layer:
            return k
        layer = {step(d, x, e) for x in layer for e in works} - seen
        seen |= layer
    return None


def ab_world():
    """§4의 세계를 넓은 상자 안에서 직접 훑는다."""
    def reach(d, s, works, box):
        seen, queue = {s}, deque([s])
        while queue:
            x = queue.popleft()
            for e in works:
                t = step(d, x, e)
                if abs(t[0]) <= box * d and abs(t[1]) <= box and t not in seen:
                    seen.add(t)
                    queue.append(t)
        return seen
    for d in (1, 2, 3):
        for q0, m0 in product(range(d), range(-3, 4)):
            R = reach(d, (q0, m0), "AB", 12)
            for t in product(range(-4 * d, 4 * d + 1), range(-4, 5)):
                need((t in R) == ((t[0] - q0) % d == 0), "A·B 세계: 이를 수 있음 = 선호 차이가 정수")
        R = reach(d, (0, 0), "ABC", 12)
        for t in product(range(-4 * d, 4 * d + 1), range(-4, 5)):
            need(t in R, "C를 더하면 모두 이를 수 있음")
    for n in range(8):
        for w in product("ABC", repeat=n):
            end = run(2, (0, 0), w)
            need((end[0] - w.count("C")) % 2 == 0, "반 칸 떨어진 곳에 이르면 C는 홀수 번")
            for s, t in (((0, 1), (0, -1)), ((3, -2), (-1, 0)), ((0, 0), (1, 0))):
                a, b = run(2, s, w), run(2, t, w)
                need(a[1] - b[1] == s[1] - t[1]
                     and a[0] - b[0] == s[0] - t[0] + 2 * w.count("A") * (s[1] - t[1]) and a != b,
                     "함께 겪으면 기록의 차이는 그대로, 결코 같아지지 않음")
    cost = {f"{s}→{t}": shortest(1, s, t)
            for s, t in (((0, 0), (0, -1)), ((0, -1), (0, 0)), ((0, 1), (0, -1)), ((0, -1), (0, 1)))}
    need(cost["(0, 0)→(0, -1)"] == 1 and cost["(0, -1)→(0, 0)"] == 5, "가는 데 한 번, 돌아오는 데 다섯 번")
    return cost


def closure(rows, n):
    r = [rows[s] | 1 << s for s in range(n)]
    for k in range(n):
        for s in range(n):
            if r[s] >> k & 1:
                r[s] |= r[k]
    return r


def new_work():
    """§9: C가 길을 여는 조건과, 도달의 변화·새 구별의 관계."""
    for n in (2, 3):
        subsets = range(1 << n)
        for bits in range(1 << n * n):
            r = [bits >> n * s & (1 << n) - 1 for s in range(n)]
            closed = [X for X in subsets if all(r[s] & ~X == 0 for s in range(n) if X >> s & 1)]
            for c in product(range(-1, n), repeat=n):
                both = closure([r[s] | (1 << c[s] if c[s] >= 0 else 0) for s in range(n)], n)
                leaves = [X for X in closed if any(X >> s & 1 and c[s] >= 0 and not X >> c[s] & 1
                                                   for s in range(n))]
                for p, q in product(range(n), repeat=2):
                    need(bool(both[p] >> q & 1)
                         == all(X in leaves for X in closed if X >> p & 1 and not X >> q & 1),
                         "C가 길을 엶 = 가두는 옛 영역마다 C가 누군가를 내보냄")
    events = {}
    for n in (2, 3):
        count = {"아무 일 없음": 0, "도달만 늘어남": 0, "도달과 새 구별": 0}
        maps = list(product(range(n), repeat=n))
        for a, b in product(maps, repeat=2):
            old = closure([1 << a[s] | 1 << b[s] for s in range(n)], n)
            for c in maps:
                now = closure([1 << a[s] | 1 << b[s] | 1 << c[s] for s in range(n)], n)
                for D in range(1 << n):  # 옛 작품 둘을 다르게 느끼는 상태들
                    for p in range(n):
                        grows = now[p] != old[p]
                        fresh = bool(now[p] & D) and not old[p] & D
                        need(grows or not fresh, "옛 작품들 사이의 새 구별은 새 상태에서만")
                        count["도달과 새 구별" if fresh else "도달만 늘어남" if grows else "아무 일 없음"] += 1
        need(all(count.values()), "세 가지가 모두 있음")
        events[f"상태 {n}"] = count
    # 상태 둘: A와 B가 둘을 만나게 하지 못하는 세계는 하나뿐이고, 제자리가 아닌 C면 언제나 만난다.
    maps = list(product(range(2), repeat=2))
    apart = [(a, b) for a, b in product(maps, repeat=2)
             if not (lambda r: r[0] & r[1])(closure([1 << a[s] | 1 << b[s] for s in range(2)], 2))]
    need(apart == [((0, 1), (0, 1))], "상태 둘에서 A·B로 못 만나는 세계는 하나")
    joined = [c for c in maps if (lambda r: r[0] & r[1])(closure([1 << c[s] for s in range(2)], 2))]
    need(joined == [(0, 0), (1, 0), (1, 1)], "제자리가 아닌 C는 언제나 둘을 만나게 함")
    return events


def four_worlds():
    """§20.1의 네 세계 가운데 A·B만으로 정해지는 셋: 완전 도달, 분리, 비가역."""
    out = {}
    for n in range(1, 5):
        full = (1 << n) - 1
        count = {"완전 도달": 0, "분리만": 0, "비가역만": 0, "둘 다": 0}
        for bits in range(1 << n * n):
            r = [bits >> n * s & full for s in range(n)]
            R = closure(r, n)
            split = any(all((r[s] & ~X if X >> s & 1 else r[s] & X) == 0 for s in range(n))
                        for X in range(1, full))
            oneway = any(r[s] >> t & 1 and not R[t] >> s & 1 for s in range(n) for t in range(n))
            need(all(x == full for x in R) == (not split and not oneway), "완전 도달 = 분리도 비가역도 없음")
            count["둘 다" if split and oneway else "분리만" if split
                  else "비가역만" if oneway else "완전 도달"] += 1
        out[f"상태 {n}"] = count
    return out


if __name__ == "__main__":
    emit(numbers=numbers(), ab_world=ab_world(), new_work=new_work(), four_worlds=four_worlds())
