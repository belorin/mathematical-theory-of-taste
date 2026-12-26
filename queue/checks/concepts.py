#!/usr/bin/env python3
"""노트 000의 정의로 읽은 제어 대상과 네 개념.

(1) F003의 여섯 대상: 하나를 쥐면 다른 하나도 쥐는가 (queue/claude-barriers.md 6절).
(2) 문제 006: 차원·지평·가소성·안정성을 하나씩 따로 늘릴 수 있는가 (queue/claude-dimension.md 4절).
겪을 수 없는 칸은 -1로 적고, 반응 행에서는 값 하나로 센다(노트 000의 ⊥).
"""
from itertools import product
from multiprocessing import Pool
from common import emit, merge, need, taken
from relations import partitions

NAMES = ("작품 하나의 선호", "모든 작품의 선호", "선호 순서", "판별 구조",
         "지평", "가소 경험", "얻을 수 있는 구별", "변화 법칙")
# 앞의 것이 뒤의 것을 정한다(정의에서). 이것 말고는 모두 깨지는 세계가 있어야 한다.
DETERMINES = {
    "모든 작품의 선호": {"작품 하나의 선호", "선호 순서", "판별 구조"},
    "선호 순서": {"판별 구조"},
    "변화 법칙": set(NAMES) - {"변화 법칙"},
}


def refine(label, step):
    """유한 오토마타의 상태 동치(분할 정제). 같은 번호 = 같은 언어."""
    ids = {}
    cls = [ids.setdefault(x, len(ids)) for x in label]
    size = len(ids)
    while True:
        ids = {}
        new = [ids.setdefault((cls[v],) + tuple(cls[t] for t in step[v]), len(ids)) for v in range(len(step))]
        if len(ids) == size:
            return new
        cls, size = new, len(ids)


def kernel(row):
    return tuple(row.index(v) for v in row)


def splits(p, q):
    """분할 p에서 같던 두 작품이 분할 q에서 갈라진다."""
    return any(p[a] == p[b] and q[a] != q[b] for a in range(len(p)) for b in range(a))


def read(cells, n, m, y, kinds):
    """세계 하나에서 여덟 대상의 값을 상태마다 읽는다."""
    dead = n
    nxt = [tuple(cells[s * m + e] // y if cells[s * m + e] >= 0 else dead for e in range(m))
           for s in range(n)] + [(dead,) * m]
    row = [tuple(cells[s * m + e] % y if cells[s * m + e] >= 0 else -1 for e in range(m)) for s in range(n)]
    pi = [kernel(r) for r in row]
    order = [tuple((a, b) for a in range(m) for b in range(m) if 0 <= r[a] <= r[b]) for r in row]
    law = refine(row + [None], nxt)[:n]
    horizon = refine([1] * n + [0], nxt)[:n]
    # (출발 s, 지금 u)를 상태로 하는 오토마타에서, u가 s에 없던 구별을 가지면 받아들인다.
    N = n * n
    accept = [splits(pi[s], pi[u]) for s in range(n) for u in range(n)] + [False]
    moves = [tuple(s * n + t if t != dead else N for t in nxt[u]) for s in range(n) for u in range(n)] + [(N,) * m]
    cls = refine(accept, moves)
    plastic = [cls[s * n + s] for s in range(n)]
    news = []
    for s in range(n):
        seen, stack = {s}, [s]
        while stack:
            for t in nxt[stack.pop()]:
                if t != dead and t not in seen:
                    seen.add(t)
                    stack.append(t)
        # 구별은 그것이 만드는 분할로 센다: 어떤 u의 분할로는 만들어지고 s의 분할로는 안 만들어지는 것
        news.append(frozenset(k for k in kinds if splits(pi[s], k) and any(not splits(pi[u], k) for u in seen)))
    return dict(zip(NAMES, ([r[0] for r in row], row, order, pi, horizon, plastic, news, law)))


def implied(g, h):
    """h의 모든 값에, g를 어느 한 값으로 맞추면 저절로 그 값이 되는 g의 값이 있다."""
    span = range(len(g))
    return all(any(all(h[t] == v for t in span if g[t] == u) for u in set(g)) for v in set(h))


def broken(target):
    """이 세계에서 깨지는 함의(둘 다 상수가 아닌 것만)."""
    vary = [a for a in NAMES if len(set(target[a])) > 1]
    return {(a, b) for a in vary for b in vary if a != b and not implied(target[a], target[b])}


def scan(first):
    n, m, y = 3, 2, 2
    kinds = [kernel(p) for p in partitions(m)]
    found, worlds = set(), 0
    for cells in product((first,), *[range(-1, n * y)] * (n * m - 1)):
        target = read(cells, n, m, y, kinds)
        worlds += 1
        for a, more in DETERMINES.items():
            for b in more:
                need(implied(target[a], target[b]), "정해지는 대상은 함께 제어됨")
        found |= broken(target)
    return worlds, found, taken()


def implications(pool):
    worlds, found = 0, set()
    for w, some, seen in pool.imap(scan, range(-1, 6)):
        worlds += w
        found |= some
        merge(seen)
    # 작품이 둘이면 '새 구별'이 하나뿐이라 가소 경험이 얻을 수 있는 구별을 정한다. 작품 셋의 세계 하나를 더한다.
    extra = read((5, 3, 1, 5, 2, 5, 2, 5, 3), 3, 3, 2, [kernel(p) for p in partitions(3)])
    missing = ("가소 경험", "얻을 수 있는 구별")
    need(missing not in found and missing in broken(extra), "작품 셋이면 가소 경험이 얻을 수 있는 구별을 정하지 않음")
    found.add(missing)
    table = {}
    for a in NAMES:
        table[a] = [b for b in NAMES if b != a and (a, b) not in found]
        need(set(table[a]) == DETERMINES.get(a, set()), "정해지지 않는 대상은 깨지는 세계가 있음")
    return dict(worlds=worlds, pairs=len(NAMES) * (len(NAMES) - 1), implied_pairs=sum(map(len, table.values())),
                controls_also=table)


# 작품 a b c d. 처음 상태의 분할(차원)과, c를 겪고 난 뒤의 분할(가소성, 안정성에 따라).
START = {0: "1000", 1: "1200"}
CHANGED = {  # (차원, 얻는가, 지키는가): c 뒤의 반응 행
    (0, 0, 1): "1000", (0, 1, 1): "1200", (0, 0, 0): "0000", (0, 1, 0): "0011",
    (1, 0, 1): "1200", (1, 1, 1): "1203", (1, 0, 0): "0000", (1, 1, 0): "0001",
}


def sixteen():
    """네 스위치마다 세계 하나. 길이 4 이하의 경험열을 정의대로 모두 훑는다."""
    words = [w for k in range(5) for w in product("abcd", repeat=k)]
    seen = {}
    for dim, far, gain, keep in product((0, 1), repeat=4):
        rows = {"처음": START[dim], "달라짐": CHANGED[dim, gain, keep], "흐려짐": "0000" if far else "⊥⊥⊥⊥"}

        def after(w):
            s = "처음"
            for e in w:
                if s == "흐려짐" and not far:
                    return None
                if s == "처음":
                    s = {"a": s, "b": s, "c": "달라짐", "d": "흐려짐"}[e]
            return s
        apart = lambda s: {(x, y) for x in range(4) for y in range(x) if rows[s][x] != rows[s][y]}
        ends = {w: after(w) for w in words}
        now = apart("처음")
        seen[dim, far, gain, keep] = (
            frozenset(now),
            frozenset(w for w, s in ends.items() if s),
            frozenset(w for w, s in ends.items() if s and apart(s) - now),
            frozenset(w for w, s in ends.items() if s and now <= apart(s)))
    for i in range(4):
        for key, value in seen.items():
            for other, value2 in seen.items():
                need((value[i] == value2[i]) == (key[i] == other[i]), "네 개념이 저마다 제 스위치에만 달려 있음")
                if key[i] < other[i]:
                    need(value[i] < value2[i], "스위치를 켜면 엄밀히 커짐")
    return dict(worlds=len(seen), words=len(words))


if __name__ == "__main__":
    with Pool() as pool:
        first = implications(pool)
    emit(control_targets=first, four_concepts=sixteen())
