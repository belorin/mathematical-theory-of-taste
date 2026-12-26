#!/usr/bin/env python3
"""Ker 판본에서 차원을 하나의 수로 셀 수 있는가 (queue/claude-dimension.md)."""
from itertools import combinations, product
from common import emit, need


def split(works, families):
    """구별들의 모임이 만드는 작품의 분할."""
    return tuple(tuple(d[w] for d in families) for w in range(works))


def finer(p, q):
    """분할 p가 q보다 잘거나 같다: p에서 같으면 q에서도 같다."""
    n = len(p)
    return all(q[a] == q[b] for a in range(n) for b in range(a) if p[a] == p[b])


def bases(n):
    """이진 구별로 n개의 작품을 모두 가르는 군더더기 없는 묶음을 크기별로 센다.

    구별과 그 뒤집음은 같은 정보이므로 첫 작품의 값을 0으로 맞춘다.
    """
    cuts = [(0,) + c for c in product((0, 1), repeat=n - 1) if any(c)]
    # 구별 하나가 가르는 작품 쌍의 모임(비트)
    pairs = list(combinations(range(n), 2))
    apart = [sum(1 << i for i, (a, b) in enumerate(pairs) if c[a] != c[b]) for c in cuts]
    full = (1 << len(pairs)) - 1
    sizes, example = {}, {}
    top = len(cuts) if n <= 5 else n
    for k in range(1, top + 1):
        for some in combinations(range(len(cuts)), k):
            total = 0
            for i in some:
                total |= apart[i]
            if total != full:
                continue
            redundant = False
            for i in some:
                rest = 0
                for j in some:
                    if j != i:
                        rest |= apart[j]
                if rest == full:
                    redundant = True
                    break
            if not redundant:
                sizes[k] = sizes.get(k, 0) + 1
                example.setdefault(k, ["".join(map(str, cuts[i])) for i in some])
    low = next(k for k in range(n) if 2 ** k >= n)
    need(sorted(sizes) == list(range(low, n)), "크기는 정확히 ⌈log₂ n⌉부터 n-1까지")
    need(sizes[n - 1] == n ** (n - 2), "가장 큰 묶음의 수 = 작품을 잇는 나무의 수(Cayley)")
    return dict(searched_up_to_size=top, count_by_size={str(k): sizes[k] for k in sorted(sizes)},
                example={str(k): example[k] for k in sorted(example)})


def exchange(n, z, up_to_relabelling):
    """작품 n개, 값 z가지에서 교환 공리(X)와 반교환 공리(AX)가 성립하는가."""
    D = list(product(range(z), repeat=n))
    if up_to_relabelling:
        kept = {}
        for d in D:
            seen = {}
            kept.setdefault(tuple(seen.setdefault(v, len(seen)) for v in d), d)
        D = sorted(kept)
    # A가 만드는 분할만 문제되므로, 분할마다 A를 하나씩만 둔다.
    grow = [()]
    seen = {tuple([0] * n)}
    states = [tuple([0] * n)]
    norm = lambda p: tuple({v: i for i, v in enumerate(dict.fromkeys(p))}[v] for v in p)
    while grow:
        A = grow.pop()
        base = split(n, A)
        for d in D:
            p = norm(tuple(zip(base, d)))
            if p not in seen:
                seen.add(p)
                states.append(p)
                grow.append(A + (d,))
    X = AX = True
    for p in states:
        for x, y in product(D, repeat=2):
            if finer(p, y):
                continue
            px, py = tuple(zip(p, x)), tuple(zip(p, y))
            if not finer(px, y):
                continue
            back = finer(py, x)
            if not back:
                X = False
            if back and x != y and not finer(p, x):
                AX = False
    return {"X": X, "AX": AX}


def main():
    sizes = {f"작품 {n}": bases(n) for n in range(2, 7)}
    laws = {}
    for n, z in ((1, 2), (2, 2), (2, 3), (3, 2), (3, 3), (4, 2)):
        laws[f"작품 {n}, 값 {z}"] = {"구별 그대로": exchange(n, z, False),
                                 "이름만 다른 구별을 하나로": exchange(n, z, True)}
    need(laws["작품 2, 값 2"]["구별 그대로"] == {"X": True, "AX": False}, "작품 둘: X는 성립, AX는 실패")
    need(laws["작품 3, 값 2"]["구별 그대로"]["X"], "작품 셋, 이진이면 X가 성립")
    need(not laws["작품 3, 값 3"]["구별 그대로"]["X"], "작품 셋, 값 셋이면 X가 실패")
    need(not laws["작품 4, 값 2"]["구별 그대로"]["X"], "작품 넷이면 이진이어도 X가 실패")
    need(not laws["작품 3, 값 2"]["이름만 다른 구별을 하나로"]["AX"], "이름만 다른 구별을 합쳐도 AX는 실패")
    emit(irredundant_binary_families=sizes, exchange_laws=laws)


if __name__ == "__main__":
    main()
