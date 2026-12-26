#!/usr/bin/env python3
"""한 대상의 완전 제어가 다른 대상의 완전 제어를 함의하는가 (queue/claude-barriers.md 6절)."""
from itertools import product
from multiprocessing import Pool
from common import emit, merge, need, taken
from control import force
from relations import partitions


def blocks(p):
    return [sum(1 << s for s in range(len(p)) if p[s] == v) for v in range(max(p) + 1)]


def implied(g, h):
    """판정 기준: h의 모든 값이, g를 어느 한 값으로 맞추기만 하면 저절로 따라온다."""
    return all(any(a & ~b == 0 for a in blocks(g)) for b in blocks(h))


def controlled_sets(args):
    """세계마다 어떤 분할(대상)들이 완전히 제어되는지 모은다."""
    n, k, first = args
    full = (1 << n) - 1
    parts = list(partitions(n))
    seen, worlds = set(), 0
    for flat in product([first], *[range(1, full + 1)] * (n * k - 1)):
        out = [flat[s * k:(s + 1) * k] for s in range(n)]
        ok = [force(out, n, range(k), Q)[0] == full for Q in range(full + 1)]
        seen.add(tuple(all(ok[b] for b in blocks(p)) for p in parts))
        worlds += 1
    return worlds, seen, taken()


def criterion():
    out = {}
    with Pool() as pool:
        for n, k in ((2, 1), (2, 2), (3, 1), (3, 2), (4, 1)):
            parts = list(partitions(n))
            worlds, seen = 0, set()
            for w, some, counts in pool.imap(controlled_sets, [(n, k, v) for v in range(1, 1 << n)]):
                worlds += w
                seen |= some
                merge(counts)
            yes = no = found = 0
            for i, g in enumerate(parts):
                for j, h in enumerate(parts):
                    broken = any(c[i] and not c[j] for c in seen)
                    if implied(g, h):
                        yes += 1
                        need(not broken, "기준이 참이면 어떤 세계에서도 깨지지 않음")
                    else:
                        no += 1
                        found += broken
                        # 정리의 증명이 만드는 세계: 제안마다 정해진 상태로 옮긴다.
                        need(any(all(T & b for b in blocks(g)) and any(not T & b for b in blocks(h))
                                 for T in range(1, 1 << n)), "기준이 거짓이면 깨는 세계가 있음")
            if k == 2 and n == 3:
                need(found == no, "상태 3, 제안 2의 전수에서 거짓인 함의가 모두 실제로 깨짐")
            out[f"상태 {n}, 제안 {k}"] = dict(worlds=worlds, pairs_implied=yes, pairs_not_implied=no,
                                         refuted_in_this_range=found)
    return out


def rows():
    """반응 행 전체(작품 n개, 반응 단계 k개)에서 순서·판별 구조·개별 선호를 비교한다."""
    table = {}
    for n in range(1, 5):
        for k in range(1, 6):
            allrows = list(product(range(k), repeat=n))
            order = {}
            split = {}
            for r in allrows:
                order.setdefault(tuple(r[x] <= r[y] for x in range(n) for y in range(n)), []).append(r)
                split.setdefault(tuple(r[x] == r[y] for x in range(n) for y in range(n)), []).append(r)

            def gives(groups, value):
                """groups를 쥐면 value도 쥐는가(판정 기준을 정의대로 계산)."""
                fixed = {value(g[0]) for g in groups.values() if len({value(r) for r in g}) == 1}
                return fixed == {value(r) for r in allrows}

            for a in range(n):
                need(gives(order, lambda r: r[a]) == (k <= n), "순서 → 개별 선호 ⇔ 반응 단계 ≤ 작품 수")
                need(gives(split, lambda r: r[a]) == (k == 1), "판별 구조 → 개별 선호는 반응이 하나일 때뿐")
            need(gives(order, lambda r: tuple(r[x] == r[y] for x in range(n) for y in range(n))),
                 "순서 → 판별 구조는 늘 성립")
            order_of = lambda r: tuple(r[x] <= r[y] for x in range(n) for y in range(n))
            need(gives(split, order_of) == (n == 1 or k == 1), "판별 구조 → 순서는 자명할 때뿐")
            for a in range(n):
                one = {}
                for r in allrows:
                    one.setdefault(r[a], []).append(r)
                need(gives(one, order_of) == (n == 1 or k == 1), "개별 선호 하나 → 순서는 자명할 때뿐")
                need(gives(one, lambda r: tuple(r[x] == r[y] for x in range(n) for y in range(n)))
                     == (n == 1 or k == 1), "개별 선호 하나 → 판별 구조는 자명할 때뿐")
            table[f"작품 {n}, 반응 {k}"] = gives(order, lambda r: r[0])
    return table


if __name__ == "__main__":
    emit(criterion=criterion(), order_controls_each_preference=rows())
