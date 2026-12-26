#!/usr/bin/env python3
"""도달·만남·불변량·합류 (queue/claude-barriers.md 1~2절).

정리를 쓰지 않고 정의대로 부분집합·분할을 모두 훑어 비교한다.
상태 집합 {0..n-1}의 부분집합은 비트로 적는다.
"""
from itertools import permutations, product
from common import emit, need


def closure(adj, n):
    r = [(1 << s) | adj[s] for s in range(n)]
    for k in range(n):
        for s in range(n):
            if r[s] >> k & 1:
                r[s] |= r[k]
    return r


def partitions(n):
    """제한 성장 문자열로 적은 {0..n-1}의 모든 분할."""
    def go(prefix, top):
        if len(prefix) == n:
            yield tuple(prefix)
            return
        for c in range(top + 2):
            yield from go(prefix + [c], max(top, c))
    yield from go([0], 0) if n else iter([()])


def same_by_invariants(adj, n, parts):
    """모든 불변량(= 모든 변화가 한 블록 안에 머무는 분할)이 같게 보는 쌍."""
    same = [(1 << n) - 1] * n
    for blocks in parts:
        if all(adj[s] & ~blocks[s] == 0 for s in range(n)):
            for s in range(n):
                same[s] &= blocks[s]
    return same


def confluent(r, n):
    return all(r[p] & r[q]
               for s in range(n) for p in range(n) if r[s] >> p & 1
               for q in range(p) if r[s] >> q & 1)


def all_relations():
    out = {}
    for n in range(1, 5):
        full = (1 << n) - 1
        parts = []
        for c in partitions(n):
            parts.append([sum(1 << t for t in range(n) if c[t] == c[s]) for s in range(n)])
        tally = dict(relations=0, confluent=0, locally_confluent_not_confluent=0)
        shapes = set()
        for adj in product(range(1 << n), repeat=n):
            r = closure(adj, n)
            closed = [X for X in range(1 << n)
                      if all(adj[s] & ~X == 0 for s in range(n) if X >> s & 1)]
            for p in range(n):
                mine = [X for X in closed if X >> p & 1]
                # 도달 기준 Q를 무엇으로 잡든: 닿지 못함 ⇔ Q를 피하는 닫힌 영역
                for Q in range(1, full + 1):
                    need((r[p] & Q == 0) == any(X & Q == 0 for X in mine), "도달의 장벽")
                for q in range(p):
                    disjoint = any(X & Y == 0 for X in mine for Y in closed if Y >> q & 1)
                    need((r[p] & r[q] == 0) == disjoint, "만남의 장벽")
            same = same_by_invariants(adj, n, parts)
            decide = all(r[p] & r[q] for p in range(n) for q in range(p) if same[p] >> q & 1)
            conf = confluent(r, n)
            transitive = all(r[a] & r[c] for b in range(n)
                             for a in range(n) if r[a] & r[b]
                             for c in range(a) if r[b] & r[c])
            need(decide == conf == transitive, "불변량의 완전성 = 합류 = 만남의 추이성")
            local = all(r[p] & r[q] for s in range(n) for p in range(n) if adj[s] >> p & 1
                        for q in range(p) if adj[s] >> q & 1)
            tally["relations"] += 1
            tally["confluent"] += conf
            tally["locally_confluent_not_confluent"] += local and not conf
            if local and not conf:
                # 제자리 변화를 빼고 상태 이름을 바꾸어 같은 모양끼리 묶는다.
                bare = [adj[s] & ~(1 << s) for s in range(n)]
                shapes.add(min(tuple(sorted((g[s], g[t]) for s in range(n) for t in range(n)
                                            if bare[s] >> t & 1)) for g in permutations(range(n))))
        tally["shapes_ignoring_loops"] = [", ".join(f"{a}→{b}" for a, b in shape) for shape in sorted(shapes)]
        out[f"n={n}"] = tally
    need(out["n=2"]["confluent"] == out["n=2"]["relations"], "상태 둘이면 늘 합류")
    need(all(out[f"n={n}"]["locally_confluent_not_confluent"] == 0 for n in (1, 2, 3)),
         "국소 합류 반례는 상태 셋 이하에 없음")
    need(out["n=4"]["locally_confluent_not_confluent"] > 0, "상태 넷이면 있음")
    return out


def worlds():
    """결정론적 부분 전이 세계에서 불변량이 만남을 판정하지 못하는 가장 작은 경우."""
    out = {}
    for n, m in ((1, 1), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2)):
        parts = [[sum(1 << t for t in range(n) if c[t] == c[s]) for s in range(n)]
                 for c in partitions(n)]
        count = dict(worlds=0, fail=0, fail_total=0, fail_total_commuting=0,
                     fail_partial_commuting=0)
        by_defined = {}
        for cells in product(range(-1, n), repeat=n * m):
            adj = [0] * n
            for s in range(n):
                for e in range(m):
                    t = cells[s * m + e]
                    if t >= 0:
                        adj[s] |= 1 << t
            r = closure(adj, n)
            same = same_by_invariants(adj, n, parts)
            bad = any(not r[p] & r[q] for p in range(n) for q in range(p) if same[p] >> q & 1)
            count["worlds"] += 1
            if not bad:
                continue
            step = lambda s, e: -1 if s < 0 else cells[s * m + e]
            commuting = all(step(step(s, a), b) == step(step(s, b), a)
                            for s in range(n) for a in range(m) for b in range(a))
            total = -1 not in cells
            count["fail"] += 1
            count["fail_total"] += total
            count["fail_total_commuting"] += total and commuting
            count["fail_partial_commuting"] += (not total) and commuting
            defined = sum(c >= 0 for c in cells)
            by_defined[defined] = by_defined.get(defined, 0) + 1
        count["fail_by_defined_transitions"] = {str(k): by_defined[k] for k in sorted(by_defined)}
        need(count["fail_total_commuting"] == 0, "늘 가능하고 순서가 상관없으면 불변량이 완전")
        if m == 1 or n <= 2:
            need(count["fail"] == 0, "경험이 하나거나 상태가 둘이면 불변량이 완전")
        out[f"({n},{m})"] = count
    first = out["(3,2)"]["fail_by_defined_transitions"]
    need(min(map(int, first)) == 2, "003의 최소는 상태 3, 경험 2, 전이 2")
    return out


if __name__ == "__main__":
    emit(relations=all_relations(), partial_deterministic_worlds=worlds())
