#!/usr/bin/env python3
"""강제·지킬 수 있는 영역·정책·선택 규칙·세계 장악 (queue/claude-barriers.md 3~5절).

개입 세계는 out[s][o] = 상태 s의 사람에게 제안 o를 놓았을 때 될 수 있는 상태의 모임(비지 않음).
상태의 모임은 비트로 적는다. 강제할 수 있는 상태의 모임은 고정점으로 구하고,
그것을 (1) 부분집합 전수, (2) 위치 정책 전수, (3) 선택 규칙 전수와 따로 비교한다.
"""
from itertools import product
from multiprocessing import Pool
from common import emit, merge, need, taken


def force(out, n, offers, Q):
    """제어자가 Q로 데려갈 수 있는 상태들과, 고정점까지 걸린 횟수."""
    F, rounds = Q, 0
    while True:
        G = F
        for s in range(n):
            if not F >> s & 1 and any(out[s][o] & ~F == 0 for o in offers):
                G |= 1 << s
        if G == F:
            return F, rounds
        F, rounds = G, rounds + 1


def reach(adj, n):
    r = [(1 << s) | adj[s] for s in range(n)]
    for k in range(n):
        for s in range(n):
            if r[s] >> k & 1:
                r[s] |= r[k]
    return r


def escapes(succ, n, Q):
    """한 정책 아래에서 Q를 영영 피할 수 있는 상태들(succ[s] = 될 수 있는 상태의 모임)."""
    Z = ((1 << n) - 1) & ~Q
    while True:
        Y = sum(1 << s for s in range(n) if Z >> s & 1 and succ[s] & Z)
        if Y == Z:
            return Z
        Z = Y


def lingers(succ, n, q):
    """한 정책 아래에서, q가 아닌 어떤 상태를 끝없이 되풀이해 지날 수 있는 출발점들."""
    r = reach(succ, n)
    again = [t for t in range(n) if t != q and any(r[u] >> t & 1 for u in range(n) if succ[t] >> u & 1)]
    return sum(1 << p for p in range(n) if any(r[p] >> t & 1 for t in again))


def interventions(args):
    n, k, first = args
    full = (1 << n) - 1
    offers = range(k)
    cells = [first] + [range(1, full + 1)] * (n * k - 1)
    tally = {}
    restless = []
    policies = list(product(offers, repeat=n))
    small = (full ** (n * k)) <= 400
    for flat in product(*cells):
        out = [flat[s * k:(s + 1) * k] for s in range(n)]
        guardable = [X for X in range(1, full + 1)
                     if all(out[s][o] & X for s in range(n) if X >> s & 1 for o in offers)]
        forced = {}
        for Q in range(1, full + 1):
            F, rounds = force(out, n, offers, Q)
            forced[Q] = F
            avoid = 0
            for X in guardable:
                if X & Q == 0:
                    avoid |= X
            need(F == full & ~avoid, "제어의 장벽: 강제 못 함 = Q를 피하는 지킬 수 있는 영역")
        for q in range(n):
            F, rounds = force(out, n, offers, 1 << q)
            need(rounds <= n - 1, "강제에 필요한 제안 횟수는 상태 수 - 1 이하")
            by_policy = stay = 0
            for pi in policies:
                succ = [out[s][pi[s]] for s in range(n)]
                by_policy |= full & ~escapes(succ, n, 1 << q)
                stay |= full & ~lingers(succ, n, q)
            need(by_policy == F, "위치 정책 전수 = 강제")
            holds = any(out[q][o] == 1 << q for o in offers)
            need(stay == (F if holds else 0), "머물게 하기 = 강제 + 붙잡는 제안")
        if small:
            choices = [[t for t in range(n) if out[s][o] >> t & 1] for s in range(n) for o in offers]
            safe = {Q: 0 for Q in range(1, full + 1)}
            for c in product(*choices):
                r = reach([sum(1 << t for t in set(c[s * k:(s + 1) * k])) for s in range(n)], n)
                for Q in safe:
                    safe[Q] |= sum(1 << p for p in range(n) if r[p] & Q == 0)
            for Q in safe:
                need(safe[Q] == full & ~forced[Q], "강제 못 함 = 알려져도 안전한 선택 규칙이 있음")
        change = [0] * n
        for s in range(n):
            for o in offers:
                change[s] |= out[s][o]
        r = reach(change, n)
        R = all(x == full for x in r)
        K = all(forced[1 << q] == full for q in range(n))
        need(R or not K, "K이면 R")
        refuge = [s for s in range(n) if all(out[s][o] >> s & 1 for o in offers)]
        if refuge and n > 1:
            need(not K, "늘 머물 수 있는 상태가 하나라도 있으면 K=0")
        if len(refuge) == n:
            need(all(forced[Q] == Q for Q in forced), "모두 거부할 수 있으면 강제되는 것이 없음")
        can_stay = any(out[s][o] >> s & 1 for s in range(n) for o in offers)
        key = f"R={int(R)},K={int(K)}"
        tally[key] = tally.get(key, 0) + 1
        if R and not K and not refuge:
            tally["R=1,K=0, 늘 머물 수 있는 상태 없음"] = tally.get("R=1,K=0, 늘 머물 수 있는 상태 없음", 0) + 1
            if not can_stay:
                restless.append((sum(bin(x).count("1") for x in flat), flat))
    return tally, sorted(restless)[:1], len(restless), taken()


def monopoly(args):
    """세계 장악: 경험의 모임 가운데 막을 수 없는 u를 품은 목록만 내놓을 수 있다."""
    n, m, first = args
    full = (1 << n) - 1
    menus = range(1, 1 << m)
    worlds = 0
    for cells in product(first, *[range(n)] * (n * m - 1)):
        worlds += 1
        step = [cells[s * m:(s + 1) * m] for s in range(n)]
        image = [[sum(1 << t for t in {step[s][e] for e in range(m) if menu >> e & 1})
                  for menu in range(1 << m)] for s in range(n)]
        r = reach([image[s][(1 << m) - 1] for s in range(n)], n)
        for u in range(1 << m):
            allowed = [menu for menu in menus if menu & u == u]
            for Q in range(1, full + 1):
                F, _ = force(image, n, allowed, Q)
                if u == 0:
                    need(F == sum(1 << p for p in range(n) if r[p] & Q), "막을 수 없는 경험이 없으면 장악 = 직접 제어")
                else:
                    need(F == force(image, n, [u], Q)[0], "하나라도 있으면 막는 것 말고는 힘이 없음")
                    # 막을 수 없는 경험만으로 머물 수 있는 가장 큰 영역
                    X = full & ~Q
                    while True:
                        Y = sum(1 << s for s in range(n) if X >> s & 1 and image[s][u] & X)
                        if Y == X:
                            break
                        X = Y
                    need(F == full & ~X, "보호되는 영역 = 막을 수 없는 경험만으로 머물 수 있는 영역")
                for p in range(n):
                    if r[p] & Q and not F >> p & 1:
                        need(any(r[p] >> s & 1 and not F >> s & 1 and not F >> step[s][e] & 1
                                 for s in range(n) for e in range(m) if u >> e & 1), "보호의 출처")
    return worlds, taken()


def main():
    jobs, spans = [], [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2)]
    for n, k in spans:
        jobs += [(n, k, (v,)) for v in range(1, 1 << n)]
    result, best = {}, {}
    with Pool() as pool:
        for (n, k, _), (tally, restless, count, seen) in zip(jobs, pool.imap(interventions, jobs)):
            merge(seen)
            here = result.setdefault(f"상태 {n}, 제안 {k}", {})
            for key, v in tally.items():
                here[key] = here.get(key, 0) + v
            if count:
                here["R=1,K=0, 어디에도 머물 수 없음"] = here.get("R=1,K=0, 어디에도 머물 수 없음", 0) + count
                best[(n, k)] = min(best.get((n, k), restless[0]), restless[0])
        sizes = [(2, 2), (2, 3), (3, 1), (3, 2), (3, 3)]
        mjobs = [(n, m, (v,)) for n, m in sizes for v in range(n)]
        mono = {}
        for (n, m, _), (worlds, seen) in zip(mjobs, pool.imap(monopoly, mjobs)):
            merge(seen)
            mono[f"상태 {n}, 경험 {m}"] = mono.get(f"상태 {n}, 경험 {m}", 0) + worlds
    need(all("머물 수" not in key for name in ("상태 2, 제안 1", "상태 2, 제안 2") for key in result[name]),
         "상태 둘이면 머물 자유 없는 R=1,K=0은 없음")
    smallest = {}
    for (n, k), (size, flat) in best.items():
        smallest[f"상태 {n}, 제안 {k}"] = {
            "될 수 있는 상태의 수를 모두 더한 값": size,
            "out": [[[t for t in range(n) if flat[s * k + o] >> t & 1] for o in range(k)] for s in range(n)]}
    emit(interventions={k: dict(sorted(v.items())) for k, v in result.items()},
         restless_but_unforced=smallest, monopoly_worlds=mono)


if __name__ == "__main__":
    main()
