#!/usr/bin/env python3
"""동전의 크기, 들르게 하기, 머물게 하기, 굳어 가는 사람, 작품의 수 (queue/claude-coin.md).

확률은 모두 분수로 정확히 계산한다. 정리의 판정 기준(화살표가 있는가만 본다)과,
연립방정식으로 푼 확률(정리를 쓰지 않는다)을 따로 구해 견준다.
개입 세계는 control.py와 같이 out[s][o] = 될 수 있는 상태의 모임(비트)이다.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from multiprocessing import Pool
from common import emit, merge, need, taken

# 될 수 있는 상태마다 붙이는 무게. 확률은 될 수 있는 것들의 무게에 비례한다.
WEIGHTS = ((1, 1, 1), (1, 2, 5), (100, 1, 7))


# ---- 1. 자 ----

def ruler():
    faces = 0
    for m in range(1, 9):
        for r in combinations_with_replacement(range(4), m):
            d = F(sum(a != b for a in r for b in r), m * m)
            e = min(F(sum(a != g for a in r), m) for g in range(4))
            kinds = len(set(r))
            need(d / 2 <= e <= d, "어긋남의 절반 ≤ 가장 좋은 예측의 오류 ≤ 어긋남")
            need((e == d / 2) == (d == 0), "아래쪽 등호는 어긋남이 없을 때뿐")
            counts = {r.count(g) for g in set(r)}
            need((e == d) == (len(counts) == 1), "위쪽 등호는 나올 수 있는 반응이 모두 똑같이 나올 때뿐")
            if kinds == 2:
                need(d == 2 * e * (1 - e), "반응이 둘이면 어긋남 = 2e(1-e)")
            if kinds > 1:
                need(d <= e * (2 - F(kinds, kinds - 1) * e), "Cover·Hart의 위쪽 한계")
            for merge_to in product(range(2), repeat=4):
                c = [merge_to[a] for a in r]
                need(F(sum(a != b for a in c for b in c), m * m) <= d, "거칠게 묶으면 어긋남은 늘지 않음")
            faces += 1
    for m in range(1, 6):
        coins = list(combinations_with_replacement(range(3), m))
        own = {r: sum(a != b for a in r for b in r) for r in coins}
        for r in coins:
            for s in coins:
                need(own[r] + own[s] <= 2 * sum(a != b for a in r for b in s), "다시 묻기는 위쪽 한계")
                both = r + s
                need(2 * (own[r] + own[s]) <= sum(a != b for a in both for b in both),
                     "같은 순간을 촘촘히 나누면 어긋남의 평균은 늘지 않음")
    return faces


# ---- 2. 규칙 하나를 정한 뒤의 확률 ----

def solve(rows, rhs):
    """분수 연립방정식(가우스 소거)."""
    n = len(rhs)
    m = [list(rows[i]) + [rhs[i]] for i in range(n)]
    for i in range(n):
        p = next(j for j in range(i, n) if m[j][i])
        m[i], m[p] = m[p], m[i]
        m[i] = [v / m[i][i] for v in m[i]]
        for j in range(n):
            if j != i and m[j][i]:
                m[j] = [a - m[j][i] * b for a, b in zip(m[j], m[i])]
    return [row[n] for row in m]


def visit_probability(succ, n, Q, w):
    """규칙이 정해진 사람이 언젠가 Q에 들를 확률. succ[s] = 될 수 있는 상태의 모임."""
    can = Q
    while True:
        new = can | sum(1 << s for s in range(n) if succ[s] & can)
        if new == can:
            break
        can = new
    inner = [s for s in range(n) if can >> s & 1 and not Q >> s & 1]
    p = lambda s, t: F(w[t], sum(w[u] for u in range(n) if succ[s] >> u & 1)) if succ[s] >> t & 1 else F(0)
    x = solve([[F(s == t) - p(s, t) for t in inner] for s in inner],
              [sum(p(s, t) for t in range(n) if Q >> t & 1) for s in inner]) if inner else []
    return [F(1) if Q >> s & 1 else x[inner.index(s)] if s in inner else F(0) for s in range(n)]


def chains(n):
    """규칙이 정해진 사람 전부(상태마다 될 수 있는 상태의 모임 하나)에 대해, 무게마다
    (확률이 정확히 1인 상태들, 확률이 0보다 큰 상태들)."""
    full = (1 << n) - 1
    table = {}
    for succ in product(range(1, full + 1), repeat=n):
        for Q in range(1, full):
            row = []
            for w in WEIGHTS:
                x = visit_probability(succ, n, Q, w)
                need(all(0 <= v <= 1 for v in x), "확률은 0과 1 사이")
                row.append((sum(1 << s for s in range(n) if x[s] == 1),
                            sum(1 << s for s in range(n) if x[s] > 0)))
            table[succ, Q] = tuple(row)
    return table


# ---- 3. 정리의 판정 기준: 화살표만 본다 ----

def held(out, n, offers, T):
    """T 안에서 붙잡아 둘 수 있는 가장 큰 구석."""
    K = T
    while True:
        L = sum(1 << s for s in range(n) if K >> s & 1 and any(out[s][o] & ~K == 0 for o in offers))
        if L == K:
            return K
        K = L


def leads(out, n, offers, Q):
    """확률 1로 Q에 들르게 할 수 있는 상태들: 새지 않는 제안만으로 Q에 이를 길이 늘 남는 가장 큰 구역."""
    X = (1 << n) - 1
    while True:
        Y = Q
        while True:
            Z = Y | sum(1 << s for s in range(n) if X >> s & 1
                        and any(out[s][o] & ~X == 0 and out[s][o] & Y for o in offers))
            if Z == Y:
                break
            Y = Z
        if Y == X:
            return X
        X = Y


def force(out, n, offers, Q):
    """고르는 사람까지 반드시 Q로 데려갈 수 있는 상태들."""
    A = Q
    while True:
        B = A | sum(1 << s for s in range(n) if any(out[s][o] & ~A == 0 for o in offers))
        if B == A:
            return A
        A = B


def reaches(succ, n, Q, inside):
    """inside 안의 길로 Q에 이를 수 있는 상태들."""
    A = Q
    while True:
        B = A | sum(1 << s for s in range(n) if inside >> s & 1 and succ[s] & A)
        if B == A:
            return A
        A = B


def worlds(args):
    n, k, first = args
    full = (1 << n) - 1
    offers = range(k)
    rules = list(product(offers, repeat=n))
    table = TABLE[n]
    tally = {}
    for flat in product(first, *[range(1, full + 1)] * (n * k - 1)):
        out = [flat[s * k:(s + 1) * k] for s in range(n)]
        change = [0] * n
        for s in range(n):
            for o in offers:
                change[s] |= out[s][o]
        lives = [tuple(out[s][f[s]] for s in range(n)) for f in rules]
        sure, almost, stay = True, True, True
        for Q in range(1, full):
            T = full & ~Q
            X, K, A = leads(out, n, offers, Q), held(out, n, offers, T), force(out, n, offers, Q)
            path = reaches(change, n, Q, full)
            near = reaches(change, n, K, T) if K else 0
            need(A & ~X == 0 and X & ~path == 0, "반드시 ⊆ 확률 1 ⊆ 가능")
            for i in range(len(WEIGHTS)):
                one = some = never = missed = 0
                always = full
                for c in lives:
                    p1, p0 = table[c, Q][i]
                    one |= p1                # 이 규칙으로 확률 1로 Q에 들름
                    some |= p0
                    never |= full & ~p0      # 이 규칙으로 확률 1로 T에 머묾
                    missed |= full & ~p1     # 이 규칙으로 T에 머물 확률이 0보다 큼
                need(one == X, "들르게 하기: 확률 1 ⇔ 새지 않고 갈 길이 늘 남은 구역")
                need(some == path, "들를 확률이 0보다 크다 ⇔ 길이 있다")
                need(never == K, "머물게 하기: 확률 1 ⇔ 붙잡아 둘 수 있는 구석")
                need(missed == near, "머물 확률이 0보다 크다 ⇔ 구석에 이를 길이 안에 있다")
            if not K:
                # 규칙이 아니라 지금까지를 모두 보는 정책 전부에 대해: 고른 면으로 센다(면 6개).
                U = [T >> s & 1 for s in range(n)]
                for step in range(1, 2 * n + 1):
                    U = [max(sum(U[t] * (6 // bin(out[s][o]).count("1")) for t in range(n)
                                 if out[s][o] >> t & 1) for o in offers) if T >> s & 1 else 0
                         for s in range(n)]
                    if step % n == 0:
                        need(max(U) <= (6 ** n - 1) ** (step // n), "구석이 없으면 어떤 정책으로도 머물 확률이 줄어듦")
        for q in range(n):
            here = 1 << q
            sure &= force(out, n, offers, here) == full
            reach = leads(out, n, offers, here) == full
            almost &= reach
            stay &= reach and any(out[q][o] == here for o in offers)
        R = all(reaches(change, n, 1 << q, full) == full for q in range(n))
        need(almost == R, "동전을 던지는 사람에게는 완전 제어(들르기) = 완전 도달")
        need(almost or not sure, "반드시이면 확률 1")
        key = f"R={int(R)}, 반드시 들르기={int(sure)}, 확률 1로 들르기={int(almost)}, 확률 1로 머물기={int(stay)}"
        tally[key] = tally.get(key, 0) + 1
    return tally, taken()


# ---- 4. 굳어 가는 사람: 상태가 무한히 많을 때 ----

def hardening(rounds=40):
    """k번째 고비에서는 앞면이 k번 이어져야 떠난다. rounds번 안에 떠날 확률을 정확히 구한다."""
    left = {}
    for n in range(rounds + 1):
        for k in range(2, 2 + rounds - n + 1):
            for j in range(k):
                if n == 0:
                    left[n, k, j] = F(0)
                    continue
                head = F(1) if j + 1 >= k else left[n - 1, k, j + 1]
                left[n, k, j] = (head + left[n - 1, k + 1, 0]) / 2
                need(left[n - 1, k, j] <= left[n, k, j], "떠났을 확률은 줄지 않음")
                need(left[n, k, j] <= F(2 ** j + 1, 2 ** k), "굳어 가는 사람이 언젠가 떠날 확률의 한계")
    slow = fast = F(1)
    for k in range(2, 400):
        slow *= 1 - F(1, k)
        fast *= 1 - F(1, k * k)
        need(slow == F(1, k), "떠날 확률이 1/k로 줄면 남아 있을 확률은 0으로 감")
        need(fast == F(k + 1, 2 * k), "떠날 확률이 1/k²로 줄면 남아 있을 확률은 1/2로 감")
    return {f"둘째 고비에서 {n}번 안에 떠날 확률": round(float(left[n, 2, 0]), 6) for n in (5, 10, rounds)}


# ---- 5. 작품을 장악한 쪽 ----

def monopoly(args):
    """세계 장악: 막을 수 없는 u를 품은 목록만 내놓을 수 있다."""
    n, m, first = args
    full = (1 << n) - 1
    count = {"세계와 막을 수 없는 경험의 짝": 0, "작품이 고르는 사람에게 힘을 보탬": 0,
             "작품이 동전을 던지는 사람에게 힘을 보탬": 0}
    for cells in product(first, *[range(n)] * (n * m - 1)):
        step = [cells[s * m:(s + 1) * m] for s in range(n)]
        image = [[sum(1 << t for t in {step[s][e] for e in range(m) if menu >> e & 1})
                  for menu in range(1 << m)] for s in range(n)]
        for u in range(1, 1 << m):
            menus = [menu for menu in range(1, 1 << m) if menu & u == u]
            count["세계와 막을 수 없는 경험의 짝"] += 1
            chooser = coin = False
            for Q in range(1, full):
                T = full & ~Q
                C = T
                while True:
                    D = sum(1 << s for s in range(n) if C >> s & 1 and image[s][u] & ~C == 0)
                    if D == C:
                        break
                    C = D
                need(held(image, n, menus, T) == C, "장악자가 붙잡는 구석 = 막을 수 없는 경험이 밖으로 이끌지 않는 영역")
                chooser |= force(image, n, menus, Q) != force(image, n, [u], Q)
                coin |= leads(image, n, menus, Q) != leads(image, n, [u], Q)
            need(not chooser, "작품은 고르는 사람을 강제하는 데 보탬이 안 됨")
            count["작품이 고르는 사람에게 힘을 보탬"] += chooser
            count["작품이 동전을 던지는 사람에게 힘을 보탬"] += coin
    return count, taken()


TABLE = {n: chains(n) for n in (2, 3)}


def main():
    coins = ruler()
    spans = [(2, 1), (2, 2), (3, 1), (3, 2)]
    jobs = [(n, k, (v,)) for n, k in spans for v in range(1, 1 << n)]
    result, mono = {}, {}
    with Pool() as pool:
        for (n, k, _), (tally, seen) in zip(jobs, pool.imap(worlds, jobs)):
            merge(seen)
            here = result.setdefault(f"상태 {n}, 제안 {k}", {})
            for key, v in tally.items():
                here[key] = here.get(key, 0) + v
        mjobs = [(n, m, (v,)) for n, m in [(2, 2), (2, 3), (3, 2), (3, 3)] for v in range(n)]
        for (n, m, _), (count, seen) in zip(mjobs, pool.imap(monopoly, mjobs)):
            merge(seen)
            here = mono.setdefault(f"상태 {n}, 경험 {m}", {})
            for key, v in count.items():
                here[key] = here.get(key, 0) + v
    emit(coins=coins, hardening=hardening(), weights=WEIGHTS, worlds={k: dict(sorted(v.items())) for k, v in result.items()},
         monopoly=mono)


if __name__ == "__main__":
    main()
