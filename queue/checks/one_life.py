#!/usr/bin/env python3
"""한 생애에서 알 수 있는 것과 없는 것 (queue/claude-one-life.md 1~4절).

세계는 step[s][e] = 다음 상태, resp[s][e] = 반응. 겪을 수 없는 칸은 상태를 그대로 두고
반응 -1(겪을 수 없음)을 낸다고 읽는다. 실험은 앞의 반응을 보고 다음 경험을 고를 수 있다.
"""
from collections import deque
from itertools import product
from multiprocessing import Pool
from common import emit, merge, need, taken


def classes(step, resp, n, m):
    """예측적 동치류(분할 정제)."""
    cls = [0] * n
    while True:
        ids = {}
        new = [ids.setdefault(tuple((resp[s][e], cls[step[s][e]]) for e in range(m)), len(ids))
               for s in range(n)]
        if len(ids) == len(set(cls)):
            return new
        cls = new


def origin_known(step, resp, n, m, cls):
    """어떤 적응적 실험이 처음 상태를 (예측적 동치까지) 언제나 알아내는가.

    아는 것은 (처음 후보, 지금 상태) 쌍의 모임이다. 되풀이해 도달하는 모임을 모두 모은 뒤
    '풀렸다'를 최소 고정점으로 구한다.
    """
    start = frozenset((s, s) for s in range(n))
    moves, queue = {}, deque([start])
    while queue:
        K = queue.popleft()
        if K in moves:
            continue
        moves[K] = []
        if len({cls[i] for i, _ in K}) == 1:
            continue
        for e in range(m):
            parts = {}
            for i, c in K:
                parts.setdefault(resp[c][e], set()).add((i, step[c][e]))
            parts = [frozenset(p) for p in parts.values()]
            moves[K].append(parts)
            queue.extend(parts)
    solved = {K for K in moves if len({cls[i] for i, _ in K}) == 1}
    while True:
        more = {K for K in moves if K not in solved
                and any(all(p in solved for p in parts) for parts in moves[K])}
        if not more:
            return start in solved
        solved |= more


def homing_length(step, resp, n, m, cls):
    """미리 정한 경험열 가운데, 기록이 지금 상태를 정하는 가장 짧은 것의 길이."""
    start = frozenset([frozenset(range(n))])
    seen, queue = {start}, deque([(start, 0)])
    while queue:
        groups, d = queue.popleft()
        if all(len({cls[c] for c in g}) == 1 for g in groups):
            return d
        for e in range(m):
            nxt = set()
            for g in groups:
                parts = {}
                for c in g:
                    parts.setdefault(resp[c][e], set()).add(step[c][e])
                nxt |= {frozenset(p) for p in parts.values()}
            nxt = frozenset(nxt)
            if nxt not in seen:
                seen.add(nxt)
                queue.append((nxt, d + 1))
    return None


def tables(cells, n, m, y):
    step = [[c // y if c >= 0 else s for c in cells[s * m:(s + 1) * m]] for s in range(n)]
    resp = [[c % y if c >= 0 else -1 for c in cells[s * m:(s + 1) * m]] for s in range(n)]
    return step, resp


def scan(args):
    n, m, y, total, first = args
    span = range(0 if total else -1, n * y)
    worlds = reduced = lost = silent = 0
    lengths, best = {}, None
    for cells in product(first, *[span] * (n * m - 1)):
        step, resp = tables(cells, n, m, y)
        cls = classes(step, resp, n, m)
        worlds += 1
        d = homing_length(step, resp, n, m, cls)
        need(d is not None, "지금 상태는 언제나 알 수 있음(귀환)")
        lengths[d] = lengths.get(d, 0) + 1
        if len(set(cls)) == n:
            reduced += 1
        merges = any(cls[s] != cls[t] and resp[s][e] == resp[t][e] and cls[step[s][e]] == cls[step[t][e]]
                     for s in range(n) for t in range(s) for e in range(m))
        silent += merges
        known = origin_known(step, resp, n, m, cls)
        need(known or merges, "말없이 합쳐지는 일이 없으면 처음도 앎")
        if not known:
            need(len(set(cls)) == n >= 3, "처음을 잃는 것은 상태 셋이 모두 다를 때뿐")
            lost += 1
            size = sum(c >= 0 for c in cells)
            if best is None or size < best[0]:
                best = [size, [["불가능" if c < 0 else f"{c % y}→{'abc'[c // y]}" for c in
                                cells[s * m:(s + 1) * m]] for s in range(n)], 0]
            best[2] += size == best[0]
    return worlds, reduced, lost, silent, lengths, best, taken()


def origins(pool):
    plan = [(2, 1, 2, False), (2, 2, 1, False), (2, 2, 2, False), (2, 3, 1, False),
            (3, 1, 1, False), (3, 1, 2, False), (3, 1, 3, False),
            (3, 2, 1, False), (3, 2, 2, True)]
    jobs = [(n, m, y, total, (v,)) for n, m, y, total in plan
            for v in range(0 if total else -1, n * y)]
    out = {}
    for (n, m, y, total, _), (worlds, reduced, lost, silent, lengths, best, seen) in zip(
            jobs, pool.imap(scan, jobs)):
        merge(seen)
        key = f"({n},{m},{y}) " + ("모두 가능" if total else "불가능한 칸 허용")
        o = out.setdefault(key, dict(worlds=0, all_states_differ=0, silent_merge=0, origin_lost=0,
                                     shortest_homing={}))
        o["worlds"] += worlds
        o["all_states_differ"] += reduced
        o["silent_merge"] += silent
        o["origin_lost"] += lost
        for d, c in lengths.items():
            o["shortest_homing"][d] = o["shortest_homing"].get(d, 0) + c
        if best:
            if "smallest" not in o or best[0] < o["smallest"]["transitions"]:
                o["smallest"] = dict(transitions=best[0], count=best[2], example=best[1])
            elif best[0] == o["smallest"]["transitions"]:
                o["smallest"]["count"] += best[2]
    for o in out.values():
        o["shortest_homing"] = {str(d): o["shortest_homing"][d] for d in sorted(o["shortest_homing"])}
    for key, o in out.items():
        if key.startswith("(2,") or key.startswith("(3,1,"):
            need(o["origin_lost"] == 0, "상태가 둘이거나 경험이 하나면 처음을 알 수 있음")
    need(out["(3,2,1) 불가능한 칸 허용"]["origin_lost"] > 0, "상태 셋, 경험 둘이면 처음을 잃을 수 있음")
    return out


def moore_type():
    """반응이 상태에만 달린 세계(Moore 1956의 관례)."""
    lost = worlds = 0
    for lam in product(range(2), repeat=3):
        for cells in product(range(3), repeat=6):
            step = [cells[2 * s:2 * s + 2] for s in range(3)]
            resp = [[lam[s]] * 2 for s in range(3)]
            worlds += 1
            lost += not origin_known(step, resp, 3, 2, classes(step, resp, 3, 2))
    need(lost == 0, "반응이 상태에만 달리면 상태 셋으로는 처음을 잃지 않음")
    # Moore 1956, 134쪽의 기계 A와 138~139쪽의 주장
    A = [(3, 2), (0, 2), (3, 3), (1, 1)]
    out = [0, 0, 0, 1]
    resp = [[out[s]] * 2 for s in range(4)]
    cls = classes(A, resp, 4, 2)
    need(len(set(cls)) == 4, "Moore 기계 A: 어느 두 상태도 구별됨")
    need(not origin_known(A, resp, 4, 2, cls), "Moore 기계 A: 한 벌로는 처음 상태를 알 수 없음")

    def trace(s, w):
        seen = []
        for e in map(int, w):
            seen.append(resp[s][e])
            s = A[s][e]
        return tuple(seen), s
    long, short = "000100010", "11"
    need(len({(trace(s, long)[0], trace(s, short)[0]) for s in range(4)}) == 4,
         "Moore 기계 A: 복제본 둘이면 처음 상태를 앎")
    need({trace(s, long)[1] for s in range(4)} == {3}, "Moore 기계 A: 첫 실험 뒤에는 모두 q4")
    return dict(three_state_worlds=worlds, origin_lost=lost)


def synchronizing(n):
    """눈먼 제어: 반응을 보지 않는 경험열 하나로 모두를 같은 상태로 만든다(경험 둘, 모두 가능)."""
    full = (1 << n) - 1
    count = sync = blind = 0
    longest = 0
    for cells in product(range(n), repeat=2 * n):
        f, g = cells[:n], cells[n:]
        imgs = [[0] * (full + 1), [0] * (full + 1)]
        for X in range(1, full + 1):
            low = (X & -X).bit_length() - 1
            for h, img in zip((f, g), imgs):
                img[X] = img[X & (X - 1)] | 1 << h[low]
        dist, queue = {full: 0}, deque([full])
        while queue:
            X = queue.popleft()
            for img in imgs:
                if img[X] not in dist:
                    dist[img[X]] = dist[X] + 1
                    queue.append(img[X])
        singles = [X for X in dist if X & (X - 1) == 0]
        # 쌍마다 합칠 수 있는가를 쌍 그래프에서 따로 구한다.
        merge_ok = {(p, p) for p in range(n)}
        grew = True
        while grew:
            grew = False
            for p in range(n):
                for q in range(p):
                    if (p, q) in merge_ok:
                        continue
                    for h in (f, g):
                        a, b = max(h[p], h[q]), min(h[p], h[q])
                        if (a, b) in merge_ok:
                            merge_ok.add((p, q))
                            grew = True
                            break
        pairs = len(merge_ok) == n * (n + 1) // 2
        need(bool(singles) == pairs, "둘씩 합칠 수 있음 = 한꺼번에 합칠 수 있음")
        r = [1 << s | 1 << f[s] | 1 << g[s] for s in range(n)]
        for k in range(n):
            for s in range(n):
                if r[s] >> k & 1:
                    r[s] |= r[k]
        R = all(x == full for x in r)
        need((len(singles) == n) == (R and pairs), "눈먼 완전 제어 = R + 둘씩 합칠 수 있음")
        count += 1
        blind += len(singles) == n
        if singles:
            sync += 1
            longest = max(longest, min(dist[X] for X in singles))
    need(longest == (n - 1) ** 2, "가장 긴 최단 합치기 = (상태 수 - 1)의 제곱")
    return dict(worlds=count, mergeable=sync, blind_full_control=blind, longest_shortest_word=longest)


def distinguish(step, resp, m, p, q):
    """두 상태의 기록을 가르는 가장 짧은 경험열(없으면 None)."""
    seen, queue = {(p, q)}, deque([(p, q, ())])
    while queue:
        a, b, w = queue.popleft()
        for e in range(m):
            if resp[a][e] != resp[b][e]:
                return w + (e,)
            nxt = (step[a][e], step[b][e])
            if nxt not in seen:
                seen.add(nxt)
                queue.append((*nxt, w + (e,)))
    return None


def world_from_one_life():
    """후보 세계가 유한하고 되돌아올 수 있으면 한 생애로 세계 전체를 안다.

    상태 둘, 경험 둘, 반응 둘인 세계 256개 × 처음 상태 둘 = 후보 512개를 하나로 이어 붙이고,
    Lean 정리 `homing`의 증명대로 귀환열 하나를 만든다.
    """
    step, resp = [], []
    for cells in product(range(4), repeat=4):
        base = len(step)
        for s in range(2):
            step.append([base + cells[2 * s + e] // 2 for e in range(2)])
            resp.append([cells[2 * s + e] % 2 for e in range(2)])
    N = len(step)
    cls = classes(step, resp, N, 2)
    word, rec, cur = [], [()] * N, list(range(N))
    while True:
        groups = {}
        for s in range(N):
            groups.setdefault(rec[s], []).append(s)
        bad = next(((g[0], t) for g in groups.values() for t in g if cls[cur[t]] != cls[cur[g[0]]]), None)
        if bad is None:
            break
        for e in distinguish(step, resp, 2, cur[bad[0]], cur[bad[1]]):
            word.append(e)
            rec = [r + (resp[c][e],) for r, c in zip(rec, cur)]
            cur = [step[c][e] for c in cur]

    def reachable(s):
        seen, stack = {s}, [s]
        while stack:
            for t in step[stack.pop()]:
                if t not in seen:
                    seen.add(t)
                    stack.append(t)
        return seen
    R = [reachable(s) for s in range(N)]
    known = 0
    for group in groups.values():
        for p in group:
            if all(p in R[t] for t in R[p]):
                mine = {cls[t] for t in R[p]}
                for q in group:
                    need(mine <= {cls[t] for t in R[q]}, "되돌아올 수 있으면 세계 전체를 앎")
                    known += 1
    return dict(candidates=N, homing_word_length=len(word), records=len(groups), pairs_checked=known)


def control_by_responses():
    """처음을 모르고 반응만 보아도, R=1이면 누구든 원하는 상태로 데려갈 수 있다."""
    worlds = lost_but_controlled = 0
    for cells in product(range(6), repeat=6):
        step, resp = tables(cells, 3, 2, 2)
        r = [1 << s | 1 << step[s][0] | 1 << step[s][1] for s in range(3)]
        for k in range(3):
            for s in range(3):
                if r[s] >> k & 1:
                    r[s] |= r[k]
        if any(x != 7 for x in r):
            continue
        worlds += 1
        cls = classes(step, resp, 3, 2)
        # 귀환열을 찾아 기록마다 지금 상태의 대표를 정한다.
        start = tuple((s, (), s) for s in range(3))
        queue, seen = deque([start]), set()
        while queue:
            now = queue.popleft()
            groups = {}
            for _, h, c in now:
                groups.setdefault(h, set()).add(c)
            if all(len({cls[c] for c in g}) == 1 for g in groups.values()):
                break
            key = frozenset(map(frozenset, groups.values()))
            if key in seen:
                continue
            seen.add(key)
            for e in range(2):
                queue.append(tuple((s, h + (resp[c][e],), step[c][e]) for s, h, c in now))
        for q in range(3):
            for h, g in groups.items():
                rep = min(g)
                back, stack = {rep: ()}, deque([rep])
                while stack:
                    a = stack.popleft()
                    for e in range(2):
                        if step[a][e] not in back:
                            back[step[a][e]] = back[a] + (e,)
                            stack.append(step[a][e])
                for c in g:
                    for e in back[q]:
                        c = step[c][e]
                    need(cls[c] == cls[q], "반응만 보고 원하는 상태로")
        lost_but_controlled += not origin_known(step, resp, 3, 2, cls)
    return dict(worlds_with_full_reach=worlds, of_which_origin_lost=lost_but_controlled)


def finite_discovery():
    """숨은 상태가 N개뿐이면 같은 경험에 N번 같게 반응한 뒤 처음 다르게 반응할 수 없다."""
    out = {}
    for N in range(1, 6):
        longest = 0
        for f in product(range(N), repeat=N):
            for lam in product(range(2), repeat=N):
                s, run, first = 0, 0, lam[0]
                for _ in range(N + 1):
                    if lam[s] != first:
                        break
                    s, run = f[s], run + 1
                else:
                    continue
                longest = max(longest, run)
        need(longest == N - 1, "상태 N개로 같은 반응을 되풀이하다 바꿀 수 있는 것은 N-1번까지")
        out[f"상태 {N}"] = longest
    return out


def counted(job):
    fn, args = job
    return fn(*args), taken()


def main():
    with Pool() as pool:
        jobs = [(synchronizing, (n,)) for n in (2, 3, 4)]
        jobs += [(world_from_one_life, ()), (control_by_responses, ()), (moore_type, ()),
                 (finite_discovery, ())]
        waiting = pool.map_async(counted, jobs, chunksize=1)
        origin = origins(pool)
        found = []
        for result, seen in waiting.get():
            merge(seen)
            found.append(result)
    emit(origin=origin, moore_type=found[5],
         blind=dict(zip(("상태 2", "상태 3", "상태 4"), found)),
         world_from_one_life=found[3], control_by_responses=found[4], finite_discovery=found[6])


if __name__ == "__main__":
    main()
