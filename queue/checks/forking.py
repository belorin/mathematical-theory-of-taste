#!/usr/bin/env python3
"""발견 모형과 생성 모형의 확률판 (queue/claude-one-life.md 6절).

생성 모형 G: 처음에는 모두 같고, (지금까지의 기록, 경험)이라는 칸마다 그 순간 추첨한다.
발견 모형 D: 처음부터 답안지(칸마다 적힌 답)를 품고 결정론적으로 산다.
경험 둘, 반응 둘, 길이 2의 생애에서 칸은 10개, 답안지는 1,024개다. 모두 유리수로 정확히 계산한다.
"""
from fractions import Fraction as Q
from itertools import product
from common import emit, need

E, Y = (0, 1), (0, 1)
CELLS = [((), e) for e in E] + [(((a, y),), e) for a in E for y in Y for e in E]
BOOKS = list(product(Y, repeat=len(CELLS)))
WHERE = {c: i for i, c in enumerate(CELLS)}
# 앞의 반응을 보고 다음 경험을 고르는 길이 2의 실험 여덟 가지
PLANS = [(e, (f, g)) for e in E for f in E for g in E]


def live(book, plan):
    """답안지 하나로 산 생애의 기록."""
    e, then = plan
    y = book[WHERE[(), e]]
    f = then[y]
    return ((e, y), (f, book[WHERE[((e, y),), f]]))


def from_cells(p):
    """G의 칸별 확률(반응이 1일 확률)에서 기록 확률을 구한다."""
    def prob(plan):
        e, then = plan
        out = {}
        for y in Y:
            f = then[y]
            for z in Y:
                a = p[(), e] if y else 1 - p[(), e]
                b = p[((e, y),), f] if z else 1 - p[((e, y),), f]
                out[(e, y), (f, z)] = a * b
        return out
    return prob


def from_books(weight):
    """D의 답안지 확률에서 기록 확률을 구한다."""
    def prob(plan):
        out = {}
        for book, w in weight.items():
            h = live(book, plan)
            out[h] = out.get(h, 0) + w
        return out
    return prob


def agree(P, R):
    for plan in PLANS:
        a, b = P(plan), R(plan)
        for h in set(a) | set(b):
            need(a.get(h, 0) == b.get(h, 0), "기록의 확률이 두 모형에서 정확히 같음")


def generate_to_discover():
    """G마다 같은 기록 확률의 D: 칸마다 따로 추첨한 답을 태어날 때 모두 적어 준다."""
    tried = 0
    values = [Q(0), Q(1, 2), Q(1, 3), Q(2, 5), Q(3, 4), Q(1)]
    for shift in range(30):
        p = {c: values[(shift * (i + 1) + i * i) % len(values)] for i, c in enumerate(CELLS)}
        weight = {}
        for book in BOOKS:
            w = Q(1)
            for c, y in zip(CELLS, book):
                w *= p[c] if y else 1 - p[c]
            if w:
                weight[book] = w
        need(sum(weight.values()) == 1, "답안지 확률의 합은 1")
        agree(from_cells(p), from_books(weight))
        tried += 1
    return tried


def discover_to_generate():
    """D마다 같은 기록 확률의 G: 지금까지의 기록을 조건으로 한 확률로 그때그때 추첨한다."""
    tried = 0
    for seed in range(30):
        raw = {b: (seed * 7919 + i * i * 31 + i * (seed + 3)) % 11 for i, b in enumerate(BOOKS)}
        total = sum(raw.values())
        weight = {b: Q(w, total) for b, w in raw.items() if w}
        p = {}
        for h, e in CELLS:
            past = {b: w for b, w in weight.items() if all(b[WHERE[(), a]] == y for a, y in h)}
            mass = sum(past.values())
            p[h, e] = sum(w for b, w in past.items() if b[WHERE[h, e]]) / mass if mass else Q(0)
        agree(from_cells(p), from_books(weight))
        tried += 1
    return tried


def copies():
    """같은 상태의 복제본 k개에 같은 경험을 하게 했을 때 모두 똑같이 반응할 확률."""
    table = {}
    for k in (2, 3, 5, 10):
        half = Q(1, 2) ** k * 2
        table[f"복제본 {k}"] = {"발견 모형": "1", "생성 모형(반반)": str(half)}
        for a in range(1, 20):
            p = Q(a, 20)
            need(half <= p ** k + (1 - p) ** k < 1, "반반일 때 가장 빨리 드러남")
    return table


if __name__ == "__main__":
    emit(cells=len(CELLS), books=len(BOOKS), plans=len(PLANS),
         creation_matched_by_discovery=generate_to_discover(),
         discovery_matched_by_creation=discover_to_generate(), copies_all_agree=copies())
