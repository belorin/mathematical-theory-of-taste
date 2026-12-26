#!/usr/bin/env python3
"""음성 대조: 주장이나 계산을 한 곳씩 일부러 틀리게 바꾼 사본이 실제로 멈추는지 본다.

원본은 건드리지 않는다. 사본은 임시 폴더에 만들고 끝나면 지운다.
"""
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CHECKS = Path("queue/checks")
TEXT = Path("archive/wiki/mathematical-theory-of-taste.md")

# (돌릴 스크립트, 바꿀 파일(없으면 스크립트 자신), 원래 글자, 틀린 글자, 무엇을 틀리게 했는가)
WRONG = [
    ("base_text", None, "((t[0] - q0) % d == 0)", "((t[0] - q0) % 1 == 0)",
     "A·B 세계에서 언제나 이를 수 있다고 함"),
    ("base_text", None, '(end[0] - w.count("C")) % 2 == 0', "end[0] % 2 == 0",
     "C를 지나도 선호의 차이가 정수라고 함"),
    ("base_text", None, '2 * w.count("A") * (s[1] - t[1])', "2 * (s[1] - t[1])",
     "함께 겪을 때 벌어지는 차이가 A의 횟수와 무관하다고 함"),
    ("base_text", None, 'cost["(0, -1)→(0, 0)"] == 5', 'cost["(0, -1)→(0, 0)"] == 4',
     "돌아오는 비용을 하나 줄임"),
    ("base_text", None, "== all(X in leaves for X in closed", "== any(X in leaves for X in closed",
     "C가 가두는 영역 하나만 뚫어도 길이 열린다고 함"),
    ("base_text", None, "need(grows or not fresh,", "need(fresh or not grows,",
     "도달이 늘면 새 구별도 생긴다고 함"),
    ("base_text", None, "(not split and not oneway)", "(not split)",
     "분리만 없으면 완전 도달이라고 함"),
    ("base_text", TEXT, "68개에서 117개로", "68개에서 118개로",
     "바탕 글에 적힌 수를 하나 바꿈"),
    ("relations", None, "need(decide == conf == transitive,", "need(decide == (not conf) == transitive,",
     "합류 기준을 뒤집음"),
    ("relations", None, "need((r[p] & Q == 0) == any(X & Q == 0 for X in mine)",
     "need((r[p] & Q == 0) == any(X & Q == 0 for X in mine[1:])", "닫힌 영역 하나를 빠뜨림"),
    ("relations", None, "need(min(map(int, first)) == 2,", "need(min(map(int, first)) == 3,",
     "003의 최소 전이 수를 3이라 함"),
    ("control", None, "if all(out[s][o] & X for s in range(n) if X >> s & 1 for o in offers)]",
     "if any(out[s][o] & X for s in range(n) if X >> s & 1 for o in offers)]",
     "지킬 수 있는 영역을 '어떤 제안에서'로 약하게 함"),
    ("control", None, "need(stay == (F if holds else 0),", "need(stay == F,", "붙잡는 제안 조건을 뺌"),
    ("control", None, "need(F == force(image, n, [u], Q)[0],", "need(F == force(image, n, [(1 << m) - 1], Q)[0],",
     "모두 내놓는 것이 최선이라 함"),
    ("control", None, "need(rounds <= n - 1,", "need(rounds <= n - 2,", "필요한 제안 횟수를 하나 줄임"),
    ("targets", None, "need(gives(order, lambda r: r[a]) == (k <= n),", "need(gives(order, lambda r: r[a]) == (k < n),",
     "순서와 선호의 경계를 하나 옮김"),
    ("targets", None, "return all(any(a & ~b == 0 for a in blocks(g)) for b in blocks(h))",
     "return any(any(a & ~b == 0 for a in blocks(g)) for b in blocks(h))", "함의 기준을 약하게 함"),
    ("concepts", None, '"선호 순서": {"판별 구조"},', '"선호 순서": {"판별 구조", "작품 하나의 선호"},',
     "순서가 늘 선호를 정한다고 함"),
    ("concepts", None, '(1, 0, 1): "1200"', '(1, 0, 1): "1203"', "열여섯 세계의 행 하나를 바꿈"),
    ("one_life", None, 'need(known or merges,', "need(known,", "처음을 언제나 알 수 있다고 함"),
    ("one_life", None, 'need(known or merges,', "need(known != merges,",
     "말없이 합쳐지는 일이 있으면 반드시 처음을 잃는다고 함"),
    ("one_life", None, "need(longest == (n - 1) ** 2,", "need(longest == (n - 1) ** 2 - 1,",
     "가장 긴 합치기를 하나 줄임"),
    ("one_life", None, 'need(lost == 0, "반응이 상태에만', 'need(lost > 0, "반응이 상태에만',
     "반응이 상태에만 달려도 잃는다고 함"),
    ("one_life", None, "need(bool(singles) == pairs,", "need(bool(singles),", "늘 합칠 수 있다고 함"),
    ("forking", None,
     "p[h, e] = sum(w for b, w in past.items() if b[WHERE[h, e]]) / mass if mass else Q(0)",
     "p[h, e] = sum(w for b, w in weight.items() if b[WHERE[h, e]])", "과거를 조건으로 두지 않음"),
    ("coin", None, "need(d / 2 <= e <= d,", "need(d <= e <= d,", "가장 좋은 예측도 어긋나는 만큼 틀린다고 함"),
    ("coin", None, "any(out[s][o] & ~K == 0 for o in offers))", "any(out[s][o] & K for o in offers))",
     "남을 길이 하나라도 있으면 붙잡아 둘 수 있다고 함"),
    ("coin", None, "and any(out[s][o] & ~X == 0 and out[s][o] & Y for o in offers))",
     "and any(out[s][o] & Y for o in offers))", "되돌릴 수 없는 갈림을 무시함"),
    ("coin", None, "need(almost == R,", "need(sure == R,", "고르는 사람에게도 완전 제어가 완전 도달과 같다고 함"),
    ("coin", None, "need(max(U) <= (6 ** n - 1) ** (step // n),", "need(max(U) == 0,",
     "구석이 없으면 정해진 횟수 안에 반드시 떠난다고 함"),
    ("coin", None, "head = F(1) if j + 1 >= k else left[n - 1, k, j + 1]", "head = F(1)",
     "굳어 가는 사람이 고비마다 앞면 한 번이면 떠난다고 함"),
    ("coin", None, "need(not chooser,", "need(not coin,", "작품이 동전을 던지는 사람에게도 힘이 되지 않는다고 함"),
    ("dimension", None, "need(sorted(sizes) == list(range(low, n)),", "need(sorted(sizes) == [low],",
     "묶음의 크기가 하나라 함"),
    ("dimension", None, "need(sizes[n - 1] == n ** (n - 2),", "need(sizes[n - 1] == n ** (n - 2) + 1,",
     "가장 큰 묶음의 수를 하나 늘림"),
]


def caught(case):
    script, target, old, new, what = case
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / CHECKS).mkdir(parents=True)
        (root / TEXT).parent.mkdir(parents=True)
        for f in (ROOT / CHECKS).glob("*.py"):
            shutil.copy(f, root / CHECKS)
        shutil.copy(ROOT / TEXT, root / TEXT)
        file = root / (target or CHECKS / f"{script}.py")
        text = file.read_text(encoding="utf-8")
        if text.count(old) != 1:
            sys.exit(f"바꿀 곳을 하나로 정하지 못함: {script}: {old}")
        file.write_text(text.replace(old, new), encoding="utf-8")
        p = subprocess.run([sys.executable, str(root / CHECKS / f"{script}.py")], cwd=root / CHECKS,
                           capture_output=True, text=True, encoding="utf-8", timeout=60)
    line = next((x for x in reversed(p.stderr.splitlines()) if "어긋남" in x), "")
    return bool(p.returncode and line), script, what, line.split("어긋남: ")[-1]


if __name__ == "__main__":
    with ThreadPoolExecutor(3) as pool:
        out = list(pool.map(caught, WRONG))
    for ok, script, what, line in out:
        print("잡음" if ok else "못 잡음", script, what, line, sep=" | ")
    missed = sum(not ok for ok, *_ in out)
    print(f"틀리게 바꾼 {len(out)}가지 가운데 못 잡은 것 {missed}")
    sys.exit(bool(missed))
