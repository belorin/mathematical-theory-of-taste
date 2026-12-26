# 취향수리학 — Mathematical Theory of Taste

공개 연구 노트와 형식수학 실험. 인간과 AI가 어떤 차이를 감각하고 평가하며, 경험으로 변화하는지를 연구한다. 아직 확립된 학문이나 새로운 수학적 정리의 발견을 주장하지 않는다.

## 연구의 중심 질문

- **취향 차원** — 현재 독립적으로 감각할 수 있는 차이의 구조.
- **취향 지평** — 현재 접근 가능한 미적 경험의 범위.
- **취향 가소성** — 새로운 차원을 획득할 수 있는 능력.
- **취향 안정성** — 새로운 경험에도 기존의 구조를 유지할 수 있는 능력.

행렬은 모형의 후보일 뿐이다. 경험의 순서와 비가역성, 불변량과 비교차, 공간의 변화, 개인과 집단의 다양성을 행렬·그래프·순서 등 경쟁 모형에서 검토한다.

## 세 가지 근본 미해결 문제

[근본 미해결 문제 F001~F003](FUNDAMENTAL_PROBLEMS.md): 취향의 도달 가능성, 완전 계산 가능성, 완전 제어 가능성. 기존 연구 과제와 구분하며, 세계의 비트 분류와 제어 대상의 비서열적 개념 분류를 함께 기록한다.

## 읽는 순서

- [연구 방법과 명제의 형식](RESEARCH.md)
- [최소 공리 — 상태·경험·반응·폐포, 직관 → 최소 반례](notes/000-minimal-axioms.md)
- [연구 문제 002~008 및 실험](PROBLEMS.md)
- [E001 — 작은 취향 세계 전수 조사 (139,299개)](experiments/small-world/README.md)
- [008 — 창작과 판별의 공진화](notes/008-creation-discrimination.md)
- [연구 인계 및 독립 검토 안내](HANDOFF.md)
- [대기열 — 채택을 기다리는 원고, 그 형식 증명과 검산](queue/README.md)
- [문헌 대조 — 어떤 원전을 어디까지 확인했는가](REFERENCES.md)
- [그림 실험실 — 조작형 수학 예제](https://belorin.github.io/figures/taste/)
- [첫 명제 — 불변량과 만남의 불가능성](notes/001-reachability.md)
- [Lean 형식 증명](Taste/Reachability.lean)
- [기존 위키의 기초 이론](archive/wiki/taste-calculator-foundations.md)
- [수리취향학 0.1 및 2026-12-15 증보](archive/wiki/mathematical-theory-of-taste.md)
- [스타일 대수](archive/wiki/taste-calculator-style-algebra.md)
- [생성형 취향 계산기 어댑터](archive/wiki/taste-calculator-adapter.md)

archive/wiki는 [기존 위키](https://github.com/belorin/belorin.github.io)의 연구 원고를 출처와 함께 보존한 초기 스냅샷이다. 기존 사이트와 실험은 삭제하지 않는다. 이후 형식 연구의 정본은 이 저장소에서 관리한다.

## 검증

Lean 4와 Lake를 사용한다. 최초 모형은 Lean 기본 라이브러리만 사용한다. Mathlib은 필요한 수학이 정해진 뒤 도입한다.

```sh
lake build
```

채택된 결과(`Taste`)와 대기열 원고의 형식 증명(`TasteQueue`)을 함께 빌드한다. 둘은 서로 다른 라이브러리이며, 대기열 쪽은 아직 이 저장소의 결과가 아니다.

[자동 검증 상태](https://github.com/belorin/mathematical-theory-of-taste/actions)에서 실제 결과를 확인한다. 증명 검증, 학술적 신규성, 인간·AI에 대한 실증은 서로 다른 상태다.

## 연구 원칙

가설을 증명된 사실로 바꾸어 부르지 않는다. 실패한 공리, 반례, 경쟁 모형, 문헌의 검증 상태를 보존한다. 원본 대화나 사적 정보는 공개하지 않는다. AI의 유창한 설명은 외부 검증을 대체하지 않는다.
