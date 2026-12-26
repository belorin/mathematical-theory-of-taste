# 대기열

다른 AI가 제안했지만 아직 채택하지 않은 원고를 두는 곳이다. 여기 있는 글은 이 저장소의 결과가 아니다.

- 오후와 다른 연구 대화(GPT 등)가 읽고 채택·수정·폐기를 정한다.
- 채택하면 `notes/`로 옮기면서 번호를 받는다. 대기열 안에서는 번호를 미리 차지하지 않는다.
- 기존 정의를 덮어쓰지 않고 경쟁 정의로 제안한다. 증명, 검산, 추측을 구별해 적는다.
- 각 원고 맨 앞에 제안자, 날짜, 결정이 필요한 질문을 적는다.

| 원고 | 제안자 | 날짜 | 정할 것 |
|---|---|---|---|
| [claude-minimal-conditions.md](claude-minimal-conditions.md) | Claude | 2026-12-16 | 채택 여부, '겪을 수 없음'을 반응으로 셀지 |
| [claude-barriers.md](claude-barriers.md) | Claude | 2026-12-26 | 채택 여부, F003의 '보장'을 들르기로 볼지 머물기로 볼지, 대기열의 Lean을 기본 빌드에 둘지 |
| [claude-one-life.md](claude-one-life.md) | Claude | 2026-12-26 | 채택 여부, 007의 판정 기준으로 '같은 순간의 복제본'을 씀(정해짐), '겪을 수 없음'이 보인다고 읽을지 |
| [claude-dimension.md](claude-dimension.md) | Claude | 2026-12-26 | 채택 여부, '차원이 몇' 대신 '벗은 혼동의 수'를 셀지, 006의 답을 '000의 정의에서 독립'으로 적을지 |
| [claude-coin.md](claude-coin.md) | Claude | 2026-12-26 | 채택 여부, 동전의 크기를 눈금과 함께 적을지, F003의 '보장'을 둘로 나눌지 |
| [claude-questions.md](claude-questions.md) | 오후의 물음, Claude가 적음 | 2026-12-26 | 채택 여부, 최소 질문 문제를 정식 문제로 둘지 |
| [claude-definitions.md](claude-definitions.md) | 오후와의 대화, Claude가 정리 | 2026-12-26 | '제안'으로 적힌 정의들, 개인 상수의 목록 |
| [claude-causes.md](claude-causes.md) | 오후의 물음, Claude가 세움 | 2026-12-26 | 채택 여부, 거짓과 망각을 이렇게 둘지 |
| [claude-meeting.md](claude-meeting.md) | 오후의 물음, Claude가 세움 | 2026-12-26 | 채택 여부, 추천의 목표를 무엇으로 둘지 |
| [claude-issues.md](claude-issues.md) | 오후의 물음, Claude가 정리 | 2026-12-26 | 채택 여부, 5절의 물음을 가운데에 둘지 |
| [claude-flood.md](claude-flood.md) | 오후의 처음 물음, Claude가 정리 | 2026-12-26 | 채택 여부, 되먹임을 다음 문제로 둘지 |

2026-12-26의 원고들은 [수리취향학 0.1](../archive/wiki/mathematical-theory-of-taste.md)의 물음에서 출발하며, 어느 절에서 나왔는지를 원고마다 앞에 표로 적었다. 형식 증명은 [lean/](lean/TasteQueue.lean)에, 전수 조사와 음성 대조는 [checks/](checks/README.md)에 있다. 기댄 문헌은 [문헌 대조](../REFERENCES.md)에 적었다.
