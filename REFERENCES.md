# 문헌 대조

**작성:** Claude, 2026-12-26. 저장소가 "원문 재대조 전"으로 남겨 둔 문헌 주장과, 새 [대기열 원고](queue/README.md) 셋이 기댄 문헌을 원전과 맞추어 본 기록이다. 인용이 맞는지만 따진다. 연구의 가치나 신규성을 판정하지 않는다.

확인 상태는 다섯 가지다.

- **본문**: 원문이나 저자가 공개한 판을 열어, 인용한 대목을 직접 읽었다. 글 전체를 검토했다는 뜻은 아니다.
- **초록**: 초록만 읽었다.
- **서지**: 제목, 저자, 출판 정보만 확인했다.
- **2차**: 다른 문헌이 전하는 내용으로만 확인했다.
- **못 봄**: 접근하지 못했다.

## 먼저 볼 것

1. **고칠 곳은 하나다.** 바탕 글 §17의 "2024년 Higher Social Choice"는 2025년 1월 24일에 출판되었다. 보존본은 고치지 않으므로 여기에만 적는다.
2. **"원문 재대조 전" 표시를 뗄 수 있는 곳이 있다.** 바탕 글 §16의 로르샤흐 수치, §17의 ALEKS 수치, [000](notes/000-minimal-axioms.md) 표의 지식공간 행은 원문과 맞다. 뗄지는 오후가 정한다.
3. **바탕 글의 보존본은 공개판보다 옛 판이다**(1절).
4. **바탕 글 §5가 인과 상태와 다른 점으로 든 "개입까지 포함한다"에는 선행 연구가 있다**(2절). 새로움을 주장하려면 그 문헌들과 견주어야 한다.
5. 원문을 보지 못한 문헌은 5절에 모았다.

## 1. 바탕 글의 판본과 계산

바탕 글은 수리취향학 0.1이다. 저장소의 [보존본](archive/wiki/mathematical-theory-of-taste.md)은 2026-12-15 판이고, [공개판](https://belorin.github.io/notes/mathematical-theory-of-taste/)은 2026-12-21에 고쳐졌다. 문장 단위로 비교했다.

- 공개판에만 있는 것: §20.1~20.3(내용은 [근본 미해결 문제](FUNDAMENTAL_PROBLEMS.md)에 있다), §17의 「다음엔 어디로?」 문단, 「취향의 길」로 가는 문장, 그림 설명.
- 보존본에만 있는 문장은 없다.
- FOUNDATIONS, 어댑터, 스타일 대수는 그림 설명과 목차 말고는 차이가 없다.

글에 적힌 계산은 모두 다시 해서 맞음을 확인했다. §3~§5와 §9는 [base_text.py](queue/checks/base_text.py)로 되풀이할 수 있다.

| 절 | 다시 계산한 것 |
|---|---|
| §3 | 계량 [[2,1],[1,2]], 두 방향의 길이 6ε²와 2ε², 곡률 −1/(1+u²+v²)²(계량만으로 따로 계산) |
| §4 | T_A(s₁) = (1,2), T_A(s₂) = (−1,0), 순서에 따른 도착 |
| §5 | 계량 g₁ = [[2,1],[1,1]]과 행렬식 1 |
| §9 | 깊이 6 이내의 도달 상태 68개와 117개, 68개가 모두 남음 |
| §15 | 유효 표본 수 N/[1+(N−1)ρ]. ρ > 0이면 N이 아무리 커도 1/ρ을 넘지 못한다 |

§13의 유수 정리, 피카르의 대정리, blow-up, 히로나카의 정리는 표준 사실로 읽었고 서술이 맞다. 원전은 보지 않았다.

## 2. 바탕 글이 든 문헌

| 절 | 문헌 | 확인 | 결과 |
|---|---|---|---|
| 5 | 인과 상태. [Shalizi·Crutchfield 2001](https://arxiv.org/abs/cond-mat/9907176) | 본문 | "미래를 예측하는 데 충분한 상태"라는 설명과 맞다(정의 5) |
| 5 | 개입까지 포함한 판본. [Barnett·Crutchfield 2015](https://arxiv.org/abs/1412.2690), [Littman·Sutton·Singh 2001](https://proceedings.neurips.cc/paper_files/paper/2001/file/1e4d36177d71bbb3558e43af9577d70e-Paper.pdf) | 본문 | 바탕 글에는 없는 문헌이다. 바탕 글이 인과 상태와 다른 점으로 든 "개입까지 포함한다"에는 선행 연구가 있다. 앞의 것은 입력이 있는 과정의 인과 동치를(식 9), 뒤의 것은 '이런 행동을 하면 무엇을 보게 되는가'로 상태를 적는 방법을 다룬다 |
| 13 | Wheels. [Carlström 2004](https://doi.org/10.1017/S0960129503004110) | 초록 | 맞다 |
| 13 | Common Meadow. [Bergstra·Ponse](https://arxiv.org/abs/1406.6878) | 초록 | 맞다. 0으로 나누면 오류 값이 생기고 모든 연산에 그대로 번진다. 바탕 글에는 출처가 없다 |
| 13 | 들뢰즈, 『차이와 반복』 | 2차 | 해설 하나와 모순되지 않는다([해설](https://piratesandrevolutionaries.blogspot.com/2015/08/somers-hall-42-deleuzes-difference-and.html)). 원문은 못 봤다 |
| 15 | 뉴런 일부를 재초기화하는 지속학습. [Dohare 외 2024](https://doi.org/10.1038/s41586-024-07711-7), [예비판](https://arxiv.org/abs/2306.13812) | 초록 | 바탕 글에는 출처가 없다. 서술과 맞는다 |
| 15 | 생성 데이터 재학습의 모델 붕괴. [Shumailov 외 2024](https://doi.org/10.1038/s41586-024-07566-y) | 초록 | 위와 같음 |
| 15 | 선호 정렬에서 소수 선호의 소실. [Chakraborty 외 2024](https://arxiv.org/abs/2402.08925) | 초록 | 위와 같음. 이 주제의 한 예다 |
| 15 | Sakana AI의 [Evolutionary Model Merge](https://sakana.ai/evolutionary-model-merge/), [CycleQD](https://sakana.ai/cycleqd/), [M2N2](https://sakana.ai/m2n2/), [Trinity](https://sakana.ai/trinity/), [Fugu](https://sakana.ai/fugu-beta/) | 본문(소개글) | "모델 교배, 전문화 개체군, 학습 데이터 경쟁, 이종 모델 협업"이라는 구분과 맞다 |
| 16 | 헤르만 로르샤흐의 생애. [전기 논문 2020](https://pmc.ncbi.nlm.nih.gov/articles/PMC7077865/) | 본문 | 맞다. 책을 낸 이듬해인 1922년에 37세로 사망했다. 바탕 글에는 출처가 없다 |
| 16 | [Human Shadows in Machine Minds 2026](https://mental.jmir.org/2026/1/e88186/) | 본문 | 수치가 모두 맞다. 전체 형태 반응 86.7%, 90%, 20%(각각 응답 15, 10, 20개), 인간 운동 반응 46.7%, 30%, 5%. 표준 질문만으로 끝까지 답한 것은 GPT-4o뿐이다. 모델마다 검사는 한 번이다. Claude의 집계는 세 모델 가운데 둘에서 틀렸다 |
| 16 | [GenPT 2026](https://aclanthology.org/2026.acl-long.1901/) | 초록 | 맞다. 바탕 글이 함께 든 실험 코드 저장소는 열어 보지 않았다 |
| 16 | [AI Picbreeder 2026](https://pub.sakana.ai/picbreeder-vlm/) | 본문 | 맞다. "작은 의미적 도약"은 사람보다 작다는 관찰이며, 계보를 견준 대목에 있다 |
| 16 | "행동 지문 연구" | 초록 | 바탕 글에는 출처가 없다. 설명과 맞는 연구가 있다. [One Token Is Enough 2026](https://arxiv.org/abs/2607.10252)은 "1부터 100 사이의 무작위 수를 말하라" 같은 물음에 대한 답의 분포로 모델을 구별한다. 계열을 맞힌 비율은 59.5%이고, 우연이면 18.4%다. 바탕 글이 이 논문을 가리켰는지는 모른다 |
| 17 | 지식공간의 출발. [Doignon·Falmagne 1985](https://doi.org/10.1016/S0020-7373(85)80031-6), [Learning Spaces 2011](https://doi.org/10.1007/978-3-642-01039-2) | 서지 | 연도가 맞다 |
| 17 | [Knowledge Spaces and Learning Spaces](https://arxiv.org/abs/1511.06757) | 본문 | 맞다. 학습공간과 안티매트로이드가 같음(정리 7), 두 경계가 상태를 하나로 정함(정리 21) |
| 17 | [Dimensions of Knowledge Structures 2025](https://doi.org/10.1016/j.jmp.2024.102898) | 서지 | 같은 주제의 [발표 초록](https://mathpsych.org/presentation/1148)까지 읽었고 설명과 맞는다 |
| 17 | [Learning, Forgetting, and the Correlation of Knowledge 2022](https://doi.org/10.1016/j.jmp.2022.102674) | 본문([예비판](https://jmatayoshi.github.io/publications/JMP2022_knowledge_correlation_preprint.pdf)) | 맞다. 학습 일관성과 짝이 되는 '망각 일관성'을 정의한다(정의 2.1). 바탕 글이 말한 "지식이 늘어날수록 기존 감수성이 사라질 수 있다"를 견줄 자리다 |
| 17 | [Atomic Representation 2026](https://doi.org/10.1371/journal.pone.0346061), [Game Log Data 2026](https://doi.org/10.3390/computers15110826) | 초록 | 맞다 |
| 17 | [ALEKS 소개](https://www.aleks.com/about_aleks/knowledge_space_theory) | 본문(소개글) | 맞다. 지식공간이론에 바탕을 둔 적응형 평가라고 스스로 소개한다. 만든 회사의 글이므로 효과의 근거는 아니다 |
| 17 | ALEKS 메타분석. [Sun 외 2021](https://doi.org/10.1080/19477503.2021.1926194) | 초록 | 맞다. 전체 g = 0.05(95% 구간 −0.01~0.20), 수업 보충일 때 g = 0.43(0.02~0.83). 연구 33편, 9,238명. 전체 효과의 구간은 0을 품는다 |
| 17 | [Computing Aesthetic Taste 2026](https://doi.org/10.1016/j.copsyc.2026.102429), [How We Learn Aesthetic Values 2020](https://doi.org/10.3389/fnhum.2020.00345), [Aesthetic Judgements over Time 2023](https://pmc.ncbi.nlm.nih.gov/articles/PMC10725758/) | 초록 | 맞다 |
| 17 | [Aesthetic Preference for Art 2021](https://doi.org/10.1038/s41562-021-01124-6), [Beauty Is in the Eye of Your Cohort 2025](https://doi.org/10.1016/j.cognition.2024.106036), [Ambiguity under Growing Awareness 2022](https://doi.org/10.1016/j.jet.2021.105256) | 서지 | 서지가 맞다 |
| 17 | [Chichilnisky·Heal](https://mpra.ub.uni-muenchen.de/8495/)(1979년 원고) | 본문 일부 | 맞다. 연속이고 사람을 가리지 않으며 만장일치를 지키는 통합 규칙이 몇 명에게든 있다 ⇔ 선호 공간이 한 점으로 줄어든다(공간에 조건이 붙는다). 아래 문헌은 같은 결과를 Eckmann이 1954년에 먼저 얻었다고 적는다 |
| 17 | [Higher Social Choice](https://doi.org/10.1007/s00009-024-02792-0) | 본문 | 내용은 맞고 **연도는 2025년**이다. 전체를 통합하지 못할 때 국소 규칙이 최소 몇 개 필요한지를 다룬다 |
| 17(공개판) | [Where To Next? 2021](https://doi.org/10.1145/3442381.3450028) | 본문([저자 공개본](https://fraspass.github.io/files/papers/SannaPassino_WhereToNext.pdf)) | 맞다. 상태는 장르별 청취 비중이고 전이행렬은 모든 사용자에게 공통이라고 가정한다. 「취향의 길」이 인용한 징검돌(인디트로니카와 네오사이키델릭 사이)도 표 3과 맞다 |
| 18 | [M2F](https://arxiv.org/abs/2602.17016), [MathCoPilot](https://arxiv.org/abs/2607.14582) | 초록 | 맞다 |
| 18 | [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/), [Mathlib](https://mathlib.org/) | 본문(첫 화면) | 맞다. 배우는 책과 수학 라이브러리다 |

## 3. 노트 000과 008이 든 문헌

| 곳 | 문헌 | 확인 | 결과 |
|---|---|---|---|
| [000](notes/000-minimal-axioms.md) 표의 지식공간 행 | [Doignon·Falmagne](https://arxiv.org/abs/1511.06757) 정리 7과 8 | 본문 | 맞다. 단, 작품이 유한하고 공집합의 폐포가 비어 있을 때다(비어 있지 않으면 그 원소들을 빼고 본다) |
| [008](notes/008-creation-discrimination.md) | Boden의 세 가지 창의성. [Boden 2009](https://doi.org/10.1609/aimag.v30i3.2254) | 초록 | 맞다. 조합적, 탐색적, 변혁적의 셋으로 나눈다 |
| 008 | [Wiggins 2006](https://doi.org/10.1016/j.knosys.2006.04.009) | 서지, 2차 | 서지가 맞다. Boden의 구분을 형식화했다는 설명은 다른 문헌들로 확인했다 |
| 008 | [Taylor 2019](https://doi.org/10.1162/artl_a_00290), [Goldstone 1998](https://doi.org/10.1146/annurev.psych.49.1.585) | 초록 | 맞다 |
| 008 | [Angluin 1980](https://doi.org/10.1145/800141.804655) | 초록 | 맞다 |

## 4. 대기열 원고가 기댄 문헌

| 원고 | 문헌 | 확인 | 쓴 곳 |
|---|---|---|---|
| [장벽](queue/claude-barriers.md) | [Klop, Term Rewriting Systems](https://www.cs.tau.ac.il/~nachum/papers/klop.pdf) | 본문 | 합류와 Church–Rosser 성질(명제 1.0.2), Newman의 보조정리(정리 1.0.7), Hindley의 반례(그림 1.3) |
| 장벽 | [Grädel, 강의록 2장](https://www.logic.rwth-aachen.de/files/LS-WS15/chapter2.pdf) | 본문 | 그래프 위 게임의 attractor와 trap |
| 장벽 | [Fisac 외](https://arxiv.org/abs/1705.01292) | 본문 일부 | discriminating kernel(정의 3) |
| 장벽 | [Ramadge·Wonham 1989](https://cs.uwaterloo.ca/~bbonakda/teaching/ECE725/papers/DCS.pdf) | 본문 | 막을 수 없는 사건 |
| 장벽 | [Dean·Rich·Recht](https://arxiv.org/abs/1912.10068) | 본문 일부 | 추천 시스템의 도달 가능성 |
| [한 생애](queue/claude-one-life.md) | [Moore 1956](https://www.cs.cmu.edu/~cdm/resources/Moore1956-gedanken-experiments.pdf) | 본문 | 처음은 모를 수 있다(정리 1), 지금은 안다(정리 8), 기계 A |
| 한 생애 | [van den Bos·Vaandrager](https://arxiv.org/abs/1907.11034) | 본문 일부 | 두 후보를 가르지 못한 채 합치지 않는 입력(정의 33) |
| 한 생애 | [Rivest·Schapire 1989](https://people.csail.mit.edu/rivest/pubs/RS89.pdf) | 본문 | 귀환열로 환경 배우기 |
| 한 생애 | [Černý 1964](https://dml.cz/dmlcz/126647), [Volkov의 목록](https://arxiv.org/abs/2508.15655) | 본문 | (n−1)²의 예, 추측의 현재 상태. Černý의 1964년 글에는 추측이 명시되어 있지 않다 |
| 한 생애 | [Lewis·Richardson 1966](https://www.andrewmbailey.com/dkl/Scriven_Unpredictability.pdf) | 본문 | 예측을 피하려는 사람에 관한 Scriven의 논증과 반박 |
| 한 생애 | Kuhn 1953 | 2차([Heymann 외](https://arxiv.org/abs/2104.05249)) | 미리 정해 두기와 그때그때 추첨하기의 동등 |
| 한 생애 | [van Glabbeek 1990](https://people.irisa.fr/Nicolas.Markey/PDF/Papers/concur1990-vGl.pdf) | 본문 | 상태를 복제하는 관찰자(2.8절) |
| 한 생애 | [Wilde·Mizel](https://arxiv.org/abs/1001.1777) | 본문 일부 | 측정이 대상을 건드렸는지의 문제 |
| 한 생애 | [Hoeffler·Ariely 1999](https://people.duke.edu/~dandan/webfiles/PapersPI/Constructing%20Stable%20Preferences.pdf) | 본문 | 구성된 선호 논쟁(137쪽) |
| [차원](queue/claude-dimension.md) | [Bondy 1972](https://doi.org/10.1016/0095-8956(72)90025-1) | 2차([Foucaud·Naserasr·Parreau](https://arxiv.org/abs/1010.2985)) | 군더더기 없는 묶음의 위쪽 한계 |
| 차원 | [지식 구조의 차원, 발표 초록](https://mathpsych.org/presentation/1148) | 초록 | 지식공간 이론의 차원 |

원고에 쓰지는 않았지만 다음에 볼 만한 것도 적어 둔다(모두 초록까지만 읽음). 말해 버린 예측에 관해서는 예측이 대상을 바꾸는 기계학습을 다룬 [Perdomo 외 2020](https://arxiv.org/abs/2002.06673), 규칙이 알려진 사람에 관해서는 상대를 미리 돌려 볼 수 있는 게임을 다룬 [Kovařík 외 2023](https://arxiv.org/abs/2305.11261)이 있다.

## 5. 원문을 보지 못한 것

| 문헌 | 사정 |
|---|---|
| Church·Rosser 1936, Newman 1942, Huet 1980 | 접근하지 못함. Klop의 진술로 확인했다(Huet는 초록까지 읽음) |
| Kuhn 1953, Bondy 1972 | 접근하지 못함. 위의 2차 문헌으로 확인했다 |
| Lee·Yannakakis 1994 | 초록까지만 읽음. 정의는 van den Bos·Vaandrager로 확인했다 |
| Scriven의 원래 논문 | 찾아보지 않음. Lewis·Richardson의 요약으로 읽었다 |
| Wiggins 2006, 들뢰즈 『차이와 반복』 | 접근하지 못함 |
| 뒤집음과 묶음의 크기, 나무와의 대응([차원 원고](queue/claude-dimension.md) 정리 2) | 같은 진술을 적은 문헌을 찾지 못했다. 찾지 못했다는 것이 새롭다는 뜻은 아니다 |
