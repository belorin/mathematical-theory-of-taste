import Taste.Reachability

/-! # 장벽 정리 — 될 수 없음, 만날 수 없음, 만들 수 없음

대기열 원고 `queue/claude-barriers.md`의 형식 증명이다. 채택된 결과가 아니다.
모두 정의한 모형 안의 수학적 사실이며 인간에 대한 주장이 아니다.
-/

namespace TasteQueue

/-! ## 1. 도달 -/

/-- `r s t`는 어떤 경험 하나가 상태 `s`를 `t`로 옮긴다는 뜻이다.
`Path r s t`는 그런 변화를 유한 번(0번 포함) 거쳐 `s`에서 `t`에 이른다는 뜻이다. -/
inductive Path {S : Type} (r : S → S → Prop) : S → S → Prop
  | refl (s : S) : Path r s s
  | step {s t u : S} : r s t → Path r t u → Path r s u

namespace Path

variable {S : Type} {r : S → S → Prop}

theorem single {s t : S} (h : r s t) : Path r s t := .step h (.refl t)

theorem trans {s t u : S} (h₁ : Path r s t) (h₂ : Path r t u) : Path r s u := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

end Path

/-- 닫힌 영역: 안에 있으면 어떤 변화로도 밖으로 나가지 않는다. -/
def Closed {S : Type} (r : S → S → Prop) (X : S → Prop) : Prop :=
  ∀ s t, X s → r s t → X t

theorem Closed.path {S : Type} {r : S → S → Prop} {X : S → Prop} (hX : Closed r X)
    {s t : S} (h : Path r s t) (hs : X s) : X t := by
  induction h with
  | refl => exact hs
  | step h _ ih => exact ih (hX _ _ hs h)

theorem closed_reach {S : Type} (r : S → S → Prop) (p : S) : Closed r (Path r p) :=
  fun _ _ hs h => hs.trans (.single h)

/-- **도달의 장벽.** 갈 수 없다는 사실은 언제나, 나를 가두는 닫힌 영역 하나로 증명된다. -/
theorem unreachable_iff_closed_barrier {S : Type} (r : S → S → Prop) (p q : S) :
    ¬ Path r p q ↔ ∃ X : S → Prop, X p ∧ ¬ X q ∧ Closed r X := by
  constructor
  · intro h
    exact ⟨Path r p, .refl p, h, closed_reach r p⟩
  · rintro ⟨X, hp, hq, hX⟩ h
    exact hq (hX.path h hp)

/-- 도달 기준을 바꾸어도 같다. `Q`는 "상태가 q와 같다", "q와 똑같이 반응한다",
"q와 같은 것들을 구별한다", "q와 같은 것을 좋아한다" 가운데 무엇이어도 된다. -/
theorem unattainable_iff_closed_barrier {S : Type} (r : S → S → Prop) (p : S) (Q : S → Prop) :
    (¬ ∃ q, Q q ∧ Path r p q) ↔ ∃ X : S → Prop, X p ∧ (∀ s, X s → ¬ Q s) ∧ Closed r X := by
  constructor
  · intro h
    exact ⟨Path r p, .refl p, fun s hs hq => h ⟨s, hq, hs⟩, closed_reach r p⟩
  · rintro ⟨X, hp, hd, hX⟩ ⟨q, hq, h⟩
    exact hd q (hX.path h hp) hq

/-- 완전 도달 `R`. -/
def FullyReachable {S : Type} (r : S → S → Prop) : Prop := ∀ p q, Path r p q

theorem fullyReachable_iff {S : Type} (r : S → S → Prop) :
    FullyReachable r ↔ ∀ X : S → Prop, Closed r X → (∃ p, X p) → ∀ q, X q := by
  constructor
  · rintro h X hX ⟨p, hp⟩ q
    exact hX.path (h p q) hp
  · intro h p q
    exact h (Path r p) (closed_reach r p) ⟨p, .refl p⟩ q

/-- 001의 `Reaches`는 이 파일의 `Path`와 같다. -/
theorem reaches_iff_path {S E : Type} (step : E → S → S) (p q : S) :
    Taste.Reaches step p q ↔ Path (fun s t => ∃ e, step e s = t) p q := by
  constructor
  · rintro ⟨xs, h⟩
    induction xs generalizing p with
    | nil => cases h; exact .refl _
    | cons e es ih => exact .step ⟨e, rfl⟩ (ih (step e p) h)
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | step h _ ih =>
      obtain ⟨e, rfl⟩ := h
      obtain ⟨xs, hx⟩ := ih
      exact ⟨e :: xs, hx⟩

/-! ## 2. 만남과 불변량 -/

/-- 두 상태가 각자의 경로로 같은 상태에 이를 수 있다. -/
def Meet {S : Type} (r : S → S → Prop) (p q : S) : Prop :=
  ∃ z, Path r p z ∧ Path r q z

/-- **만남의 장벽.** 만날 수 없다는 사실은 언제나, 서로 겹치지 않는 닫힌 영역 둘로 증명된다. -/
theorem cannot_meet_iff_disjoint_barriers {S : Type} (r : S → S → Prop) (p q : S) :
    ¬ Meet r p q ↔ ∃ X Y : S → Prop,
      X p ∧ Y q ∧ Closed r X ∧ Closed r Y ∧ ∀ s, ¬ (X s ∧ Y s) := by
  constructor
  · intro h
    exact ⟨Path r p, Path r q, .refl p, .refl q, closed_reach r p, closed_reach r q,
      fun s hs => h ⟨s, hs.1, hs.2⟩⟩
  · rintro ⟨X, Y, hp, hq, hX, hY, hd⟩ ⟨z, hpz, hqz⟩
    exact hd z ⟨hX.path hpz hp, hY.path hqz hq⟩

/-- 불변량: 어떤 변화에서도 값이 그대로인 양(001과 같은 뜻). -/
def Invariant {S V : Type} (r : S → S → Prop) (I : S → V) : Prop :=
  ∀ s t, r s t → I s = I t

/-- 방향을 무시하고 변화를 이어 붙인 길. -/
inductive Zigzag {S : Type} (r : S → S → Prop) : S → S → Prop
  | refl (s : S) : Zigzag r s s
  | fwd {s t u : S} : r s t → Zigzag r t u → Zigzag r s u
  | bwd {s t u : S} : r t s → Zigzag r t u → Zigzag r s u

namespace Zigzag

variable {S : Type} {r : S → S → Prop}

theorem trans {s t u : S} (h₁ : Zigzag r s t) (h₂ : Zigzag r t u) : Zigzag r s u := by
  induction h₁ with
  | refl => exact h₂
  | fwd h _ ih => exact .fwd h (ih h₂)
  | bwd h _ ih => exact .bwd h (ih h₂)

theorem symm {s t : S} (h : Zigzag r s t) : Zigzag r t s := by
  induction h with
  | refl => exact .refl _
  | fwd h _ ih => exact ih.trans (.bwd h (.refl _))
  | bwd h _ ih => exact ih.trans (.fwd h (.refl _))

theorem of_path {s t : S} (h : Path r s t) : Zigzag r s t := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .fwd h ih

end Zigzag

theorem Invariant.zigzag {S V : Type} {r : S → S → Prop} {I : S → V} (hI : Invariant r I)
    {s t : S} (h : Zigzag r s t) : I s = I t := by
  induction h with
  | refl => rfl
  | fwd h _ ih => exact (hI _ _ h).trans ih
  | bwd h _ ih => exact (hI _ _ h).symm.trans ih

/-- 모든 불변량이 두 상태를 같게 본다. -/
def SameInvariants {S : Type} (r : S → S → Prop) (p q : S) : Prop :=
  ∀ (V : Type) (I : S → V), Invariant r I → I p = I q

/-- 모든 불변량의 값이 같다는 것은 지그재그로 이어진다는 것과 정확히 같다. -/
theorem sameInvariants_iff_zigzag {S : Type} (r : S → S → Prop) (p q : S) :
    SameInvariants r p q ↔ Zigzag r p q := by
  constructor
  · intro h
    have hI : Invariant r (fun s => Zigzag r p s) := fun s t hst =>
      propext ⟨fun hs => hs.trans (.fwd hst (.refl _)), fun ht => ht.trans (.bwd hst (.refl _))⟩
    have := h Prop _ hI
    exact this.mp (.refl p)
  · intro h V I hI
    exact hI.zigzag h

/-- 합류: 한 상태에서 갈라진 두 길은 언제든 다시 만날 수 있다. -/
def Confluent {S : Type} (r : S → S → Prop) : Prop :=
  ∀ s p q, Path r s p → Path r s q → Meet r p q

theorem Meet.symm {S : Type} {r : S → S → Prop} {p q : S} (h : Meet r p q) : Meet r q p := by
  obtain ⟨z, h₁, h₂⟩ := h; exact ⟨z, h₂, h₁⟩

theorem Confluent.meet_of_zigzag {S : Type} {r : S → S → Prop} (hc : Confluent r)
    {p q : S} (h : Zigzag r p q) : Meet r p q := by
  induction h with
  | refl => exact ⟨_, .refl _, .refl _⟩
  | fwd h _ ih =>
    obtain ⟨z, h₁, h₂⟩ := ih
    exact ⟨z, .step h h₁, h₂⟩
  | bwd h _ ih =>
    obtain ⟨z, h₁, h₂⟩ := ih
    obtain ⟨z', h₃, h₄⟩ := hc _ _ _ (.single h) h₁
    exact ⟨z', h₃, h₂.trans h₄⟩

theorem Meet.zigzag {S : Type} {r : S → S → Prop} {p q : S} (h : Meet r p q) :
    Zigzag r p q := by
  obtain ⟨z, h₁, h₂⟩ := h
  exact (Zigzag.of_path h₁).trans (Zigzag.of_path h₂).symm

/-- 001-B는 경험을 관계로 바꾸어도(경쟁 공리 1′) 그대로 성립한다. -/
theorem no_meeting_of_invariant {S V : Type} {r : S → S → Prop} {I : S → V}
    (hI : Invariant r I) {p q : S} (h : I p ≠ I q) : ¬ Meet r p q :=
  fun hm => h (hI.zigzag hm.zigzag)

/-- **003의 답.** 불변량만으로 만남을 완전히 판정할 수 있는 세계는 정확히 합류하는 세계다. -/
theorem invariants_decide_meeting_iff_confluent {S : Type} (r : S → S → Prop) :
    (∀ p q, SameInvariants r p q → Meet r p q) ↔ Confluent r := by
  constructor
  · intro h s p q hp hq
    apply h
    rw [sameInvariants_iff_zigzag]
    exact (Zigzag.of_path hp).symm.trans (Zigzag.of_path hq)
  · intro hc p q h
    exact hc.meet_of_zigzag ((sameInvariants_iff_zigzag r p q).mp h)

/-- 불변량만으로 도달까지 완전히 판정할 수 있는 세계는, 모든 변화가 되돌아올 수 있는 세계다. -/
theorem invariants_decide_reach_iff_returnable {S : Type} (r : S → S → Prop) :
    (∀ p q, SameInvariants r p q → Path r p q) ↔ ∀ s t, r s t → Path r t s := by
  constructor
  · intro h s t hst
    apply h
    rw [sameInvariants_iff_zigzag]
    exact .bwd hst (.refl _)
  · intro h p q hpq
    have hz := (sameInvariants_iff_zigzag r p q).mp hpq
    induction hz with
    | refl => exact .refl _
    | fwd hst hz ih =>
      exact .step hst (ih ((sameInvariants_iff_zigzag r _ _).mpr hz))
    | bwd hts hz ih =>
      exact (h _ _ hts).trans (ih ((sameInvariants_iff_zigzag r _ _).mpr hz))

/-- 만남이 추이적인 세계도 정확히 합류하는 세계다. -/
theorem meet_transitive_iff_confluent {S : Type} (r : S → S → Prop) :
    (∀ a b c, Meet r a b → Meet r b c → Meet r a c) ↔ Confluent r := by
  constructor
  · intro h s p q hp hq
    exact h p s q ⟨p, .refl _, hp⟩ ⟨q, hq, .refl _⟩
  · intro hc a b c hab hbc
    exact hc.meet_of_zigzag (hab.zigzag.trans hbc.zigzag)

/-- 충분조건 1: 모든 경험이 늘 가능하고 순서가 상관없으면 합류한다. -/
theorem confluent_of_commuting {S E : Type} (step : E → S → S)
    (h : ∀ a b s, step a (step b s) = step b (step a s)) :
    Confluent (fun s t => ∃ e, step e s = t) := by
  -- 한 걸음 대 여러 걸음을 먼저 맞춘다.
  have strip : ∀ (e : E) {s q : S}, Path (fun s t => ∃ e, step e s = t) s q →
      Path (fun s t => ∃ e, step e s = t) (step e s) (step e q) := by
    intro e s q hq
    induction hq with
    | refl => exact .refl _
    | step h₁ _ ih =>
      obtain ⟨e', rfl⟩ := h₁
      exact .step ⟨e', h e' e _⟩ ih
  intro s p q hp
  induction hp generalizing q with
  | refl => intro hq; exact ⟨q, hq, .refl _⟩
  | step h₁ _ ih =>
    obtain ⟨e, rfl⟩ := h₁
    intro hq
    obtain ⟨z, h₂, h₃⟩ := ih (step e q) (strip e hq)
    exact ⟨z, h₂, .step ⟨e, rfl⟩ h₃⟩

/-- 충분조건 2: 어떤 변화든 되돌아올 길이 있으면 합류한다. -/
theorem confluent_of_returnable {S : Type} (r : S → S → Prop)
    (h : ∀ s t, Path r s t → Path r t s) : Confluent r :=
  fun s _ q hp hq => ⟨q, (h s _ hp).trans hq, .refl q⟩

/-- 충분조건 3: 갈 곳이 하나뿐이면(경험이 한 가지인 결정론) 합류한다. -/
theorem confluent_of_single_successor {S : Type} (r : S → S → Prop)
    (h : ∀ s t u, r s t → r s u → t = u) : Confluent r := by
  intro s p q hp
  induction hp generalizing q with
  | refl => intro hq; exact ⟨q, hq, .refl _⟩
  | step h₁ h₂ ih =>
    intro hq
    cases hq with
    | refl => exact ⟨_, .refl _, .step h₁ h₂⟩
    | step h₃ h₄ => cases h _ _ _ h₁ h₃; exact ih q h₄

/-- 상태가 둘뿐이면 언제나 합류한다. 그러므로 003의 상태 수 3은 최소다. -/
theorem confluent_of_two_states (r : Bool → Bool → Prop) : Confluent r := by
  intro s p q hp hq
  cases s <;> cases p <;> cases q <;>
    first
      | exact ⟨_, .refl _, .refl _⟩
      | exact ⟨_, hq, .refl _⟩
      | exact ⟨_, .refl _, hp⟩

/-- 003의 세계: 하나의 출발점에서 둘로 갈라지고 끝난다. -/
inductive Three
  | start | a | b
  deriving DecidableEq

inductive Fork : Three → Three → Prop
  | toA : Fork .start .a
  | toB : Fork .start .b

/-- 003에서 모든 불변량은 A와 B를 같게 보지만, 둘은 만나지 못한다. -/
theorem fork_same_invariants_but_no_meeting :
    SameInvariants Fork .a .b ∧ ¬ Meet Fork .a .b := by
  constructor
  · rw [sameInvariants_iff_zigzag]
    exact .bwd .toA (.fwd .toB (.refl _))
  · rw [cannot_meet_iff_disjoint_barriers]
    refine ⟨(· = .a), (· = .b), rfl, rfl, ?_, ?_, ?_⟩
    · intro s t hs h; subst hs; cases h
    · intro s t hs h; subst hs; cases h
    · rintro s ⟨h₁, h₂⟩; subst h₁; cases h₂

/-- 한 걸음 갈라진 것은 다시 만난다(국소 합류). -/
def LocallyConfluent {S : Type} (r : S → S → Prop) : Prop :=
  ∀ s p q, r s p → r s q → Meet r p q

/-- Newman의 보조정리(표준): 끝없이 떠도는 길이 없으면, 한 걸음 갈라진 것을 언제나
수습할 수 있다는 것만으로 합류한다. -/
theorem newman {S : Type} (r : S → S → Prop) (hend : WellFounded fun t s => r s t)
    (hl : LocallyConfluent r) : Confluent r := by
  intro s
  induction s using hend.induction with
  | _ s ih =>
    intro p q hp hq
    cases hp with
    | refl => exact ⟨q, hq, .refl q⟩
    | step h₁ hp =>
      cases hq with
      | refl => exact ⟨p, .refl p, .step h₁ hp⟩
      | step h₂ hq =>
        obtain ⟨z, h₃, h₄⟩ := hl _ _ _ h₁ h₂
        obtain ⟨u, h₅, h₆⟩ := ih _ h₁ _ _ hp h₃
        obtain ⟨v, h₇, h₈⟩ := ih _ h₂ _ _ (h₄.trans h₆) hq
        exact ⟨v, h₅.trans h₇, h₈⟩

inductive Four
  | a | b | c | d
  deriving DecidableEq

/-- a ← b ⇄ c → d. 문헌에서 Hindley의 반례로 알려진 모양이다. -/
inductive Detour : Four → Four → Prop
  | ba : Detour .b .a
  | bc : Detour .b .c
  | cb : Detour .c .b
  | cd : Detour .c .d

/-- 한 걸음씩은 언제든 수습되는데도, 전체로는 영영 갈라질 수 있다. -/
theorem locally_confluent_not_confluent :
    LocallyConfluent Detour ∧ ¬ Confluent Detour := by
  constructor
  · intro s p q hp hq
    cases hp <;> cases hq
    · exact ⟨_, .refl _, .refl _⟩
    · exact ⟨.a, .refl _, .step .cb (.single .ba)⟩
    · exact ⟨.a, .step .cb (.single .ba), .refl _⟩
    · exact ⟨_, .refl _, .refl _⟩
    · exact ⟨_, .refl _, .refl _⟩
    · exact ⟨.d, .step .bc (.single .cd), .refl _⟩
    · exact ⟨.d, .refl _, .step .bc (.single .cd)⟩
    · exact ⟨_, .refl _, .refl _⟩
  · intro h
    have hm : Meet Detour .a .d := h .b .a .d (.single .ba) (.step .bc (.single .cd))
    refine (cannot_meet_iff_disjoint_barriers Detour .a .d).mpr
      ⟨(· = .a), (· = .d), rfl, rfl, ?_, ?_, ?_⟩ hm
    · intro s t hs h; subst hs; cases h
    · intro s t hs h; subst hs; cases h
    · rintro s ⟨h₁, h₂⟩; subst h₁; cases h₂

end TasteQueue
