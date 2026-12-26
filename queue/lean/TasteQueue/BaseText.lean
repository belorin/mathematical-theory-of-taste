import TasteQueue.OneLife

/-! # 바탕 글의 A·B 세계와 작품 C의 등장

바탕 글은 「수리취향학 0.1」(`archive/wiki/mathematical-theory-of-taste.md`)이다.
그 글 §4의 세계에 장벽 정리를 대 보고, §9가 예고한 "C의 등장" 세 경우에 답한다.
대기열 원고 `queue/claude-barriers.md` 1절과 8절의 형식 증명이며 채택된 결과가 아니다.
-/

namespace TasteQueue

/-! ## 완전 도달을 막는 것은 둘뿐이다 -/

/-- 분리: 서로 오가지 못하는 두 쪽으로 나뉜다. -/
def Separated {S : Type} (r : S → S → Prop) : Prop :=
  ∃ X : S → Prop, Closed r X ∧ Closed r (fun s => ¬ X s) ∧ (∃ s, X s) ∧ ∃ s, ¬ X s

/-- 비가역: 되돌아올 수 없는 변화가 있다. -/
def Irreversible {S : Type} (r : S → S → Prop) : Prop :=
  ∃ s t, r s t ∧ ¬ Path r t s

/-- 비가역은 들어갈 수는 있고 나올 수는 없는 영역이 있다는 것과 같다. -/
theorem irreversible_iff_oneway_region {S : Type} (r : S → S → Prop) :
    Irreversible r ↔ ∃ X : S → Prop, Closed r X ∧ ¬ Closed r (fun s => ¬ X s) := by
  constructor
  · rintro ⟨s, t, hst, hn⟩
    exact ⟨Path r t, closed_reach r t, fun h => h s t hn hst (.refl t)⟩
  · rintro ⟨X, hX, hn⟩
    apply Classical.byContradiction
    intro hno
    apply hn
    intro s t hs hst ht
    have back : Path r t s := Classical.byContradiction fun h => hno ⟨s, t, hst, h⟩
    exact hs (hX.path back ht)

/-- 완전 도달 `R`은 분리도 비가역도 없다는 것과 같다. -/
theorem fullyReachable_iff_neither {S : Type} (r : S → S → Prop) :
    FullyReachable r ↔ ¬ Separated r ∧ ¬ Irreversible r := by
  constructor
  · intro h
    constructor
    · rintro ⟨X, hX, _, ⟨p, hp⟩, q, hq⟩
      exact hq (hX.path (h p q) hp)
    · rintro ⟨s, t, _, hn⟩
      exact hn (h t s)
  · rintro ⟨hsep, hirr⟩ p q
    apply Classical.byContradiction
    intro hn
    refine hsep ⟨Path r p, closed_reach r p, ?_, ⟨p, .refl p⟩, q, hn⟩
    intro s t hs hst ht
    have back : Path r t s := Classical.byContradiction fun h => hirr ⟨s, t, hst, h⟩
    exact hs (ht.trans back)

/-- 003의 세계는 비가역이지만 분리되어 있지는 않다. -/
theorem fork_irreversible_not_separated : Irreversible Fork ∧ ¬ Separated Fork := by
  constructor
  · refine ⟨.start, .a, .toA, fun h => ?_⟩
    cases h with
    | step h _ => cases h
  · rintro ⟨X, hX, hX', ⟨p, hp⟩, q, hq⟩
    have side : ∀ s, X s ↔ X .start := by
      intro s
      cases s with
      | start => exact Iff.rfl
      | a => exact ⟨fun h => Classical.byContradiction fun h' => hX' _ _ h' .toA h, fun h => hX _ _ h .toA⟩
      | b => exact ⟨fun h => Classical.byContradiction fun h' => hX' _ _ h' .toB h, fun h => hX _ _ h .toB⟩
    exact hq ((side q).mpr ((side p).mp hp))

/-! ## 새 작품: 옛 규칙은 그대로 두고 길만 더할 때 -/

/-- 옛 변화 `r`에 새 작품이 일으키는 변화 `c`를 더한 세계. -/
def Adds {S : Type} (r c : S → S → Prop) : S → S → Prop := fun s t => r s t ∨ c s t

theorem Path.mono {S : Type} {r r' : S → S → Prop} (h : ∀ s t, r s t → r' s t) {s t : S}
    (p : Path r s t) : Path r' s t := by
  induction p with
  | refl => exact .refl _
  | step h₁ _ ih => exact .step (h _ _ h₁) ih

/-- 옛 길은 모두 남는다(E001의 I-02a). -/
theorem old_paths_remain {S : Type} (r c : S → S → Prop) {p q : S} (h : Path r p q) :
    Path (Adds r c) p q :=
  h.mono fun _ _ h => .inl h

/-- **새 작품이 길을 여는 조건.** `p`를 품고 `q`를 품지 않는 옛 닫힌 영역마다,
새 작품이 그 안의 누군가를 밖으로 내보내야 한다. -/
theorem new_work_opens_iff {S : Type} (r c : S → S → Prop) (p q : S) :
    Path (Adds r c) p q ↔
      ∀ X : S → Prop, Closed r X → X p → ¬ X q → ∃ s t, X s ∧ c s t ∧ ¬ X t := by
  constructor
  · intro h X hX hp hq
    apply Classical.byContradiction
    intro hno
    have hc : Closed (Adds r c) X := by
      intro s t hs hst
      cases hst with
      | inl h => exact hX s t hs h
      | inr h => exact Classical.byContradiction fun ht => hno ⟨s, t, hs, h, ht⟩
    exact hq (hc.path h hp)
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨s, t, hs, hst, ht⟩ := h (Path (Adds r c) p)
      (fun s t hs hst => hs.trans (.single (.inl hst))) (.refl p) hn
    exact ht (hs.trans (.single (.inr hst)))

/-- **새 구별은 새 상태에서만 온다.** `D s`는 "상태 `s`가 옛 작품 둘을 다르게 느낀다"이다.
옛 길로는 얻을 수 없던 구별을 새 작품 덕분에 얻었다면, 전에 이를 수 없던 상태에 이른 것이다. -/
theorem new_distinction_needs_new_state {S : Type} (r c : S → S → Prop) (D : S → Prop) (p : S)
    (hnew : ∃ t, Path (Adds r c) p t ∧ D t) (hold : ¬ ∃ t, Path r p t ∧ D t) :
    ∃ t, Path (Adds r c) p t ∧ ¬ Path r p t := by
  obtain ⟨t, h, hD⟩ := hnew
  exact ⟨t, h, fun h' => hold ⟨t, h', hD⟩⟩

/-- 거꾸로는 아니다. 새 작품으로 전에 못 가던 상태에 이르지만, 두 상태 모두 두 작품을
이미 다르게 느끼고 있어서(좋고 싫음만 서로 반대다) 새 구별은 하나도 생기지 않는다. -/
theorem new_state_without_new_distinction :
    ∃ (r c : Bool → Bool → Prop) (look : Bool → Bool → Bool),
      ¬ Path r false true ∧ Path (Adds r c) false true ∧ ∀ s, look s false ≠ look s true := by
  refine ⟨fun _ _ => False, fun s t => s = false ∧ t = true, fun s a => s == a, ?_, ?_, by decide⟩
  · intro h
    cases h with
    | step h _ => exact h
  · exact .single (.inr ⟨rfl, rfl⟩)

/-! ## 바탕 글 §4의 A·B 세계, §9의 C -/

namespace BaseText

inductive Work
  | A | B | C
  deriving DecidableEq

/-- 상태 `(q, m)`. `q`는 지금의 선호, `m`은 기록이다. 선호는 `1/d`을 한 칸으로 잰다.
곧 실제 선호는 `q/d`이다. `d = 1`이면 정수 선호, `d = 2`이면 §9처럼 반 칸까지 있는 세계다. -/
abbrev State := Int × Int

/-- `T_A(q,m) = (q+m, m+1)`, `T_B(q,m) = (q, m-1)`, `T_C(q,m) = (q+1/d, m)`. -/
def step (d : Int) (s : State) : Work → State
  | .A => (s.1 + d * s.2, s.2 + 1)
  | .B => (s.1, s.2 - 1)
  | .C => (s.1 + 1, s.2)

/-- A와 B만 있는 세계의 변화. -/
def AB (d : Int) (s t : State) : Prop := step d s .A = t ∨ step d s .B = t

/-- C가 일으키는 변화. -/
def ByC (d : Int) (s t : State) : Prop := step d s .C = t

theorem down (d q m : Int) (n : Nat) : Path (AB d) (q, m) (q, m - n) := by
  induction n generalizing m with
  | zero => simpa using Path.refl (r := AB d) (q, m)
  | succ n ih =>
    have h := ih (m - 1)
    have e : m - 1 - (n : Int) = m - ((n + 1 : Nat) : Int) := by omega
    rw [e] at h
    exact .step (.inr rfl) h

theorem up (d m : Int) (n : Nat) : ∃ k, ∀ q, Path (AB d) (q, m) (q + d * k, m + n) := by
  induction n generalizing m with
  | zero => exact ⟨0, fun q => by simpa using Path.refl (r := AB d) (q, m)⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih (m + 1)
    refine ⟨m + k, fun q => ?_⟩
    have h := hk (q + d * m)
    have e₁ : q + d * m + d * k = q + d * (m + k) := by rw [Int.mul_add]; omega
    have e₂ : m + 1 + (n : Int) = m + ((n + 1 : Nat) : Int) := by omega
    rw [e₁, e₂] at h
    exact .step (.inl rfl) h

theorem right (d q : Int) (n : Nat) : Path (AB d) (q, 1) (q + d * n, 1) := by
  induction n generalizing q with
  | zero => simpa using Path.refl (r := AB d) (q, 1)
  | succ n ih =>
    have h := ih (q + d * 1)
    have e : q + d * 1 + d * (n : Int) = q + d * ((n + 1 : Nat) : Int) := by
      rw [show ((n + 1 : Nat) : Int) = 1 + n by omega, Int.mul_add]; omega
    rw [e] at h
    exact .step (.inl rfl) (.step (.inr rfl) h)

theorem left (d q : Int) (n : Nat) : Path (AB d) (q, -1) (q - d * n, -1) := by
  induction n generalizing q with
  | zero => simpa using Path.refl (r := AB d) (q, -1)
  | succ n ih =>
    have h := ih (q + d * -1)
    have e : q + d * -1 - d * (n : Int) = q - d * ((n + 1 : Nat) : Int) := by
      rw [show ((n + 1 : Nat) : Int) = 1 + n by omega, Int.mul_add, Int.mul_neg]; omega
    rw [e] at h
    exact .step (.inl rfl) (.step (.inr rfl) h)

/-- 기록이 1일 때는 선호를 원하는 만큼(정수로) 옮길 수 있다. -/
theorem slide (d q k : Int) : Path (AB d) (q, 1) (q + d * k, 1) := by
  by_cases hk : 0 ≤ k
  · have h := right d q k.toNat
    rwa [Int.toNat_of_nonneg hk] at h
  · have h₁ : Path (AB d) (q, 1) (q, -1) := by simpa using down d q 1 2
    have h₂ := left d q (-k - 1).toNat
    rw [Int.toNat_of_nonneg (by omega)] at h₂
    refine (h₁.trans h₂).trans ?_
    have e : q - d * (-k - 1) + d * -1 + d * 0 = q + d * k := by
      rw [Int.mul_sub, Int.mul_neg, Int.mul_neg]; omega
    rw [← e]
    exact .step (.inl rfl) (.step (.inl rfl) (.refl _))

/-- **A·B 세계의 도달.** 선호의 차이가 정수이면 언제나 이를 수 있고, 아니면 결코 이를 수 없다. -/
theorem reach_iff_whole_difference (d : Int) (s t : State) :
    Path (AB d) s t ↔ ∃ k, t.1 = s.1 + d * k := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, by simp⟩
    | @step s u t h _ ih =>
      obtain ⟨k, hk⟩ := ih
      cases h with
      | inl h => exact ⟨s.2 + k, by rw [hk, ← h, Int.mul_add]; show s.1 + d * s.2 + d * k = _; omega⟩
      | inr h => exact ⟨k, by rw [hk, ← h]; rfl⟩
  · rintro ⟨k, hk⟩
    obtain ⟨q, m⟩ := s
    obtain ⟨q', m'⟩ := t
    have hk : q' = q + d * k := hk
    subst hk
    -- 먼저 기록 1로 간다.
    have h₁ : ∃ k₁, Path (AB d) (q, m) (q + d * k₁, 1) := by
      by_cases hm : 1 ≤ m
      · refine ⟨0, ?_⟩
        have h := down d q m (m - 1).toNat
        rw [Int.toNat_of_nonneg (by omega)] at h
        simpa [show m - (m - 1) = 1 by omega] using h
      · obtain ⟨k₁, h⟩ := up d m (1 - m).toNat
        refine ⟨k₁, ?_⟩
        have h := h q
        rwa [Int.toNat_of_nonneg (by omega), show m + (1 - m) = 1 by omega] at h
    -- 기록 1에서 목표로 간다.
    have h₂ : ∃ k₂, ∀ r, Path (AB d) (r, 1) (r + d * k₂, m') := by
      by_cases hm : m' ≤ 1
      · refine ⟨0, fun r => ?_⟩
        have h := down d r 1 (1 - m').toNat
        rw [Int.toNat_of_nonneg (by omega), show 1 - (1 - m') = m' by omega] at h
        simpa using h
      · obtain ⟨k₂, h⟩ := up d 1 (m' - 1).toNat
        refine ⟨k₂, fun r => ?_⟩
        have h := h r
        rwa [Int.toNat_of_nonneg (by omega), show 1 + (m' - 1) = m' by omega] at h
    obtain ⟨k₁, h₁⟩ := h₁
    obtain ⟨k₂, h₂⟩ := h₂
    have h₃ := slide d (q + d * k₁) (k - k₁ - k₂)
    have h₄ := h₂ (q + d * k₁ + d * (k - k₁ - k₂))
    have e : q + d * k₁ + d * (k - k₁ - k₂) + d * k₂ = q + d * k := by
      rw [Int.mul_sub, Int.mul_sub]; omega
    rw [e] at h₄
    exact (h₁.trans h₃).trans h₄

/-- 그래서 이 세계에는 일방통행이 없다. 갈 수 있으면 돌아올 수 있다. -/
theorem every_path_returns (d : Int) {s t : State} (h : Path (AB d) s t) : Path (AB d) t s := by
  obtain ⟨k, hk⟩ := (reach_iff_whole_difference d s t).mp h
  exact (reach_iff_whole_difference d t s).mpr ⟨-k, by rw [hk, Int.mul_neg]; omega⟩

/-- 선호도 기록도 정수인 세계는 완전 도달 세계다. -/
theorem whole_world_fullyReachable : FullyReachable (AB 1) :=
  fun s t => (reach_iff_whole_difference 1 s t).mpr ⟨t.1 - s.1, by omega⟩

/-- **C를 더하면** 반 칸 떨어진 상태에도(더 잘게 나눈 칸에도) 언제나 이를 수 있다. -/
theorem reach_with_C (d : Int) (hd : 0 < d) (s t : State) : Path (Adds (AB d) (ByC d)) s t := by
  have move : ∀ (n : Nat) (q m : Int), Path (Adds (AB d) (ByC d)) (q, m) (q + n, m) := by
    intro n
    induction n with
    | zero => intro q m; simpa using Path.refl (r := Adds (AB d) (ByC d)) (q, m)
    | succ n ih =>
      intro q m
      have h := ih (q + 1) m
      rw [show q + 1 + (n : Int) = q + ((n + 1 : Nat) : Int) by omega] at h
      exact .step (.inr rfl) h
  have h₀ : 0 ≤ (t.1 - s.1) % d := Int.emod_nonneg _ (by omega)
  have h₁ := move ((t.1 - s.1) % d).toNat s.1 s.2
  rw [Int.toNat_of_nonneg h₀] at h₁
  refine h₁.trans (old_paths_remain _ _ ((reach_iff_whole_difference d _ t).mpr ⟨(t.1 - s.1) / d, ?_⟩))
  have := Int.emod_add_ediv (t.1 - s.1) d
  show t.1 = s.1 + (t.1 - s.1) % d + d * ((t.1 - s.1) / d)
  omega

/-- 바탕 글의 반응: A에는 선호 `q`를, B에는 비교의 기준인 0을 보인다(§4).
C의 반응은 글에 없으므로 0으로 둔다. 아래 정리들은 C의 반응을 쓰지 않는다. -/
def world (d : Int) : Machine State Work Int where
  step := step d
  resp s
    | .A => s.1
    | .B => 0
    | .C => 0

/-- C를 겪은 횟수는 선호의 차이가 정수에서 얼마나 벗어났는지를 정한다.
`d = 2`이면, 반 칸 떨어진 상태에 이르는 모든 길은 C를 홀수 번 지난다. -/
theorem count_of_C (d : Int) (w : List Work) (s : State) :
    ∃ k, ((world d).run w s).1 = s.1 + d * k + w.count .C := by
  induction w generalizing s with
  | nil => exact ⟨0, by simp [Machine.run]⟩
  | cons e w ih =>
    obtain ⟨k, hk⟩ := ih (step d s e)
    show ∃ k, ((world d).run w (step d s e)).1 = _
    cases e with
    | A =>
      refine ⟨s.2 + k, ?_⟩
      rw [hk, List.count_cons_of_ne (by decide), Int.mul_add]
      show s.1 + d * s.2 + d * k + _ = _
      omega
    | B =>
      refine ⟨k, ?_⟩
      rw [hk, List.count_cons_of_ne (by decide)]
      rfl
    | C =>
      refine ⟨k, ?_⟩
      rw [hk, List.count_cons_self]
      show s.1 + 1 + d * k + _ = _
      omega

/-- **함께 겪으면.** 같은 작품을 같은 순서로 겪는 두 사람 사이에서 기록의 차이는 그대로이고,
선호의 차이는 A를 한 번 함께 겪을 때마다 기록의 차이만큼 달라진다. -/
theorem shared_experience_gap (d : Int) (w : List Work) (s t : State) :
    ((world d).run w s).2 - ((world d).run w t).2 = s.2 - t.2 ∧
      ((world d).run w s).1 - ((world d).run w t).1 =
        s.1 - t.1 + d * (w.count .A * (s.2 - t.2)) := by
  induction w generalizing s t with
  | nil => simp [Machine.run]
  | cons e w ih =>
    obtain ⟨h₁, h₂⟩ := ih (step d s e) (step d t e)
    show ((world d).run w (step d s e)).2 - ((world d).run w (step d t e)).2 = _ ∧
      ((world d).run w (step d s e)).1 - ((world d).run w (step d t e)).1 = _
    rw [h₁, h₂]
    cases e with
    | A =>
      rw [List.count_cons_self]
      have hm : (step d s .A).2 - (step d t .A).2 = s.2 - t.2 := by
        show s.2 + 1 - (t.2 + 1) = _; omega
      have hq : (step d s .A).1 - (step d t .A).1 = s.1 - t.1 + d * (s.2 - t.2) := by
        show s.1 + d * s.2 - (t.1 + d * t.2) = _; rw [Int.mul_sub]; omega
      refine ⟨hm, ?_⟩
      rw [hm, hq, show ((w.count .A + 1 : Nat) : Int) = w.count .A + 1 by omega, Int.add_mul,
        Int.mul_add, Int.one_mul]
      omega
    | B =>
      rw [List.count_cons_of_ne (by decide)]
      have hm : (step d s .B).2 - (step d t .B).2 = s.2 - t.2 := by
        show s.2 - 1 - (t.2 - 1) = _; omega
      exact ⟨hm, by rw [hm]; rfl⟩
    | C =>
      rw [List.count_cons_of_ne (by decide)]
      have hq : (step d s .C).1 - (step d t .C).1 = s.1 - t.1 := by
        show s.1 + 1 - (t.1 + 1) = _; omega
      exact ⟨rfl, by rw [hq]; rfl⟩

/-- 그래서 처음에 달랐던 두 사람은, 무엇이든 함께 겪는 한 결코 같아지지 않는다. -/
theorem shared_experience_never_merges (d : Int) (w : List Work) {s t : State} (h : s ≠ t) :
    (world d).run w s ≠ (world d).run w t := by
  intro he
  obtain ⟨h₁, h₂⟩ := shared_experience_gap d w s t
  rw [he, Int.sub_self] at h₁ h₂
  rw [← h₁, Int.mul_zero, Int.mul_zero] at h₂
  exact h (Prod.ext (by omega) (by omega))

/-- 따로 겪으면 같아질 수 있다. `s₁ = (0,1)`은 B를 두 번 겪어 `s₂ = (0,-1)`이 된다. -/
theorem separate_experience_merges : (world 1).run [.B, .B] (0, 1) = (0, -1) := rfl

/-- **A를 두 번.** 두 번의 반응만으로 처음의 `(q, m)`이 정해진다(§5의 계산). -/
theorem two_A_reveal (d : Int) (hd : d ≠ 0) {s t : State}
    (h : (world d).record [.A, .A] s = (world d).record [.A, .A] t) : s = t := by
  have h₁ : s.1 = t.1 := List.head_eq_of_cons_eq h
  have h₂ : s.1 + d * s.2 = t.1 + d * t.2 := List.head_eq_of_cons_eq (List.tail_eq_of_cons_eq h)
  have h₃ : d * s.2 = d * t.2 := by omega
  exact Prod.ext h₁ (Int.eq_of_mul_eq_mul_left hd h₃)

end BaseText

end TasteQueue
