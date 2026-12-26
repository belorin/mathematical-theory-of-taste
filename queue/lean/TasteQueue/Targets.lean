import TasteQueue.Control

/-! # 제어 대상들 사이의 함의

대기열 원고 `queue/claude-barriers.md`의 형식 증명. 채택된 결과가 아니다.
`FUNDAMENTAL_PROBLEMS.md`의 F003 표가 "어떤 대상이 다른 대상의 제어를 함의하는지"를
연구 과제로 남긴 부분이다.
-/

namespace TasteQueue

namespace Intervention

variable {S O : Type}

/-! ## 제어 대상들 사이의 함의 -/

/-- 대상 `g`(선호, 판별 구조 등 상태에서 읽어 낸 것)를 원하는 값으로 늘 맞출 수 있다. -/
def Controls {V : Type} (W : Intervention S O) (g : S → V) : Prop :=
  ∀ p s, Force W (fun t => g t = g s) p

/-- **제어 대상의 함의 판정.** `g`를 완전히 제어하는 자는 언제나 `h`도 완전히 제어한다는 것은,
`h`의 어떤 값이든 `g`를 어느 한 값으로 맞추기만 하면 저절로 따라온다는 것과 정확히 같다. -/
theorem control_implication_iff {V V' : Type} (g : S → V) (h : S → V') :
    (∀ (O : Type) (W : Intervention S O), Controls W g → Controls W h) ↔
      ∀ s, ∃ r, ∀ t, g t = g r → h t = h s := by
  constructor
  · intro H
    apply Classical.byContradiction
    intro hno
    -- `h`의 어떤 값 `h s`를, `g`의 모든 값에서 피할 수 있다.
    have hno' : ∃ s, ∀ r, ∃ t, g t = g r ∧ h t ≠ h s := by
      apply Classical.byContradiction
      intro hc
      apply hno
      intro s
      apply Classical.byContradiction
      intro hs
      apply hc
      refine ⟨s, fun r => ?_⟩
      apply Classical.byContradiction
      intro ht
      apply hs
      refine ⟨r, fun t hgt => ?_⟩
      apply Classical.byContradiction
      intro hht
      exact ht ⟨t, hgt, hht⟩
    obtain ⟨s, hs⟩ := hno'
    -- 제안 `r`을 놓으면 `g`는 `g r`이 되지만 `h`는 `h s`가 아닌 대표로 옮긴다.
    let W : Intervention S S :=
      { out := fun _ r t => t = Classical.choose (hs r)
        nonempty := fun _ r => ⟨_, rfl⟩ }
    have hg : Controls W g := by
      intro p r
      refine .offer r fun t ht => .here ?_
      rw [show t = _ from ht]
      exact (Classical.choose_spec (hs r)).1
    have hh := H S W hg (Classical.choose (hs s)) s
    have hX : Guardable W (fun t => h t ≠ h s) := by
      intro t _ r
      exact ⟨_, rfl, (Classical.choose_spec (hs r)).2⟩
    exact hX.not_force (fun t ht e => ht e) hh (Classical.choose_spec (hs s)).2
  · intro H O W hg p s
    obtain ⟨r, hr⟩ := H s
    have : ∀ {p}, Force W (fun t => g t = g r) p → Force W (fun t => h t = h s) p := by
      intro p hf
      induction hf with
      | here hq => exact .here (hr _ hq)
      | offer o _ ih => exact .offer o ih
    exact this (hg p r)

/-- `h`가 `g`로 정해지면 `g`의 제어는 `h`의 제어를 함의한다. -/
theorem Controls.of_determined {V V' : Type} {W : Intervention S O} {g : S → V} {h : S → V'}
    (hW : Controls W g) (hdet : ∀ s t, g s = g t → h s = h t) : Controls W h :=
  (control_implication_iff g h).mpr (fun s => ⟨s, fun t ht => hdet t s ht⟩) O W hW

/-- 작품 둘, 반응 둘. 상태는 (첫째에 대한 반응, 둘째에 대한 반응)이다. -/
abbrev TwoWorks := Bool × Bool

/-- 첫 작품에 대한 선호. -/
def likesFirst (s : TwoWorks) : Bool := s.1

/-- 두 작품을 구별하는가. -/
def tellsApart (s : TwoWorks) : Bool := s.1 != s.2

/-- **선호의 제어와 판별의 제어는 서로를 함의하지 않는다.** -/
theorem taste_and_discernment_independent :
    (¬ ∀ (O : Type) (W : Intervention TwoWorks O), Controls W likesFirst → Controls W tellsApart) ∧
    (¬ ∀ (O : Type) (W : Intervention TwoWorks O), Controls W tellsApart → Controls W likesFirst) := by
  rw [control_implication_iff, control_implication_iff]
  constructor
  · -- 첫 선호만 맞추어서는 "두 작품을 구별한다"를 얻을 수 없다.
    intro H
    obtain ⟨⟨x, y⟩, hr⟩ := H (true, false)
    have := hr (x, x) rfl
    revert this
    cases x <;> decide
  · -- 구별 여부만 맞추어서는 "첫 작품을 좋아한다"를 얻을 수 없다.
    intro H
    obtain ⟨⟨x, y⟩, hr⟩ := H (true, true)
    have := hr (false, x != y) (by cases x <;> cases y <;> rfl)
    exact Bool.noConfusion (show false = true from this)

/-- 서로 자유롭게 짝지어지는 두 성분(예: 현재 취향과 취향의 변화 법칙)은,
하나를 완전히 제어해도 다른 하나의 완전 제어가 따라오지 않는다. -/
theorem coordinates_independent {A B : Type} (a : A) {b b' : B} (hb : b ≠ b') :
    ¬ ∀ (O : Type) (W : Intervention (A × B) O), Controls W Prod.fst → Controls W Prod.snd := by
  rw [control_implication_iff]
  intro H
  obtain ⟨⟨x, y⟩, hr⟩ := H (a, b)
  have h₁ : b' = b := hr (x, b') rfl
  exact hb h₁.symm

/-- 하나씩은 마음대로 할 수 있어도 한꺼번에는 아닐 수 있다: 두 작품의 선호를 늘 같이 옮기는 세계. -/
def together : Intervention TwoWorks Bool where
  out _ o t := t = (o, o)
  nonempty _ _ := ⟨_, rfl⟩

theorem each_but_not_all :
    Controls together Prod.fst ∧ Controls together Prod.snd ∧ ¬ Controls together id := by
  refine ⟨fun p s => ?_, fun p s => ?_, fun h => ?_⟩
  · exact .offer s.1 fun t ht => .here (by rw [show t = _ from ht])
  · exact .offer s.2 fun t ht => .here (by rw [show t = _ from ht])
  · have hX : Guardable together (fun t => t.1 = t.2) := fun _ _ o => ⟨(o, o), rfl, rfl⟩
    exact hX.not_force (fun t ht e => by rw [show t = _ from e] at ht; exact absurd ht (by decide))
      (h (true, true) (true, false)) rfl

/-! ## 순서를 쥔 자가 선호도 쥐는 때

작품 `n`개, 한 줄로 늘어선 반응 단계 `k`개. 상태는 모든 작품에 대한 반응 `Fin n → Fin k`이다. -/

/-- 작품들 사이의 선호 순서. -/
def orderOf {n k : Nat} (r : Fin n → Fin k) : Fin n → Fin n → Prop := fun x y => r x ≤ r y

/-- 작품이 반응 단계보다 적으면 어떤 단계는 쓰이지 않는다. -/
theorem exists_unused : ∀ (n k : Nat) (r : Nat → Nat), n < k →
    ∃ v, v < k ∧ ∀ w, w < n → r w ≠ v := by
  intro n
  induction n with
  | zero => intro k r hk; exact ⟨0, hk, fun w hw => absurd hw (Nat.not_lt_zero w)⟩
  | succ n ih =>
    intro k r hk
    -- 마지막 작품이 쓰는 단계를 지우고 나머지를 한 칸씩 당긴다.
    obtain ⟨v, hv, h⟩ := ih (k - 1) (fun w => if r n < r w then r w - 1 else r w) (by omega)
    refine ⟨if r n ≤ v then v + 1 else v, by split <;> omega, fun w hw => ?_⟩
    by_cases hwn : w = n
    · subst hwn; split <;> omega
    · have := h w (by omega)
      by_cases h₁ : r n < r w
      · rw [if_pos h₁] at this; split <;> omega
      · rw [if_neg h₁] at this
        split
        · intro h₂; omega
        · exact this

/-- 단계가 하나씩 다 쓰였고 순서가 같으면 반응도 같다. -/
theorem eq_of_order_of_onto {n k : Nat} {r t : Fin n → Fin k} (hr : ∀ v, ∃ w, r w = v)
    (h : ∀ x y, r x ≤ r y ↔ t x ≤ t y) (w : Fin n) : t w = r w := by
  have hlt : ∀ x y, r x < r y → t x < t y := fun x y hxy =>
    Fin.not_le.mp fun hle => Fin.not_le.mpr hxy ((h y x).mpr hle)
  have heq : ∀ x y, r x = r y → t x = t y := fun x y hxy =>
    Fin.le_antisymm ((h x y).mp (hxy ▸ Fin.le_refl _)) ((h y x).mp (hxy ▸ Fin.le_refl _))
  -- 아래에서부터 세면 `t`는 `r` 이상이다.
  have lower : ∀ (m : Nat) (x : Fin n), (r x).val = m → m ≤ (t x).val := by
    intro m
    induction m with
    | zero => intro x _; exact Nat.zero_le _
    | succ m ih =>
      intro x hx
      obtain ⟨y, hy⟩ := hr ⟨m, by have := (r x).isLt; omega⟩
      have hy' : (r y).val = m := by rw [hy]
      have h₁ := ih y hy'
      have h₂ : (t y).val < (t x).val := hlt y x (by show (r y).val < (r x).val; omega)
      omega
  -- 위에서부터 세면 `t`는 `r` 이하이다.
  have upper : ∀ (m : Nat) (x : Fin n), k - 1 - (r x).val = m → (t x).val ≤ (r x).val := by
    intro m
    induction m with
    | zero => intro x hx; have := (t x).isLt; have := (r x).isLt; omega
    | succ m ih =>
      intro x hx
      have hxk := (r x).isLt
      obtain ⟨y, hy⟩ := hr ⟨(r x).val + 1, by omega⟩
      have hy' : (r y).val = (r x).val + 1 := by rw [hy]
      have h₁ := ih y (by omega)
      have h₂ : (t x).val < (t y).val := hlt x y (by show (r x).val < (r y).val; omega)
      omega
  exact Fin.ext (Nat.le_antisymm (upper _ w rfl) (lower _ w rfl))

/-- 단계가 작품보다 많지 않으면, 정해진 작품에 정해진 반응을 주면서 모든 단계를 쓸 수 있다. -/
theorem exists_onto_with {n k : Nat} (h : k ≤ n) (a : Fin n) (v : Fin k) :
    ∃ r : Fin n → Fin k, r a = v ∧ ∀ u, ∃ w, r w = u := by
  let r₀ : Fin n → Fin k := fun w => if hw : w.val < k then ⟨w.val, hw⟩ else v
  have h₀ : ∀ u, ∃ w, r₀ w = u := fun u =>
    ⟨⟨u.val, Nat.lt_of_lt_of_le u.isLt h⟩, by simp [r₀, u.isLt]⟩
  -- `r₀ a`와 `v`를 맞바꾼다.
  let swap : Fin k → Fin k := fun u => if u = r₀ a then v else if u = v then r₀ a else u
  refine ⟨fun w => swap (r₀ w), by simp [swap], fun u => ?_⟩
  by_cases hu : u = v
  · obtain ⟨w, hw⟩ := h₀ (r₀ a)
    exact ⟨w, by simp [swap, hw, hu]⟩
  · by_cases hu' : u = r₀ a
    · obtain ⟨w, hw⟩ := h₀ v
      refine ⟨w, ?_⟩
      show swap (r₀ w) = u
      rw [hw, hu']
      by_cases hv : v = r₀ a
      · simp [swap, hv]
      · simp [swap, hv]
    · obtain ⟨w, hw⟩ := h₀ u
      exact ⟨w, by simp [swap, hw, hu, hu']⟩

/-- **순서를 쥔 자가 선호도 쥐는 때.** 작품들의 선호 순서를 완전히 제어하는 자가 언제나
개별 작품의 선호까지 완전히 제어한다는 것은, 작품 수가 반응 단계 수 이상이라는 것과 같다. -/
theorem order_controls_preference_iff {n k : Nat} (a : Fin n) :
    (∀ (O : Type) (W : Intervention (Fin n → Fin k) O),
        Controls W orderOf → Controls W (fun r => r a)) ↔ k ≤ n := by
  rw [control_implication_iff]
  constructor
  · intro H
    apply Classical.byContradiction
    intro hlt
    have hnk : n < k := Nat.not_le.mp hlt
    obtain ⟨r, hr⟩ := H (fun _ => ⟨0, by omega⟩)
    obtain ⟨v, hv, hmiss⟩ := exists_unused n k (fun w => if hw : w < n then (r ⟨w, hw⟩).val else 0) hnk
    have hne : ∀ w : Fin n, (r w).val ≠ v := by
      intro w
      have := hmiss w.val w.isLt
      simpa [w.isLt] using this
    have hra := hr r rfl
    by_cases hav : (r a).val < v
    · -- `a`의 단계부터 빈 단계까지를 한 칸씩 올린다.
      let t : Fin n → Fin k := fun w =>
        ⟨if (r a).val ≤ (r w).val ∧ (r w).val < v then (r w).val + 1 else (r w).val, by
          have := (r w).isLt; split <;> omega⟩
      have ht : orderOf t = orderOf r := by
        funext x y
        apply propext
        have hx := hne x
        have hy := hne y
        show (ite _ _ _ : Nat) ≤ ite _ _ _ ↔ (r x).val ≤ (r y).val
        split <;> split <;> omega
      have h₁ : t a = r a := (hr t ht).trans hra.symm
      have h₂ : (t a).val = (r a).val + 1 := if_pos ⟨Nat.le_refl _, hav⟩
      rw [h₁] at h₂
      omega
    · have hva : v < (r a).val := by have := hne a; omega
      let t : Fin n → Fin k := fun w =>
        ⟨if v < (r w).val ∧ (r w).val ≤ (r a).val then (r w).val - 1 else (r w).val, by
          have := (r w).isLt; split <;> omega⟩
      have ht : orderOf t = orderOf r := by
        funext x y
        apply propext
        have hx := hne x
        have hy := hne y
        show (ite _ _ _ : Nat) ≤ ite _ _ _ ↔ (r x).val ≤ (r y).val
        split <;> split <;> omega
      have h₁ : t a = r a := (hr t ht).trans hra.symm
      have h₂ : (t a).val = (r a).val - 1 := if_pos ⟨hva, Nat.le_refl _⟩
      rw [h₁] at h₂
      omega
  · intro hkn s
    obtain ⟨r, hra, hr⟩ := exists_onto_with hkn a (s a)
    refine ⟨r, fun t ht => ?_⟩
    have h : ∀ x y, r x ≤ r y ↔ t x ≤ t y := fun x y => by
      have := congrFun (congrFun ht x) y
      exact (iff_of_eq this).symm
    exact (eq_of_order_of_onto hr h a).trans hra

/-- 선호 순서를 쥐면 판별 구조(무엇과 무엇을 다르게 느끼는가)도 쥔다. -/
theorem order_controls_partition {n k : Nat} {W : Intervention (Fin n → Fin k) O}
    (hW : Controls W orderOf) : Controls W (fun r x y => r x = r y) := by
  refine hW.of_determined fun s t h => ?_
  funext x y
  have h₁ : (s x ≤ s y) = (t x ≤ t y) := congrFun (congrFun h x) y
  have h₂ : (s y ≤ s x) = (t y ≤ t x) := congrFun (congrFun h y) x
  apply propext
  constructor
  · intro he
    exact Fin.le_antisymm (h₁ ▸ he ▸ Fin.le_refl _) (h₂ ▸ he ▸ Fin.le_refl _)
  · intro he
    exact Fin.le_antisymm (h₁.symm ▸ he ▸ Fin.le_refl _) (h₂.symm ▸ he ▸ Fin.le_refl _)

end Intervention

end TasteQueue
