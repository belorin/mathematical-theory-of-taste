import TasteQueue.World

/-! # 기본 판본 Ker에서 차원을 하나의 수로 셀 수 있는가

대기열 원고 `queue/claude-dimension.md`의 형식 증명. 채택된 결과가 아니다.
-/

namespace TasteQueue

/-- 네 작품을 두 비트로 부른다. -/
abbrev FourWorks := Bool × Bool

/-- **Ker 판본은 교환 공리를 만족하지 않는다.** -/
theorem ker_not_exchange : ¬ (ker FourWorks Bool).Exchange := by
  intro h
  -- A = {첫째 비트}, x = 둘째 비트, y = 둘 다 참.
  have := h (fun f => f = Prod.fst) Prod.snd (fun p => p.1 && p.2)
    (by
      intro a b hab
      have h₁ : a.1 = b.1 := hab Prod.fst (.inl rfl)
      have h₂ : a.2 = b.2 := hab Prod.snd (.inr rfl)
      show (a.1 && a.2) = (b.1 && b.2)
      rw [h₁, h₂])
    (by
      intro hy
      have := hy (true, true) (true, false) (by rintro f rfl; rfl)
      exact absurd this (by decide))
    (false, true) (false, false) (by rintro f (rfl | rfl) <;> rfl)
  exact absurd this (by decide)

/-- **Ker 판본은 반교환 공리도 만족하지 않는다.** 구별과 그 뒤집음은 서로를 만들기 때문이다. -/
theorem ker_not_antiExchange : ¬ (ker Bool Bool).AntiExchange := by
  intro h
  have hid : ¬ (ker Bool Bool).cl (fun _ => False) id := fun hc =>
    Bool.noConfusion (show true = false from hc true false (fun _ hf => hf.elim))
  have hnot : ¬ (ker Bool Bool).cl (fun _ => False) not := fun hc =>
    Bool.noConfusion (show false = true from hc true false (fun _ hf => hf.elim))
  refine h (fun _ => False) id not (fun hc => Bool.noConfusion (congrFun hc true)) hid hnot ?_ ?_
  · intro a b hab
    have : a = b := hab id (.inr rfl)
    rw [this]
  · intro a b hab
    have : (!a) = (!b) := hab not (.inr rfl)
    cases a <;> cases b <;> first | rfl | exact absurd this (by decide)

/-- 구별 둘: 두 비트. -/
def twoDistinctions : (FourWorks → Bool) → Prop := fun f => f = Prod.fst ∨ f = Prod.snd

/-- 구별 셋: "정확히 이 작품인가"를 묻는 셋. -/
def threeDistinctions : (FourWorks → Bool) → Prop := fun f =>
  f = (fun p => p.1 && p.2) ∨ f = (fun p => p.1 && !p.2) ∨ f = (fun p => !p.1 && p.2)

/-- `A`는 군더더기 없이 모든 구별을 만든다: 하나라도 빼면 모자란다. -/
def IsBasis {D : Type} (C : Closure D) (A : D → Prop) : Prop :=
  C.Generates A ∧ ∀ x, A x → ¬ C.Generates (fun d => A d ∧ d ≠ x)

/-- 구별 둘로 네 작품을 모두 가르며, 하나라도 빼면 모자란다. -/
theorem two_is_basis : IsBasis (ker FourWorks Bool) twoDistinctions := by
  constructor
  · intro d a b hab
    have h₁ : a.1 = b.1 := hab Prod.fst (.inl rfl)
    have h₂ : a.2 = b.2 := hab Prod.snd (.inr rfl)
    rw [show a = b from Prod.ext h₁ h₂]
  · rintro x (rfl | rfl) h
    · have := h Prod.fst (true, false) (false, false)
        (by rintro f ⟨rfl | rfl, hne⟩; exact absurd rfl hne; rfl)
      exact absurd this (by decide)
    · have := h Prod.snd (false, true) (false, false)
        (by rintro f ⟨rfl | rfl, hne⟩; rfl; exact absurd rfl hne)
      exact absurd this (by decide)

/-- 구별 셋으로도 네 작품을 모두 가르며, 역시 하나라도 빼면 모자란다. -/
theorem three_is_basis : IsBasis (ker FourWorks Bool) threeDistinctions := by
  constructor
  · intro d a b hab
    have h₁ := hab _ (.inl rfl)
    have h₂ := hab _ (.inr (.inl rfl))
    have h₃ := hab _ (.inr (.inr rfl))
    obtain ⟨a₁, a₂⟩ := a
    obtain ⟨b₁, b₂⟩ := b
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
      first | rfl | exact absurd h₁ (by decide) | exact absurd h₂ (by decide)
            | exact absurd h₃ (by decide)
  · rintro x (rfl | rfl | rfl) h
    · have := h (fun p => p.1 && p.2) (true, true) (false, false)
        (by rintro f ⟨rfl | rfl | rfl, hne⟩ <;> first | rfl | exact absurd rfl hne)
      exact absurd this (by decide)
    · have := h (fun p => p.1 && !p.2) (true, false) (false, false)
        (by rintro f ⟨rfl | rfl | rfl, hne⟩ <;> first | rfl | exact absurd rfl hne)
      exact absurd this (by decide)
    · have := h (fun p => !p.1 && p.2) (false, true) (false, false)
        (by rintro f ⟨rfl | rfl | rfl, hne⟩ <;> first | rfl | exact absurd rfl hne)
      exact absurd this (by decide)

/-! ## 군더더기 없는 묶음의 크기 -/

/-- 구별 `d 0, …, d (k-1)`마다 그것 하나만이 가르는 작품 쌍이 있으면, 작품은 `k`개보다 많다.
짝을 하나씩 합쳐 가며 센다. 이진 구별이면 Bondy(1972)의 정리로 알려진 사실이고,
값이 여럿이어도 같은 논법이 통한다. -/
theorem private_pairs_lt {W Z : Type} : ∀ (k : Nat) (works : List W) (d : Nat → W → Z)
    (a b : Nat → W), works ≠ [] →
    (∀ i, i < k → a i ∈ works ∧ b i ∈ works ∧ d i (a i) ≠ d i (b i) ∧
      ∀ j, j < k → j ≠ i → d j (a i) = d j (b i)) → k < works.length := by
  intro k
  induction k with
  | zero => intro works _ _ _ hne _; exact List.length_pos_iff.mpr hne
  | succ k ih =>
    intro works d a b hne h
    classical
    obtain ⟨hak, hbk, hdk, hother⟩ := h k (Nat.lt_succ_self k)
    have hab : a k ≠ b k := fun he => hdk (by rw [he])
    -- `b k`를 `a k`와 합친다. 앞의 구별들은 둘을 가르지 않으므로 잃는 것이 없다.
    let merge : W → W := fun w => if w = b k then a k else w
    let rest := works.filter (fun w => decide (w ≠ b k))
    have hmem : ∀ w ∈ works, merge w ∈ rest := by
      intro w hw
      by_cases hwb : w = b k
      · simp only [merge, hwb, if_true]
        exact List.mem_filter.mpr ⟨hak, by simpa using hab⟩
      · simp only [merge, hwb, if_false]
        exact List.mem_filter.mpr ⟨hw, by simpa using hwb⟩
    have hkeep : ∀ j, j < k → ∀ w, d j (merge w) = d j w := by
      intro j hj w
      by_cases hwb : w = b k
      · simp only [merge, hwb, if_true]
        exact hother j (by omega) (by omega)
      · simp only [merge, hwb, if_false]
    have hlt : rest.length < works.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨b k, hbk, by simp⟩
    have := ih rest d (fun i => merge (a i)) (fun i => merge (b i))
      (List.ne_nil_of_mem (hmem _ hak)) (by
        intro i hi
        obtain ⟨h₁, h₂, h₃, h₄⟩ := h i (by omega)
        refine ⟨hmem _ h₁, hmem _ h₂, ?_, fun j hj hji => ?_⟩
        · rw [hkeep i hi, hkeep i hi]; exact h₃
        · rw [hkeep j hj, hkeep j hj]; exact h₄ j (by omega) hji)
    omega

/-- **위쪽 한계.** 작품들을 모두 가르는 군더더기 없는 묶음은 작품 수보다 작다. -/
theorem basis_lt_works {W Z : Type} (works : List W) (hall : ∀ w, w ∈ works) (hne : works ≠ [])
    (ds : List (W → Z)) (hnd : ds.Nodup) (hb : IsBasis (ker W Z) (· ∈ ds)) :
    ds.length < works.length := by
  classical
  obtain ⟨w₀, _⟩ := List.exists_mem_of_ne_nil works hne
  by_cases hds : ds = []
  · rw [hds]; exact List.length_pos_iff.mpr hne
  obtain ⟨d₀, _⟩ := List.exists_mem_of_ne_nil ds hds
  have hinj : ∀ i j, (hi : i < ds.length) → (hj : j < ds.length) → ds[i] = ds[j] → i = j := by
    intro i j hi hj he
    have hp := List.pairwise_iff_getElem.mp hnd
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd he (hp i j hi hj h)
    · exact h
    · exact absurd he.symm (hp j i hj hi h)
  -- 묶음의 구별마다, 그것 하나만이 가르는 쌍을 고른다.
  have hpair : ∀ i, (hi : i < ds.length) → ∃ a b, ds[i] a ≠ ds[i] b ∧
      ∀ j, (hj : j < ds.length) → j ≠ i → ds[j] a = ds[j] b := by
    intro i hi
    apply Classical.byContradiction
    intro hno
    apply hb.2 ds[i] (List.getElem_mem hi)
    intro d a b hab
    apply hb.1 d a b
    intro f hf
    by_cases hfi : f = ds[i]
    · apply Classical.byContradiction
      intro hf'
      refine hno ⟨a, b, hfi ▸ hf', fun j hj hji => hab _ ⟨List.getElem_mem hj, fun he => hji ?_⟩⟩
      exact hinj j i hj hi he
    · exact hab f ⟨hf, hfi⟩
  let a : Nat → W := fun i => if hi : i < ds.length then Classical.choose (hpair i hi) else w₀
  let b : Nat → W := fun i =>
    if hi : i < ds.length then Classical.choose (Classical.choose_spec (hpair i hi)) else w₀
  let d : Nat → W → Z := fun i => if hi : i < ds.length then ds[i] else d₀
  exact private_pairs_lt ds.length works d a b hne fun i hi => by
    have hspec := Classical.choose_spec (Classical.choose_spec (hpair i hi))
    refine ⟨hall _, hall _, ?_, fun j hj hji => ?_⟩
    · simp only [d, a, b, hi, dif_pos]
      exact hspec.1
    · simp only [d, a, b, hi, hj, dif_pos]
      exact hspec.2 j hj hji

/-- **아래쪽 한계.** 이진 구별 `k`개로는 작품을 많아야 `2 ^ k`개까지 가른다. -/
theorem separated_le_pow {W : Type} : ∀ (ds : List (W → Bool)) (works : List W), works.Nodup →
    (∀ a ∈ works, ∀ b ∈ works, (∀ d ∈ ds, d a = d b) → a = b) →
    works.length ≤ 2 ^ ds.length := by
  intro ds
  induction ds with
  | nil =>
    intro works hnd h
    cases works with
    | nil => exact Nat.zero_le _
    | cons a l =>
      cases l with
      | nil => exact Nat.le_refl _
      | cons b l =>
        have hab : a = b := h a (List.mem_cons_self ..) b
          (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (fun d hd => absurd hd List.not_mem_nil)
        exact absurd (hab ▸ List.mem_cons_self ..) (List.nodup_cons.mp hnd).1
  | cons d ds ih =>
    intro works hnd h
    have part : ∀ p : W → Bool, (∀ a b, p a = true → p b = true → d a = d b) →
        (works.filter p).length ≤ 2 ^ ds.length := by
      intro p hp
      apply ih _ (hnd.sublist List.filter_sublist)
      intro a ha b hb hab
      obtain ⟨ha, hpa⟩ := List.mem_filter.mp ha
      obtain ⟨hb, hpb⟩ := List.mem_filter.mp hb
      refine h a ha b hb fun f hf => ?_
      cases List.mem_cons.mp hf with
      | inl hf => exact hf ▸ hp a b hpa hpb
      | inr hf => exact hab f hf
    have h₁ := part d (fun a b ha hb => ha.trans hb.symm)
    have h₂ := part (fun w => !d w) (fun a b ha hb => by
      have ha' : d a = false := by simpa using ha
      have hb' : d b = false := by simpa using hb
      rw [ha', hb'])
    have h₃ : works.length = (works.filter d).length + (works.filter fun w => !d w).length := by
      clear h h₁ h₂ part hnd ih
      induction works with
      | nil => rfl
      | cons w l ih =>
        cases hw : d w <;> simp [List.filter_cons, hw, ih] <;> omega
    have : 2 ^ (d :: ds).length = 2 ^ ds.length + 2 ^ ds.length := by
      rw [List.length_cons, Nat.pow_succ]; omega
    omega

/-! ## 구별 대신 혼동을 세면 하나의 수가 된다 -/

theorem Zigzag.mono {S : Type} {r r' : S → S → Prop} (h : ∀ a b, r a b → r' a b) {a b : S}
    (hab : Zigzag r a b) : Zigzag r' a b := by
  induction hab with
  | refl => exact .refl _
  | fwd hst _ ih => exact .fwd (h _ _ hst) ih
  | bwd hts _ ih => exact .bwd (h _ _ hts) ih

theorem Zigzag.flatten {S : Type} {r : S → S → Prop} {a b : S} (h : Zigzag (Zigzag r) a b) :
    Zigzag r a b := by
  induction h with
  | refl => exact .refl _
  | fwd h _ ih => exact h.trans ih
  | bwd h _ ih => exact h.symm.trans ih

/-- 같아 보임의 폐포: 같아 보이는 쌍들을 이어 붙여(반사·대칭·추이) 얻는 같아 보임 전체. -/
def alike (W : Type) : Closure (W × W) where
  cl A p := Zigzag (fun a b => A (a, b)) p.1 p.2
  extensive _ _ hp := .fwd hp (.refl _)
  monotone _ _ hAB _ hp := hp.mono fun _ _ h => hAB _ h
  idempotent _ _ hp := hp.flatten

/-- 쌍 `(x, y)` 하나를 더해 이어진 길은, 그 쌍을 쓰지 않거나 한 번만 지나게 줄일 수 있다. -/
theorem zigzag_adjoin {W : Type} {A : W × W → Prop} {x y a b : W}
    (h : Zigzag (fun a b => adjoin A (x, y) (a, b)) a b) :
    Zigzag (fun a b => A (a, b)) a b ∨
      (Zigzag (fun a b => A (a, b)) a x ∧ Zigzag (fun a b => A (a, b)) y b) ∨
      (Zigzag (fun a b => A (a, b)) a y ∧ Zigzag (fun a b => A (a, b)) x b) := by
  induction h with
  | refl => exact .inl (.refl _)
  | @fwd s t u hst _ ih =>
    cases hst with
    | inl h =>
      rcases ih with ih | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inl (.fwd h ih)
      · exact .inr (.inl ⟨.fwd h h₁, h₂⟩)
      · exact .inr (.inr ⟨.fwd h h₁, h₂⟩)
    | inr h =>
      cases h
      rcases ih with ih | ⟨_, h₂⟩ | ⟨_, h₂⟩
      · exact .inr (.inl ⟨.refl _, ih⟩)
      · exact .inr (.inl ⟨.refl _, h₂⟩)
      · exact .inl h₂
  | @bwd s t u hts _ ih =>
    cases hts with
    | inl h =>
      rcases ih with ih | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inl (.bwd h ih)
      · exact .inr (.inl ⟨.bwd h h₁, h₂⟩)
      · exact .inr (.inr ⟨.bwd h h₁, h₂⟩)
    | inr h =>
      cases h
      rcases ih with ih | ⟨_, h₂⟩ | ⟨_, h₂⟩
      · exact .inr (.inr ⟨.refl _, ih⟩)
      · exact .inl h₂
      · exact .inr (.inr ⟨.refl _, h₂⟩)

/-- **같아 보임은 교환 공리를 만족한다.** 그래서 작품이 유한하면, 어떤 상태의 혼동을 만드는
군더더기 없는 묶음은 크기가 모두 같다(표준: 그래프 매트로이드). -/
theorem alike_exchange (W : Type) : (alike W).Exchange := by
  rintro A ⟨x, y⟩ ⟨a, b⟩ h hno
  have keep : ∀ {u v : W}, Zigzag (fun a b => A (a, b)) u v →
      Zigzag (fun a' b' => adjoin A (a, b) (a', b')) u v :=
    fun h => (alike W).monotone A _ (fun _ hd => .inl hd) (_, _) h
  have new : Zigzag (fun a' b' => adjoin A (a, b) (a', b')) a b := .fwd (.inr rfl) (.refl _)
  show Zigzag _ x y
  rcases zigzag_adjoin h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact absurd h hno
  · exact (keep h₁).symm.trans (new.trans (keep h₂).symm)
  · exact (keep h₂).trans (new.symm.trans (keep h₁))

end TasteQueue
