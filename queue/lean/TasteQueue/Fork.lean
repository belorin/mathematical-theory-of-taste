import TasteQueue.OneLife

/-! # 007: 처음부터 있던 차이인가, 그 순간 생긴 차이인가

대기열 원고 `queue/claude-one-life.md`의 형식 증명. 채택된 결과가 아니다.

한 생애에서는 (지금까지의 기록, 다음 경험)이라는 칸이 많아야 한 번 열린다.
그래서 답이 미리 적혀 있었는지, 여는 순간 정해졌는지를 기록만으로는 물을 수 없다.
복제하거나 되돌리면 같은 칸을 두 번 열 수 있다.
-/

namespace TasteQueue

/-- 한 번씩의 생애에서 나올 수 있는 기록들의 모임. 여러 사람을 모으든 한 사람만 보든,
각자 한 번만 산다면 관측으로 얻을 수 있는 것은 이 모임이 전부다. -/
structure RecordLaw (E Y : Type) where
  poss : List (E × Y) → Prop
  nil : poss []
  earlier : ∀ h e y, poss (h ++ [(e, y)]) → poss h
  goesOn : ∀ h, poss h → ∀ e, ∃ y, poss (h ++ [(e, y)])

namespace RecordLaw

variable {E Y : Type} (L : RecordLaw E Y)

theorem poss_prefix (h r : List (E × Y)) (hp : L.poss (h ++ r)) : L.poss h := by
  induction r generalizing h with
  | nil => rwa [List.append_nil] at hp
  | cons x r ih =>
    obtain ⟨e, y⟩ := x
    exact L.earlier h e y (ih (h ++ [(e, y)]) (by rwa [List.append_assoc]))

/-! ## 발견 모형: 모든 차이가 처음부터 있다 -/

/-- 답안지: 어떤 기록 뒤에 어떤 경험을 하면 무엇이라 반응할지가 미리 다 적혀 있다. -/
abbrev Book (E Y : Type) := List (E × Y) → E → Y

/-- 답안지를 품고 태어나 그대로 사는 결정론적 세계. 상태는 (답안지, 지금까지의 기록)이다. -/
def bookWorld (E Y : Type) : Machine (Book E Y × List (E × Y)) E Y where
  step s e := (s.1, s.2 ++ [(e, s.1 s.2 e)])
  resp s e := s.1 s.2 e

/-- 결정론적 세계에서 경험열 `w`를 겪은 생애의 기록(경험과 반응의 짝). -/
def life {S : Type} (M : Machine S E Y) : List E → S → List (E × Y)
  | [], _ => []
  | e :: w, s => (e, M.resp s e) :: life M w (M.step s e)

/-- 답안지가 이 법칙에 어긋나지 않는다. -/
def Honest (a : Book E Y) : Prop := ∀ h e, L.poss h → L.poss (h ++ [(e, a h e)])

theorem honest_life {a : Book E Y} (ha : L.Honest a) (w : List E) (h : List (E × Y))
    (hh : L.poss h) : L.poss (h ++ life (bookWorld E Y) w (a, h)) := by
  induction w generalizing h with
  | nil => rwa [life, List.append_nil]
  | cons e w ih =>
    have := ih (h ++ [(e, a h e)]) (ha h e hh)
    rwa [List.append_assoc] at this

/-- 원하는 기록 `h`를 그대로 살아 내는 답안지. -/
theorem exists_book_for (h : List (E × Y)) (hh : L.poss h) :
    ∃ a : Book E Y, L.Honest a ∧ life (bookWorld E Y) (h.map Prod.fst) (a, []) = h := by
  -- 법칙이 허락하는 아무 답이나 고르는 규칙.
  have hany : ∀ (g : List (E × Y)) (e : E), ∃ y, L.poss g → L.poss (g ++ [(e, y)]) := by
    intro g e
    by_cases hg : L.poss g
    · obtain ⟨y, hy⟩ := L.goesOn g hg e
      exact ⟨y, fun _ => hy⟩
    · obtain ⟨y, _⟩ := L.goesOn [] L.nil e
      exact ⟨y, fun h => absurd h hg⟩
  -- `h` 위에 있을 때는 `h`가 적은 대로, 아니면 아무 답이나.
  let a : Book E Y := fun g e =>
    @dite _ (∃ y r, h = g ++ (e, y) :: r) (Classical.propDecidable _)
      (fun hx => Classical.choose hx) (fun _ => Classical.choose (hany g e))
  have ha_on : ∀ g e y r, h = g ++ (e, y) :: r → a g e = y := by
    intro g e y r hgr
    have hx : ∃ y r, h = g ++ (e, y) :: r := ⟨y, r, hgr⟩
    have h₁ : a g e = Classical.choose hx := dif_pos hx
    obtain ⟨r', hr'⟩ := Classical.choose_spec hx
    rw [h₁]
    have h₂ : g ++ (e, y) :: r = g ++ (e, Classical.choose hx) :: r' := hgr.symm.trans hr'
    have h₃ := List.append_cancel_left h₂
    exact (congrArg Prod.snd (List.head_eq_of_cons_eq h₃)).symm
  refine ⟨a, ?_, ?_⟩
  · intro g e hg
    by_cases hx : ∃ y r, h = g ++ (e, y) :: r
    · obtain ⟨y, r, hgr⟩ := hx
      rw [ha_on g e y r hgr]
      apply L.poss_prefix (g ++ [(e, y)]) r
      rw [List.append_assoc]
      exact hgr ▸ hh
    · have h₁ : a g e = Classical.choose (hany g e) := dif_neg hx
      rw [h₁]
      exact Classical.choose_spec (hany g e) hg
  · -- 이미 산 부분을 `g`, 남은 부분을 `r`로 두고 귀납한다.
    have key : ∀ (r g : List (E × Y)), h = g ++ r →
        life (bookWorld E Y) (r.map Prod.fst) (a, g) = r := by
      intro r
      induction r with
      | nil => intro g _; rfl
      | cons x r ih =>
        obtain ⟨e, y⟩ := x
        intro g hg
        have hy : a g e = y := ha_on g e y r hg
        show (e, a g e) :: life (bookWorld E Y) (r.map Prod.fst) (a, g ++ [(e, a g e)]) = _
        rw [hy, ih (g ++ [(e, y)]) (by rw [List.append_assoc]; exact hg)]
    exact key h [] rfl

/-- **발견 모형은 언제나 있다.** 어떤 기록 법칙이든, 차이를 모두 처음부터 품은
결정론적 사람들의 모임이 정확히 같은 기록들을 낸다. -/
theorem discovery_model (h : List (E × Y)) :
    L.poss h ↔ ∃ a : Book E Y, L.Honest a ∧
      life (bookWorld E Y) (h.map Prod.fst) (a, []) = h := by
  constructor
  · exact L.exists_book_for h
  · rintro ⟨a, ha, hh⟩
    have := L.honest_life ha (h.map Prod.fst) [] L.nil
    rw [hh] at this
    exact this

/-! ## 생성 모형: 차이가 그 순간 갈린다 -/

/-- 같은 상태에서 같은 경험을 해도 여러 결과가 있을 수 있는 세계(000의 경쟁 공리 1′). -/
def Outcome (S E Y : Type) := S → E → Y → S → Prop

/-- 비결정적 세계에서 `s`에서 시작해 기록 `h`를 남기고 `t`에 이르는 생애가 있다. -/
def Lives {S : Type} (N : Outcome S E Y) : S → List (E × Y) → S → Prop
  | s, [], t => s = t
  | s, (e, y) :: h, t => ∃ s', N s e y s' ∧ Lives N s' h t

/-- 처음에는 모두 똑같은 하나의 상태이고, 갈림은 경험하는 순간에만 일어나는 세계. -/
def creation : Outcome (List (E × Y)) E Y := fun h e y h' => h' = h ++ [(e, y)] ∧ L.poss h'

theorem creation_lives (g h t : List (E × Y)) :
    Lives L.creation g h t ↔ t = g ++ h ∧ ∀ h₁ x h₂, h = h₁ ++ x :: h₂ → L.poss (g ++ h₁ ++ [x]) := by
  induction h generalizing g with
  | nil =>
    constructor
    · intro hg
      refine ⟨by rw [List.append_nil]; exact hg.symm, fun h₁ x h₂ h => ?_⟩
      cases h₁ <;> cases h
    · rintro ⟨rfl, _⟩
      show g = g ++ []
      rw [List.append_nil]
  | cons a h ih =>
    obtain ⟨e, y⟩ := a
    constructor
    · rintro ⟨s', ⟨rfl, hp⟩, hl⟩
      obtain ⟨ht, hall⟩ := (ih _).mp hl
      refine ⟨by rw [ht, List.append_assoc]; rfl, fun h₁ x h₂ heq => ?_⟩
      cases h₁ with
      | nil =>
        cases heq
        rw [List.append_nil]
        exact hp
      | cons b h₁ =>
        cases heq
        have := hall h₁ x h₂ rfl
        simpa [List.append_assoc] using this
    · rintro ⟨rfl, hall⟩
      have h0 := hall [] (e, y) h rfl
      rw [List.append_nil] at h0
      refine ⟨g ++ [(e, y)], ⟨rfl, h0⟩, (ih _).mpr ⟨by rw [List.append_assoc]; rfl, ?_⟩⟩
      intro h₁ x h₂ heq
      have := hall ((e, y) :: h₁) x h₂ (by rw [heq]; rfl)
      simpa [List.append_assoc] using this

/-- **생성 모형도 언제나 있다.** 같은 기록 법칙을, 처음에는 아무 차이도 없던
단 하나의 상태에서 출발하는 세계가 정확히 똑같이 낸다. -/
theorem creation_model (h : List (E × Y)) : L.poss h ↔ ∃ t, Lives L.creation [] h t := by
  constructor
  · intro hh
    refine ⟨h, (L.creation_lives [] h h).mpr ⟨rfl, fun h₁ x h₂ heq => ?_⟩⟩
    apply L.poss_prefix _ h₂
    rw [List.nil_append, List.append_assoc]
    exact heq ▸ hh
  · rintro ⟨t, ht⟩
    obtain ⟨_, hall⟩ := (L.creation_lives [] h t).mp ht
    rcases List.eq_nil_or_concat h with rfl | ⟨h₁, x, rfl⟩
    · exact L.nil
    · rw [List.concat_eq_append]
      exact hall h₁ x [] (by rw [List.concat_eq_append])

/-! ## 어느 세계에서 왔든 기록 법칙이 된다 -/

/-- 처음 상태가 여럿일 수 있는 결정론적 세계의 기록 법칙. -/
def ofMachine {S : Type} (M : Machine S E Y) (I : S → Prop) (hI : ∃ s, I s) : RecordLaw E Y where
  poss h := ∃ s, I s ∧ life M (h.map Prod.fst) s = h
  nil := by obtain ⟨s, hs⟩ := hI; exact ⟨s, hs, rfl⟩
  earlier h e y := by
    rintro ⟨s, hs, hl⟩
    refine ⟨s, hs, ?_⟩
    have key : ∀ (h g : List (E × Y)) (s : S),
        life M ((h ++ g).map Prod.fst) s = h ++ g → life M (h.map Prod.fst) s = h := by
      intro h g
      induction h with
      | nil => intro s _; rfl
      | cons x h ih =>
        intro s hs
        injection hs with h₁ h₂
        show (x.1, M.resp s x.1) :: life M (h.map Prod.fst) (M.step s x.1) = _
        rw [h₁, ih _ h₂]
    exact key h _ s hl
  goesOn h := by
    rintro ⟨s, hs, hl⟩ e
    have key : ∀ (h : List (E × Y)) (s : S), life M (h.map Prod.fst) s = h →
        ∃ y, life M ((h ++ [(e, y)]).map Prod.fst) s = h ++ [(e, y)] := by
      intro h
      induction h with
      | nil => intro s _; exact ⟨M.resp s e, rfl⟩
      | cons x h ih =>
        intro s hs
        injection hs with h₁ h₂
        obtain ⟨y, hy⟩ := ih _ h₂
        refine ⟨y, ?_⟩
        show (x.1, M.resp s x.1) :: life M ((h ++ [(e, y)]).map Prod.fst) (M.step s x.1) = _
        rw [h₁, hy]
        rfl
    obtain ⟨y, hy⟩ := key h s hl
    exact ⟨y, s, hs, hy⟩

/-- **한 번뿐인 생애들만으로는 발견과 생성을 가를 수 없다(결론).**
숨은 차이를 처음부터 가진 어떤 결정론적 사람들의 모임이든, 처음에는 아무 차이도 없던
한 상태에서 출발하는 세계가 똑같은 기록들을 낸다. -/
theorem discovery_has_creation_twin {S : Type} (M : Machine S E Y) (I : S → Prop)
    (hI : ∃ s, I s) (h : List (E × Y)) :
    (∃ s, I s ∧ life M (h.map Prod.fst) s = h) ↔
      ∃ t, Lives (ofMachine M I hI).creation [] h t :=
  (ofMachine M I hI).creation_model h

/-! ## 복제하면 갈린다 -/

/-- 발견 모형에서는 복제본 둘이 같은 경험에 언제나 똑같이 반응한다. -/
theorem copies_agree_in_discovery {S : Type} (M : Machine S E Y) (s copy : S) (hc : copy = s)
    (w : List E) : life M w copy = life M w s := by rw [hc]

/-- 생성 모형에서는, 답이 둘 이상 가능한 순간의 복제본 둘이 서로 다르게 반응할 수 있다. -/
theorem copies_can_differ_in_creation (h : List (E × Y)) (e : E) (y y' : Y) (hne : y ≠ y')
    (h₁ : L.poss (h ++ [(e, y)])) (h₂ : L.poss (h ++ [(e, y')])) :
    ∃ t t', L.creation h e y t ∧ L.creation h e y' t' ∧ t ≠ t' := by
  refine ⟨_, _, ⟨rfl, h₁⟩, ⟨rfl, h₂⟩, fun h => ?_⟩
  have := List.append_cancel_left h
  exact hne (congrArg Prod.snd (List.head_eq_of_cons_eq this))

end RecordLaw

/-! ## 발견으로 설명하는 값: 미리 적힌 답이 끝없이 필요하다 -/

/-- 상태가 하나뿐이고, 매번 두 반응이 모두 가능한 세계. -/
def coin : RecordLaw.Outcome Unit Unit Bool := fun _ _ _ _ => True

/-- 이 세계는 상태 하나만으로 모든 기록을 낸다. -/
theorem coin_lives (h : List (Unit × Bool)) : RecordLaw.Lives coin () h () := by
  induction h with
  | nil => rfl
  | cons x h ih => exact ⟨(), trivial, ih⟩

/-- 비둘기집: 값이 `l` 안에만 있으면 `l.length + 1`번 안에 같은 값이 두 번 나온다. -/
theorem repeats {S : Type} : ∀ (l : List S) (f : Nat → S), (∀ i, i ≤ l.length → f i ∈ l) →
    ∃ i j, i < j ∧ j ≤ l.length ∧ f i = f j := by
  intro l
  induction l with
  | nil => intro f hf; exact absurd (hf 0 (Nat.le_refl 0)) List.not_mem_nil
  | cons a l ih =>
    intro f hf
    have hlen : (a :: l).length = l.length + 1 := rfl
    by_cases h₁ : ∃ i, i ≤ l.length + 1 ∧ f i = a
    · obtain ⟨i₀, hi₀, hia⟩ := h₁
      by_cases h₂ : ∃ i, i ≤ l.length + 1 ∧ i ≠ i₀ ∧ f i = a
      · obtain ⟨i₁, hi₁, hne, hia'⟩ := h₂
        by_cases hlt : i₀ < i₁
        · exact ⟨i₀, i₁, hlt, by omega, hia.trans hia'.symm⟩
        · exact ⟨i₁, i₀, by omega, by omega, hia'.trans hia.symm⟩
      · -- `a`가 나온 자리를 건너뛰면 나머지는 모두 `l` 안에 있다.
        have hg : ∀ i, i ≤ l.length → f (if i < i₀ then i else i + 1) ∈ l := by
          intro i hi
          have hmem := hf (if i < i₀ then i else i + 1) (by rw [hlen]; split <;> omega)
          cases List.mem_cons.mp hmem with
          | inl h => exact absurd ⟨_, by split <;> omega, by split <;> omega, h⟩ h₂
          | inr h => exact h
        obtain ⟨i, j, hij, hj, he⟩ := ih (fun i => f (if i < i₀ then i else i + 1)) hg
        exact ⟨_, _, by split <;> split <;> omega, by rw [hlen]; split <;> omega, he⟩
    · have hg : ∀ i, i ≤ l.length → f i ∈ l := by
        intro i hi
        cases List.mem_cons.mp (hf i (by rw [hlen]; omega)) with
        | inl h => exact absurd ⟨i, by omega, h⟩ h₁
        | inr h => exact h
      obtain ⟨i, j, hij, hj, he⟩ := ih f hg
      exact ⟨i, j, hij, by rw [hlen]; omega, he⟩

/-- **발견의 값.** 숨은 상태가 `N`개뿐인 결정론적 사람은, 같은 작품을 되풀이해 겪으면서
`N`번 똑같이 반응한 뒤 처음으로 다르게 반응할 수 없다. 그래서 상태의 수에 상한을 두면
발견 모형은 한 생애의 기록으로도 반박될 수 있다. -/
theorem finite_discovery_refutable {S E Y : Type} (M : Machine S E Y) (l : List S)
    (hl : ∀ s, s ∈ l) (s : S) (e : E) {a b : Y} (hab : a ≠ b) :
    M.record (List.replicate l.length e ++ [e]) s ≠ List.replicate l.length a ++ [b] := by
  intro h
  let f : Nat → S := fun i => M.run (List.replicate i e) s
  have hrec : ∀ n, M.record (List.replicate n e ++ [e]) s =
      M.record (List.replicate n e) s ++ [M.resp (f n) e] := fun n => M.record_append _ _ s
  -- 앞의 `N`번은 모두 `a`, 마지막은 `b`.
  rw [hrec] at h
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [Machine.record_length]; simp)
  have hb : M.resp (f l.length) e = b := List.head_eq_of_cons_eq h₂
  have ha : ∀ n, M.record (List.replicate n e) s = List.replicate n a →
      ∀ i, i < n → M.resp (f i) e = a := by
    intro n
    induction n with
    | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
      intro hn i hi
      rw [List.replicate_succ', List.replicate_succ', hrec] at hn
      obtain ⟨h₃, h₄⟩ := List.append_inj hn (by rw [Machine.record_length]; simp)
      by_cases hin : i = n
      · subst hin; exact List.head_eq_of_cons_eq h₄
      · exact ih h₃ i (by omega)
  -- 같은 상태가 두 번 나오므로 마지막 상태는 이미 지나온 상태다.
  obtain ⟨i, j, hij, hj, he⟩ := repeats l f (fun i _ => hl _)
  have hshift : ∀ m, f (i + m) = f (j + m) := by
    intro m
    show M.run (List.replicate (i + m) e) s = M.run (List.replicate (j + m) e) s
    rw [← List.replicate_append_replicate, ← List.replicate_append_replicate,
      Machine.run_append, Machine.run_append]
    exact congrArg _ he
  have hlast := hshift (l.length - j)
  rw [show j + (l.length - j) = l.length by omega] at hlast
  have := ha l.length h₁ (i + (l.length - j)) (by omega)
  rw [hlast, hb] at this
  exact hab this.symm

end TasteQueue
