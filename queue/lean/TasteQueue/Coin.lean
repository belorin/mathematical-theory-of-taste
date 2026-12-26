import TasteQueue.Control

/-! # 동전을 던지는 사람

대기열 원고 `queue/claude-coin.md`의 형식 증명. 채택된 결과가 아니다.

동전은 면이 `M`개이고 면마다 나올 확률이 같다. 서로 다른 면이 같은 결과를 내도 되므로,
분모가 `M`인 분수로 적히는 확률은 무엇이든 이렇게 적을 수 있다.
확률은 실수로 적지 않고 "면을 늘어놓은 모든 열 가운데 몇 개인가"로 센다.
-/

namespace TasteQueue

/-! ## 동전의 크기를 재는 자 -/

section Ruler

variable {Y Z : Type} [DecidableEq Y] [DecidableEq Z]

/-- 한 순간의 반응을 면마다 하나씩 적은 것이 `r`일 때, 예측 `g`가 빗나가는 면의 수. -/
def misses (g : Y) : List Y → Nat
  | [] => 0
  | a :: r => (if a = g then 0 else 1) + misses g r

/-- 두 순간에서 반응을 하나씩 받을 때, 둘이 어긋나는 면의 짝의 수.
`clashes r r`은 같은 순간의 복제본 둘이 어긋나는 짝의 수다. -/
def clashes : List Y → List Y → Nat
  | [], _ => 0
  | a :: r, s => misses a s + clashes r s

theorem misses_le_length (g : Y) (r : List Y) : misses g r ≤ r.length := by
  induction r with
  | nil => exact Nat.le_refl 0
  | cons a r ih =>
    show (if a = g then 0 else 1) + misses g r ≤ r.length + 1
    split <;> omega

theorem clashes_le_misses (g : Y) (r s : List Y) :
    clashes r s ≤ r.length * misses g s + misses g r * s.length := by
  induction r with
  | nil => exact Nat.zero_le _
  | cons a r ih =>
    show misses a s + clashes r s ≤
      (r.length + 1) * misses g s + ((if a = g then 0 else 1) + misses g r) * s.length
    rw [Nat.add_mul, Nat.add_mul]
    have := misses_le_length a s
    by_cases h : a = g
    · subst h; simp only [ite_true]; omega
    · simp only [h, ite_false]; omega

/-- **둘이 어긋났다면, 하나의 답을 댄 예측자는 적어도 한쪽에서 틀렸다.**
무엇을 예측하든 빗나갈 확률은 복제본 둘이 어긋날 확률의 절반보다 작을 수 없다. -/
theorem copies_bound_every_guess (g : Y) (r : List Y) :
    clashes r r ≤ 2 * (r.length * misses g r) := by
  have := clashes_le_misses g r r
  rw [Nat.mul_comm (misses g r)] at this
  omega

theorem exists_guess (r s : List Y) (hr : r ≠ []) :
    ∃ g, g ∈ r ∧ r.length * misses g s ≤ clashes r s := by
  induction r with
  | nil => exact absurd rfl hr
  | cons a r ih =>
    cases r with
    | nil => exact ⟨a, List.mem_cons_self .., by simp [clashes]⟩
    | cons b r =>
      obtain ⟨g, hg, hle⟩ := ih (List.cons_ne_nil _ _)
      by_cases h : misses a s ≤ misses g s
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        show ((b :: r).length + 1) * misses a s ≤ misses a s + clashes (b :: r) s
        have := Nat.mul_le_mul_left (b :: r).length h
        rw [Nat.add_mul]; omega
      · refine ⟨g, List.mem_cons_of_mem _ hg, ?_⟩
        show ((b :: r).length + 1) * misses g s ≤ misses a s + clashes (b :: r) s
        rw [Nat.add_mul]; omega

/-- **다른 복제본의 답을 베끼는 예측자가 빗나갈 확률이 바로 어긋남이다.**
그러므로 그보다 못하지 않은 예측이 있다. -/
theorem some_guess_is_good (r : List Y) (hr : r ≠ []) :
    ∃ g, g ∈ r ∧ r.length * misses g r ≤ clashes r r :=
  exists_guess r r hr

/-- 반응을 거칠게 묶어 보면 어긋남은 늘지 않는다. -/
theorem coarse_never_clashes_more (f : Y → Z) (r s : List Y) :
    clashes (r.map f) (s.map f) ≤ clashes r s := by
  have hm : ∀ (a : Y) (s : List Y), misses (f a) (s.map f) ≤ misses a s := by
    intro a s
    induction s with
    | nil => exact Nat.le_refl 0
    | cons b s ih =>
      show (if f b = f a then 0 else 1) + misses (f a) (s.map f) ≤
        (if b = a then 0 else 1) + misses a s
      by_cases h : b = a
      · subst h; simp only [ite_true]; omega
      · simp only [h, ite_false]; split <;> omega
  induction r with
  | nil => exact Nat.le_refl 0
  | cons a r ih => exact Nat.add_le_add (hm a s) ih

/-! ### 다시 묻기와 '같은 순간'의 눈금 -/

/-- `s`에서 `a`가 나오는 면의 수. -/
def hits (a : Y) : List Y → Nat
  | [] => 0
  | b :: s => (if b = a then 1 else 0) + hits a s

/-- 두 순간의 반응이 일치하는 면의 짝의 수. -/
def agrees : List Y → List Y → Nat
  | [], _ => 0
  | a :: r, s => hits a s + agrees r s

theorem misses_add_hits (a : Y) (s : List Y) : misses a s + hits a s = s.length := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    show (if b = a then 0 else 1) + misses a s + ((if b = a then 1 else 0) + hits a s) =
      s.length + 1
    split <;> omega

theorem clashes_add_agrees (r s : List Y) : clashes r s + agrees r s = r.length * s.length := by
  induction r with
  | nil => simp [clashes, agrees]
  | cons a r ih =>
    show misses a s + clashes r s + (hits a s + agrees r s) = (r.length + 1) * s.length
    have := misses_add_hits a s
    rw [Nat.add_mul]; omega

theorem hits_filter {a y : Y} (h : a ≠ y) (s : List Y) :
    hits a (s.filter (· ≠ y)) = hits a s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    by_cases hb : b = y
    · subst hb
      rw [List.filter_cons_of_neg (by simp)]
      show _ = (if b = a then 1 else 0) + hits a s
      rw [if_neg (Ne.symm h), ih, Nat.zero_add]
    · rw [List.filter_cons_of_pos (by simpa using hb)]
      show (if b = a then 1 else 0) + hits a (s.filter (· ≠ y)) = _
      rw [ih]; rfl

/-- 반응 하나 `y`를 떼어 세고 나머지를 따로 센다. -/
theorem agrees_split (y : Y) (r s : List Y) :
    agrees r s = hits y r * hits y s + agrees (r.filter (· ≠ y)) (s.filter (· ≠ y)) := by
  induction r with
  | nil => simp [agrees, hits]
  | cons a r ih =>
    show hits a s + agrees r s = ((if a = y then 1 else 0) + hits y r) * hits y s + _
    by_cases h : a = y
    · subst h
      rw [List.filter_cons_of_neg (by simp), if_pos rfl, Nat.add_mul, ih]; omega
    · rw [List.filter_cons_of_pos (by simpa using h), if_neg h, Nat.zero_add]
      show _ = _ + (hits a (s.filter (· ≠ y)) + agrees (r.filter (· ≠ y)) (s.filter (· ≠ y)))
      rw [hits_filter h, ih]; omega

theorem two_mul_le_squares (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  have key : ∀ a k : Nat, 2 * (a * (a + k)) ≤ a * a + (a + k) * (a + k) := by
    intro a k
    have : (a + k) * (a + k) = a * a + a * k + (a * k + k * k) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm k a]
    rw [this, Nat.mul_add]; omega
  cases Nat.le_total a b with
  | inl h => obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; exact key a k
  | inr h =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have := key b k
    rw [Nat.mul_comm b] at this; omega

theorem agrees_le (n : Nat) : ∀ r s : List Y, r.length ≤ n →
    2 * agrees r s ≤ agrees r r + agrees s s := by
  induction n with
  | zero =>
    intro r s h
    cases r with
    | nil => simp [agrees]
    | cons _ _ => exact absurd h (Nat.not_succ_le_zero _)
  | succ n ih =>
    intro r s h
    cases r with
    | nil => simp [agrees]
    | cons y r =>
      have hlen : ((y :: r).filter (· ≠ y)).length ≤ n := by
        rw [List.filter_cons_of_neg (by simp)]
        have := List.length_filter_le (· ≠ y) r
        have : r.length + 1 ≤ n + 1 := h
        omega
      have h₁ := ih ((y :: r).filter (· ≠ y)) (s.filter (· ≠ y)) hlen
      have h₂ := two_mul_le_squares (hits y (y :: r)) (hits y s)
      rw [agrees_split y (y :: r) s, agrees_split y (y :: r) (y :: r), agrees_split y s s]
      omega

/-- **다시 묻기는 위쪽 한계를 준다.** 서로 다른 두 순간에서 따로따로 받은 답이 어긋날 확률은,
두 순간 각각의 어긋남을 평균한 것보다 작지 않다. -/
theorem asking_again (r s : List Y) (h : r.length = s.length) :
    clashes r r + clashes s s ≤ 2 * clashes r s := by
  have h₀ := agrees_le r.length r s (Nat.le_refl _)
  have h₁ := clashes_add_agrees r r
  have h₂ := clashes_add_agrees s s
  have h₃ := clashes_add_agrees r s
  rw [← h] at h₂ h₃
  omega

theorem misses_append (a : Y) (s t : List Y) : misses a (s ++ t) = misses a s + misses a t := by
  induction s with
  | nil => simp [misses]
  | cons b s ih =>
    show (if b = a then 0 else 1) + misses a (s ++ t) = (if b = a then 0 else 1) + misses a s + _
    rw [ih, Nat.add_assoc]

theorem clashes_append_left (r r' s : List Y) :
    clashes (r ++ r') s = clashes r s + clashes r' s := by
  induction r with
  | nil => simp [clashes]
  | cons a r ih =>
    show misses a s + clashes (r ++ r') s = misses a s + clashes r s + _
    rw [ih, Nat.add_assoc]

theorem clashes_append_right (r s s' : List Y) :
    clashes r (s ++ s') = clashes r s + clashes r s' := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    show misses a (s ++ s') + clashes r (s ++ s') = misses a s + clashes r s + (misses a s' + _)
    rw [ih, misses_append]; omega

/-- 순간마다 복제본 둘이 어긋나는 짝의 수를 모두 더한 값. -/
def ownClashes : List (List Y) → Nat
  | [] => 0
  | r :: A => clashes r r + ownClashes A

theorem clashes_flatten {M : Nat} (A B : List (List Y)) (hA : ∀ r ∈ A, r.length = M)
    (hB : ∀ s ∈ B, s.length = M) :
    B.length * ownClashes A + A.length * ownClashes B ≤ 2 * clashes A.flatten B.flatten := by
  have single : ∀ (r : List Y) (B : List (List Y)), r.length = M → (∀ s ∈ B, s.length = M) →
      B.length * clashes r r + ownClashes B ≤ 2 * clashes r B.flatten := by
    intro r B hr
    induction B with
    | nil => intro _; simp [ownClashes]
    | cons s B ih =>
      intro hB
      have h₁ := ih fun s hs => hB s (List.mem_cons_of_mem _ hs)
      have h₂ := asking_again r s (hr.trans (hB s (List.mem_cons_self ..)).symm)
      show (B.length + 1) * clashes r r + (clashes s s + ownClashes B) ≤ _
      rw [List.flatten_cons, clashes_append_right, Nat.add_mul]; omega
  induction A with
  | nil => simp [ownClashes]
  | cons r A ih =>
    have h₁ := ih fun r hr => hA r (List.mem_cons_of_mem _ hr)
    have h₂ := single r B (hA r (List.mem_cons_self ..)) hB
    show B.length * (clashes r r + ownClashes A) + (A.length + 1) * ownClashes B ≤ _
    rw [List.flatten_cons, clashes_append_left, Nat.mul_add, Nat.add_mul]; omega

/-- **'같은 순간'을 더 촘촘히 정할수록 동전은 줄어들 뿐 늘지 않는다.**
굵은 순간 하나를 촘촘한 순간 `A.length`개로 나누면, 나눈 뒤의 어긋남을 평균한 것은
나누기 전의 어긋남을 넘지 못한다. (양변을 `(A.length * M)²`으로 나누면 확률의 말이 된다.) -/
theorem finer_moment_smaller_coin {M : Nat} (A : List (List Y)) (hA : ∀ r ∈ A, r.length = M) :
    A.length * ownClashes A ≤ clashes A.flatten A.flatten := by
  have := clashes_flatten A A hA hA
  omega

end Ruler

/-! ## 동전을 던지는 사람의 생애 -/

/-- `0`부터 `n - 1`까지 더하기. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_le {f g : Nat → Nat} : ∀ n, (∀ c, c < n → f c ≤ g c) → sumTo n f ≤ sumTo n g
  | 0, _ => Nat.le_refl 0
  | n + 1, h => Nat.add_le_add (sumTo_le n fun c hc => h c (Nat.lt_succ_of_lt hc))
      (h n (Nat.lt_succ_self n))

theorem sumTo_lt {f g : Nat → Nat} : ∀ n, (∀ c, c < n → f c ≤ g c) →
    (∃ c, c < n ∧ f c < g c) → sumTo n f < sumTo n g
  | 0, _, ⟨_, hc, _⟩ => absurd hc (Nat.not_lt_zero _)
  | n + 1, h, ⟨c, hc, hlt⟩ => by
    have hn := h n (Nat.lt_succ_self n)
    have hrest := fun c (hc : c < n) => h c (Nat.lt_succ_of_lt hc)
    show sumTo n f + f n < sumTo n g + g n
    by_cases hcn : c = n
    · subst hcn; have := sumTo_le c hrest; omega
    · have := sumTo_lt n hrest ⟨c, by omega, hlt⟩; omega

theorem sumTo_const (n b : Nat) : sumTo n (fun _ => b) = n * b := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => show sumTo n (fun _ => b) + b = _; rw [ih, Nat.add_mul, Nat.one_mul]

theorem sumTo_mul (n b : Nat) (f : Nat → Nat) : sumTo n (fun c => f c * b) = sumTo n f * b := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    show sumTo n (fun c => f c * b) + f n * b = (sumTo n f + f n) * b
    rw [ih, Nat.add_mul]

namespace Intervention

variable {S O : Type}

/-- 세계 `W`에 사는 동전. 면마다 될 수 있는 상태를 하나 고르고, 될 수 있는 상태는 모두 어떤 면에선가 나온다.
면의 수와 나누는 방법은 마음대로이므로, 될 수 있는 상태마다 확률이 양수인 (분수) 확률을 모두 담는다. -/
structure Coin (W : Intervention S O) where
  faces : Nat
  step : S → O → Nat → S
  lawful : ∀ s o c, c < faces → W.out s o (step s o c)
  full : ∀ s o t, W.out s o t → ∃ c, c < faces ∧ step s o c = t

namespace Coin

variable {W : Intervention S O} (C : Coin W)

open Classical in
/-- `n`번 던지는 동안 한 번도 `T`를 벗어나지 않는 면의 열의 수. 모든 열은 `faces ^ n`개다.
제어자의 정책 `π`는 지금까지 나온 면을 모두 보고 다음 제안을 고른다(그러면 지금까지의 상태도 모두 안다). -/
noncomputable def stays (T : S → Prop) : Nat → (List Nat → O) → S → Nat
  | 0, _, s => if T s then 1 else 0
  | n + 1, π, s =>
    if T s then sumTo C.faces fun c => stays T n (fun h => π (c :: h)) (C.step s (π []) c) else 0

/-- 확률 1로 언젠가 `T`를 벗어난다: 끝까지 `T` 안에 있는 열의 비율이 0으로 간다. -/
def LeavesSurely (T : S → Prop) (π : List Nat → O) (s : S) : Prop :=
  ∀ m, ∃ n, m * C.stays T n π s ≤ C.faces ^ n

/-- 확률 1로 영영 `T`에 머문다: 어느 때까지든 모든 열이 `T` 안에 있다. -/
def StaysForever (T : S → Prop) (π : List Nat → O) (s : S) : Prop :=
  ∀ n, C.stays T n π s = C.faces ^ n

theorem stays_out {T : S → Prop} {s : S} (h : ¬ T s) (n : Nat) (π : List Nat → O) :
    C.stays T n π s = 0 := by
  cases n <;> exact if_neg h

theorem stays_zero {T : S → Prop} {s : S} (h : T s) (π : List Nat → O) : C.stays T 0 π s = 1 :=
  if_pos h

theorem stays_succ {T : S → Prop} {s : S} (h : T s) (n : Nat) (π : List Nat → O) :
    C.stays T (n + 1) π s =
      sumTo C.faces fun c => C.stays T n (fun h => π (c :: h)) (C.step s (π []) c) := if_pos h

theorem stays_le (T : S → Prop) : ∀ n π s, C.stays T n π s ≤ C.faces ^ n := by
  intro n
  induction n with
  | zero =>
    intro π s
    by_cases h : T s
    · exact Nat.le_of_eq (if_pos h)
    · rw [C.stays_out h]; exact Nat.zero_le _
  | succ n ih =>
    intro π s
    by_cases h : T s
    · rw [C.stays_succ h, Nat.pow_succ, Nat.mul_comm, ← sumTo_const]
      exact sumTo_le _ fun c _ => ih _ _
    · rw [C.stays_out h]; exact Nat.zero_le _

/-- 안에 남아 있는 비율은 시간이 갈수록 늘지 않는다. 그래서 `LeavesSurely`는
"비율이 0으로 간다"와 같은 말이다. -/
theorem stays_shrinks (T : S → Prop) : ∀ n π s, C.stays T (n + 1) π s ≤ C.stays T n π s * C.faces := by
  intro n
  induction n with
  | zero =>
    intro π s
    by_cases h : T s
    · have := C.stays_le T 1 π s
      rw [Nat.pow_one] at this
      rw [C.stays_zero h, Nat.one_mul]; exact this
    · rw [C.stays_out h]; exact Nat.zero_le _
  | succ n ih =>
    intro π s
    by_cases h : T s
    · rw [C.stays_succ h, C.stays_succ h, ← sumTo_mul]
      exact sumTo_le _ fun c _ => ih _ _
    · rw [C.stays_out h]; exact Nat.zero_le _

end Coin

/-! ### 붙잡아 둘 수 있는 구석 -/

/-- 붙잡아 둘 수 있는 구석: 안에 있는 사람마다, 무슨 일이 일어나도 안에 남게 되는 제안이 있다.
`Guardable`이 "어떤 제안에도 남는 길이 하나는 있다"인 것과 견주어 보라. -/
def Held (W : Intervention S O) (K : S → Prop) : Prop :=
  ∀ s, K s → ∃ o, ∀ t, W.out s o t → K t

/-- 당사자가 무엇을 권받든 유한 번 안에 `T`를 떠날 수 있다. -/
inductive Leaks (W : Intervention S O) (T : S → Prop) : S → Prop
  | out {s : S} : ¬ T s → Leaks W T s
  | step {s : S} (g : O → S) : (∀ o, W.out s o (g o)) → (∀ o, Leaks W T (g o)) → Leaks W T s

/-- 떠날 수 없다는 사실은 언제나 `T` 안의 붙잡아 둘 수 있는 구석 하나로 증명된다. -/
theorem not_leaks_iff_held (W : Intervention S O) (T : S → Prop) (p : S) :
    ¬ Leaks W T p ↔ ∃ K : S → Prop, K p ∧ (∀ s, K s → T s) ∧ Held W K := by
  constructor
  · intro h
    refine ⟨fun s => ¬ Leaks W T s, h, fun s hs => Classical.byContradiction fun ht => hs (.out ht),
      fun s hs => Classical.byContradiction fun hno => ?_⟩
    have hex : ∀ o, ∃ t, W.out s o t ∧ Leaks W T t := by
      intro o
      apply Classical.byContradiction
      intro ho
      exact hno ⟨o, fun t ht hl => ho ⟨t, ht, hl⟩⟩
    exact hs (.step (fun o => Classical.choose (hex o))
      (fun o => (Classical.choose_spec (hex o)).1) fun o => (Classical.choose_spec (hex o)).2)
  · rintro ⟨K, hp, hT, hK⟩ h
    have : ∀ s, Leaks W T s → ¬ K s := by
      intro s hs
      induction hs with
      | out ht => exact fun hk => ht (hT _ hk)
      | step g hg _ ih =>
        intro hk
        obtain ⟨o, ho⟩ := hK _ hk
        exact ih o (ho _ (hg o))
    exact this p h hp

/-- 지금까지 나온 면으로 지금의 상태를 따라가며, 언제나 규칙 `f`대로 권하는 정책. -/
def Coin.track {W : Intervention S O} (C : Coin W) (f : S → O) : S → List Nat → O
  | s, [] => f s
  | s, c :: h => track C f (C.step s (f s) c) h

theorem Held.stays {W : Intervention S O} {K T : S → Prop} {f : S → O}
    (hf : ∀ s, K s → ∀ t, W.out s (f s) t → K t) (hT : ∀ s, K s → T s) (C : Coin W) :
    ∀ n s, K s → C.stays T n (C.track f s) s = C.faces ^ n := by
  intro n
  induction n with
  | zero => intro s hs; exact if_pos (hT s hs)
  | succ n ih =>
    intro s hs
    rw [C.stays_succ (hT s hs), Nat.pow_succ, Nat.mul_comm, ← sumTo_const]
    refine Nat.le_antisymm (sumTo_le _ fun c hc => ?_) (sumTo_le _ fun c hc => ?_)
    · exact Nat.le_of_eq (ih _ (hf s hs _ (C.lawful s (f s) c hc)))
    · exact Nat.le_of_eq (ih _ (hf s hs _ (C.lawful s (f s) c hc))).symm

theorem Leaks.some_leave {W : Intervention S O} {T : S → Prop} {p : S} (h : Leaks W T p)
    (C : Coin W) : ∀ π, ∃ n, C.stays T n π p < C.faces ^ n := by
  induction h with
  | out ht => exact fun π => ⟨0, by rw [C.stays_out ht]; exact Nat.one_pos⟩
  | @step s g hg _ ih =>
    intro π
    obtain ⟨c, hc, hstep⟩ := C.full s (π []) _ (hg (π []))
    obtain ⟨n, hn⟩ := ih (π []) (fun h => π (c :: h))
    refine ⟨n + 1, ?_⟩
    by_cases ht : T s
    · rw [C.stays_succ ht, Nat.pow_succ, Nat.mul_comm, ← sumTo_const]
      refine sumTo_lt _ (fun c _ => C.stays_le T n _ _) ⟨c, hc, ?_⟩
      rw [hstep]; exact hn
    · rw [C.stays_out ht]; exact Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hc)

/-- **머물게 하기.** 동전을 던지는 사람을 확률 1로 `T`에 머물게 할 수 있다는 것은,
`T` 안에 붙잡아 둘 수 있는 구석이 있고 그가 거기 있다는 것과 같다.
오른쪽에는 동전이 나오지 않는다. 확률의 크기는 이 판정을 바꾸지 않는다. -/
theorem coin_stays_iff {W : Intervention S O} (C : Coin W) (T : S → Prop) (p : S) :
    (∃ π, C.StaysForever T π p) ↔
      ∃ K : S → Prop, K p ∧ (∀ s, K s → T s) ∧ Held W K := by
  constructor
  · rintro ⟨π, hπ⟩
    refine (not_leaks_iff_held W T p).mp fun h => ?_
    obtain ⟨n, hn⟩ := h.some_leave C π
    exact absurd (hπ n) (Nat.ne_of_lt hn)
  · rintro ⟨K, hp, hT, hK⟩
    obtain ⟨o₀, _⟩ := hK p hp
    have hex : ∀ s, ∃ o, K s → ∀ t, W.out s o t → K t := by
      intro s
      by_cases hs : K s
      · obtain ⟨o, ho⟩ := hK s hs; exact ⟨o, fun _ => ho⟩
      · exact ⟨o₀, fun h => absurd h hs⟩
    exact ⟨C.track (fun s => Classical.choose (hex s)) p, fun n =>
      Held.stays (fun s hs => Classical.choose_spec (hex s) hs) hT C n p hp⟩

/-! 고르는 사람에게도 판정은 같다. -/

/-- 목록의 마지막 상태. 목록이 비었으면 `d`. -/
def lastOr : S → List S → S
  | d, [] => d
  | _, a :: l => lastOr a l

theorem lastOr_hist : ∀ (n : Nat) (x : Nat → S) (d : S), lastOr d (hist x n) = x n := by
  intro n
  induction n with
  | zero => intro x d; rfl
  | succ n ih => intro x d; exact ih (fun k => x (k + 1)) (x 0)

theorem Leaks.some_life {W : Intervention S O} {T : S → Prop} {p : S} (h : Leaks W T p) :
    ∀ π : Policy S O, ∃ x : Nat → S, x 0 = p ∧ Follows W π x ∧ ∃ n, ¬ T (x n) := by
  induction h with
  | @out s ht =>
    intro π
    let d : S → O → S := fun s o => Classical.choose (W.nonempty s o)
    have hd : ∀ s o, W.out s o (d s o) := fun s o => Classical.choose_spec (W.nonempty s o)
    exact ⟨play d π s, rfl, fun n =>
      (play_spec (X := fun _ => True) hd (fun _ _ _ => trivial) n π s trivial).2, 0, ht⟩
  | @step s g hg _ ih =>
    intro π
    obtain ⟨x, h0, hx, n, hn⟩ := ih (π [s]) (fun h => π (s :: h))
    refine ⟨fun k => match k with | 0 => s | k + 1 => x k, rfl, fun k => ?_, n + 1, hn⟩
    cases k with
    | zero =>
      show W.out s (π [s]) (x 0)
      rw [h0]; exact hg _
    | succ k => exact hx k

/-- **머무는 일에서 동전은 선택과 똑같이 강하다.** 무엇을 고를지 모르는 사람을 `T`에 붙잡아 둘 수 있는
조건은, 동전을 던지는 사람을 확률 1로 붙잡아 둘 수 있는 조건(`coin_stays_iff`)과 글자까지 같다. -/
theorem will_stays_iff (W : Intervention S O) (T : S → Prop) (p : S) :
    (∃ π : Policy S O, ∀ x : Nat → S, x 0 = p → Follows W π x → ∀ n, T (x n)) ↔
      ∃ K : S → Prop, K p ∧ (∀ s, K s → T s) ∧ Held W K := by
  constructor
  · rintro ⟨π, hπ⟩
    refine (not_leaks_iff_held W T p).mp fun h => ?_
    obtain ⟨x, h0, hx, n, hn⟩ := h.some_life π
    exact hn (hπ x h0 hx n)
  · rintro ⟨K, hp, hT, hK⟩
    obtain ⟨o₀, _⟩ := hK p hp
    have hex : ∀ s, ∃ o, K s → ∀ t, W.out s o t → K t := by
      intro s
      by_cases hs : K s
      · obtain ⟨o, ho⟩ := hK s hs; exact ⟨o, fun _ => ho⟩
      · exact ⟨o₀, fun h => absurd h hs⟩
    refine ⟨fun h => Classical.choose (hex (lastOr p h)), fun x h0 hx n => hT _ ?_⟩
    induction n with
    | zero => rw [h0]; exact hp
    | succ n ih =>
      have h₁ : W.out (x n) (Classical.choose (hex (lastOr p (hist x n)))) (x (n + 1)) := hx n
      rw [lastOr_hist] at h₁
      exact Classical.choose_spec (hex (x n)) ih _ h₁

/-! ### 한 번이면 되는 쪽이 이긴다 -/

/-- `n`번 안에 떠날 수 있다. -/
def LeaksIn (W : Intervention S O) (T : S → Prop) : Nat → S → Prop
  | 0, s => ¬ T s
  | n + 1, s => ¬ T s ∨ ∀ o, ∃ t, W.out s o t ∧ LeaksIn W T n t

theorem LeaksIn.succ {W : Intervention S O} {T : S → Prop} :
    ∀ {n : Nat} {s : S}, LeaksIn W T n s → LeaksIn W T (n + 1) s := by
  intro n
  induction n with
  | zero => intro s h; exact .inl h
  | succ n ih =>
    intro s h
    cases h with
    | inl h => exact .inl h
    | inr h => exact .inr fun o => (h o).imp fun t ht => ⟨ht.1, ih ht.2⟩

theorem LeaksIn.mono {W : Intervention S O} {T : S → Prop} {n m : Nat} {s : S} (hnm : n ≤ m)
    (h : LeaksIn W T n s) : LeaksIn W T m s := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- 상태가 유한하고 어디서든 떠날 수 있으면, 모두에게 통하는 횟수가 하나 있다. -/
theorem leaks_uniformly {W : Intervention S O} {T : S → Prop} (l : List S) (hl : ∀ s, s ∈ l)
    (h : ∀ s, Leaks W T s) : ∃ n, ∀ s, LeaksIn W T n s := by
  have bound : ∀ l : List S, ∃ N, ∀ s ∈ l, (∃ n, LeaksIn W T n s) → LeaksIn W T N s := by
    intro l
    induction l with
    | nil => exact ⟨0, fun s hs => absurd hs List.not_mem_nil⟩
    | cons a l ih =>
      obtain ⟨N, hN⟩ := ih
      by_cases ha : ∃ n, LeaksIn W T n a
      · obtain ⟨n, hn⟩ := ha
        refine ⟨N + n, fun s hs hex => ?_⟩
        cases List.mem_cons.mp hs with
        | inl h => subst h; exact hn.mono (Nat.le_add_left ..)
        | inr h => exact (hN s h hex).mono (Nat.le_add_right ..)
      · refine ⟨N, fun s hs hex => ?_⟩
        cases List.mem_cons.mp hs with
        | inl h => subst h; exact absurd hex ha
        | inr h => exact hN s h hex
  obtain ⟨N, hN⟩ := bound l
  refine ⟨N, fun s => ?_⟩
  induction h s with
  | @out s ht => exact LeaksIn.mono (Nat.zero_le N) ht
  | @step s g hg _ ih =>
    exact hN s (hl s) ⟨N + 1, .inr fun o => ⟨g o, hg o, ih o⟩⟩

theorem LeaksIn.some_leave {W : Intervention S O} {T : S → Prop} (C : Coin W) :
    ∀ n s, LeaksIn W T n s → ∀ π, C.stays T n π s < C.faces ^ n := by
  intro n
  induction n with
  | zero => intro s h π; rw [C.stays_out h]; exact Nat.one_pos
  | succ n ih =>
    intro s h π
    have hpos : 0 < C.faces := by
      obtain ⟨t, ht⟩ := W.nonempty s (π [])
      obtain ⟨c, hc, _⟩ := C.full _ _ _ ht
      omega
    by_cases ht : T s
    · cases h with
      | inl h => exact absurd ht h
      | inr h =>
        obtain ⟨t, hout, hl⟩ := h (π [])
        obtain ⟨c, hc, hstep⟩ := C.full s (π []) t hout
        rw [C.stays_succ ht, Nat.pow_succ, Nat.mul_comm, ← sumTo_const]
        refine sumTo_lt _ (fun c _ => C.stays_le T n _ _) ⟨c, hc, ?_⟩
        rw [hstep]; exact ih t hl _
    · rw [C.stays_out ht]; exact Nat.pow_pos hpos

theorem Coin.stays_add {W : Intervention S O} (C : Coin W) {T : S → Prop} {b B : Nat}
    (hB : ∀ π s, C.stays T b π s ≤ B) :
    ∀ a π s, C.stays T (a + b) π s ≤ C.stays T a π s * B := by
  intro a
  induction a with
  | zero =>
    intro π s
    rw [Nat.zero_add]
    by_cases h : T s
    · rw [C.stays_zero h, Nat.one_mul]; exact hB π s
    · rw [C.stays_out h]; exact Nat.zero_le _
  | succ a ih =>
    intro π s
    rw [Nat.succ_add]
    by_cases h : T s
    · rw [C.stays_succ h, C.stays_succ h, ← sumTo_mul]
      exact sumTo_le _ fun c _ => ih _ _
    · rw [C.stays_out h]; exact Nat.zero_le _

/-- 조금이라도 줄어드는 비율은 되풀이하면 얼마든지 작아진다. -/
theorem shrink_to_nothing (B m : Nat) : ∃ k, m * B ^ k ≤ (B + 1) ^ k := by
  cases Nat.eq_zero_or_pos B with
  | inl h => subst h; exact ⟨1, by simp⟩
  | inr hpos =>
    have grow : ∀ k, (B + k) * B ^ k ≤ B * (B + 1) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h₁ : (B + (k + 1)) * B ≤ (B + k) * (B + 1) := by
          rw [Nat.mul_add (B + k) B 1, ← Nat.add_assoc, Nat.add_mul (B + k) 1 B]; omega
        calc (B + (k + 1)) * B ^ (k + 1)
            = (B + (k + 1)) * B * B ^ k := by
              rw [Nat.pow_succ, Nat.mul_comm (B ^ k) B, Nat.mul_assoc]
          _ ≤ (B + k) * (B + 1) * B ^ k := Nat.mul_le_mul_right _ h₁
          _ = (B + k) * B ^ k * (B + 1) := by
              rw [Nat.mul_assoc, Nat.mul_comm (B + 1), ← Nat.mul_assoc]
          _ ≤ B * (B + 1) ^ k * (B + 1) := Nat.mul_le_mul_right _ ih
          _ = B * (B + 1) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
    refine ⟨m * B, Nat.le_of_mul_le_mul_left ?_ hpos⟩
    calc B * (m * B ^ (m * B)) = m * B * B ^ (m * B) := by
          rw [← Nat.mul_assoc, Nat.mul_comm B m]
      _ ≤ (B + m * B) * B ^ (m * B) := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
      _ ≤ B * (B + 1) ^ (m * B) := grow _

/-- **새는 곳이 남아 있으면 언젠가 샌다.** 상태가 유한하고 `T` 안에 붙잡아 둘 수 있는 구석이 하나도
없으면, 어떤 정책 앞에서도 동전을 던지는 사람은 확률 1로 언젠가 `T`를 벗어난다.
`n`번씩 `k`묶음을 던지는 동안 내내 `T`에 있을 확률은 `(1 - 1/faces^n)^k`을 넘지 못한다. -/
theorem coin_leaves {W : Intervention S O} (l : List S) (hl : ∀ s, s ∈ l) (T : S → Prop)
    (h : ∀ K : S → Prop, (∀ s, K s → T s) → Held W K → ∀ s, ¬ K s) (C : Coin W) :
    ∃ n, (∀ k π s, C.stays T (n * k) π s ≤ (C.faces ^ n - 1) ^ k) ∧
      ∀ π s, C.LeavesSurely T π s := by
  have hleak : ∀ s, Leaks W T s := by
    intro s
    apply Classical.byContradiction
    intro hs
    obtain ⟨K, hp, hT, hK⟩ := (not_leaks_iff_held W T s).mp hs
    exact h K hT hK s hp
  obtain ⟨n, hn⟩ := leaks_uniformly l hl hleak
  have hlt := fun π s => LeaksIn.some_leave C n s (hn s) π
  have hbound : ∀ k π s, C.stays T (n * k) π s ≤ (C.faces ^ n - 1) ^ k := by
    intro k
    induction k with
    | zero => intro π s; exact C.stays_le T 0 π s
    | succ k ih =>
      intro π s
      rw [Nat.mul_succ, Nat.pow_succ]
      exact Nat.le_trans
        (C.stays_add (fun π s => Nat.le_sub_one_of_lt (hlt π s)) (n * k) π s)
        (Nat.mul_le_mul_right _ (ih π s))
  refine ⟨n, hbound, fun π s m => ?_⟩
  obtain ⟨k, hk⟩ := shrink_to_nothing (C.faces ^ n - 1) m
  refine ⟨n * k, Nat.le_trans (Nat.mul_le_mul_left m (hbound k π s)) ?_⟩
  have hpos : 0 < C.faces ^ n := Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt π s)
  rw [Nat.pow_mul]
  rwa [Nat.sub_add_cancel hpos] at hk

/-! ### 들르게 하기 -/

/-- 제어자가 규칙 `f`를 정해 두면 제안이 하나뿐인 세계가 된다. -/
def under (W : Intervention S O) (f : S → O) : Intervention S Unit where
  out s _ t := W.out s (f s) t
  nonempty s _ := W.nonempty s (f s)

/-- 같은 동전을 그 세계에서 본 것. -/
def Coin.under {W : Intervention S O} (C : Coin W) (f : S → O) : Coin (W.under f) where
  faces := C.faces
  step s _ c := C.step s (f s) c
  lawful s _ c hc := C.lawful s (f s) c hc
  full s _ t ht := C.full s (f s) t ht

theorem Coin.stays_under {W : Intervention S O} (C : Coin W) (f : S → O) (T : S → Prop) :
    ∀ n s π, (C.under f).stays T n π s = C.stays T n (C.track f s) s := by
  intro n
  induction n with
  | zero => intro s π; rfl
  | succ n ih =>
    intro s π
    by_cases h : T s
    · rw [Coin.stays_succ _ h, Coin.stays_succ _ h]
      exact congrArg (sumTo C.faces) (funext fun c => ih (C.step s (f s) c) _)
    · rw [Coin.stays_out _ h, Coin.stays_out _ h]

theorem least (P : Nat → Prop) (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  apply Classical.byContradiction
  intro hno
  have : ∀ n, ∀ m, m ≤ n → ¬ P m := by
    intro n
    induction n with
    | zero =>
      intro m hm hp
      cases Nat.le_zero.mp hm
      exact hno ⟨0, hp, fun _ _ => Nat.zero_le _⟩
    | succ n ih =>
      intro m hm hp
      by_cases hmn : m ≤ n
      · exact ih m hmn hp
      · have : m = n + 1 := by omega
        subst this
        exact hno ⟨n + 1, hp, fun k hk => Classical.byContradiction fun hlt =>
          ih k (by omega) hk⟩
  obtain ⟨n, hn⟩ := h
  exact this n n (Nat.le_refl n) hn

/-- `X` 밖으로 새지 않는 제안만 써서 `n`번 안에 `Q`에 이르는 길이 있다. -/
def SafeNear (W : Intervention S O) (Q X : S → Prop) : Nat → S → Prop
  | 0, s => Q s
  | n + 1, s => Q s ∨ ∃ o, (∀ t, W.out s o t → X t) ∧ ∃ t, W.out s o t ∧ SafeNear W Q X n t

/-- 되돌릴 수 없는 갈림을 피하며 `Q`로 갈 길이 늘 남아 있는 구역 `X`에서는, 지금 상태만 보는 규칙 하나가
동전을 던지는 사람을 누구든 확률 1로 `Q`에 들르게 한다. 규칙은 동전의 확률을 몰라도 된다. -/
theorem coin_visits_region [Nonempty O] (W : Intervention S O) (l : List S) (hl : ∀ s, s ∈ l)
    (Q X : S → Prop) (h : ∀ s, X s → ∃ n, SafeNear W Q X n s) :
    ∃ f : S → O, ∀ (C : Coin W) (s : S), X s →
      C.LeavesSurely (fun s => ¬ Q s) (C.track f s) s := by
  have hleast : ∀ s, ∃ n, X s → SafeNear W Q X n s ∧ ∀ m, SafeNear W Q X m s → n ≤ m := by
    intro s
    by_cases hs : X s
    · obtain ⟨n, hn⟩ := least _ (h s hs); exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hs⟩
  let rank : S → Nat := fun s => Classical.choose (hleast s)
  have hrank : ∀ s, X s → SafeNear W Q X (rank s) s ∧ ∀ m, SafeNear W Q X m s → rank s ≤ m :=
    fun s => Classical.choose_spec (hleast s)
  -- 목표까지 가장 짧은 안전한 길의 첫 제안
  have hstep : ∀ s, ∃ o, X s → ¬ Q s →
      (∀ t, W.out s o t → X t) ∧ ∃ t, W.out s o t ∧ rank t < rank s := by
    intro s
    by_cases hs : X s ∧ ¬ Q s
    · have hn := (hrank s hs.1).1
      cases hr : rank s with
      | zero => rw [hr] at hn; exact absurd hn hs.2
      | succ n =>
        rw [hr] at hn
        cases hn with
        | inl hq => exact absurd hq hs.2
        | inr hn =>
          obtain ⟨o, hsafe, t, ht, hn⟩ := hn
          exact ⟨o, fun _ _ => ⟨hsafe, t, ht,
            Nat.lt_succ_of_le ((hrank t (hsafe t ht)).2 n hn)⟩⟩
    · obtain ⟨o⟩ := ‹Nonempty O›; exact ⟨o, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hs⟩
  let f : S → O := fun s => Classical.choose (hstep s)
  have hf : ∀ s, X s → ¬ Q s →
      (∀ t, W.out s (f s) t → X t) ∧ ∃ t, W.out s (f s) t ∧ rank t < rank s :=
    fun s => Classical.choose_spec (hstep s)
  let T : S → Prop := fun s => X s ∧ ¬ Q s
  refine ⟨f, fun C s hs m => ?_⟩
  have hleak : ∀ n s, rank s ≤ n → Leaks (W.under f) T s := by
    intro n
    induction n with
    | zero =>
      intro s hr
      by_cases ht : T s
      · obtain ⟨_, t, _, hlt⟩ := hf s ht.1 ht.2; omega
      · exact .out ht
    | succ n ih =>
      intro s hr
      by_cases ht : T s
      · obtain ⟨_, t, hout, hlt⟩ := hf s ht.1 ht.2
        exact .step (fun _ => t) (fun _ => hout) fun _ => ih t (by omega)
      · exact .out ht
  have hno : ∀ K : S → Prop, (∀ s, K s → T s) → Held (W.under f) K → ∀ s, ¬ K s :=
    fun K hT hK s hs => (not_leaks_iff_held (W.under f) _ s).mpr ⟨K, hs, hT, hK⟩
      (hleak _ s (Nat.le_refl _))
  -- `X` 안에서 규칙 `f`를 따르는 동안에는 `Q`에 들르지 않은 것과 `T`에 머문 것이 같다.
  have hsame : ∀ n s, X s →
      C.stays (fun s => ¬ Q s) n (C.track f s) s ≤ C.stays T n (C.track f s) s := by
    intro n
    induction n with
    | zero =>
      intro s hs
      by_cases hq : Q s
      · rw [C.stays_out (T := fun s => ¬ Q s) (fun hn => hn hq)]; exact Nat.zero_le _
      · rw [C.stays_zero (T := T) ⟨hs, hq⟩, C.stays_zero (T := fun s => ¬ Q s) hq]
        exact Nat.le_refl _
    | succ n ih =>
      intro s hs
      by_cases hq : Q s
      · rw [C.stays_out (T := fun s => ¬ Q s) (fun hn => hn hq)]; exact Nat.zero_le _
      · rw [C.stays_succ (T := T) ⟨hs, hq⟩, C.stays_succ (T := fun s => ¬ Q s) hq]
        exact sumTo_le _ fun c hc => ih _ ((hf s hs hq).1 _ (C.lawful s (f s) c hc))
  obtain ⟨_, _, hleave⟩ := coin_leaves l hl T hno (C.under f)
  obtain ⟨n, hn⟩ := hleave (fun _ => ()) s m
  rw [Coin.stays_under] at hn
  exact ⟨n, Nat.le_trans (Nat.mul_le_mul_left m (hsame n s hs)) hn⟩

theorem le_sumTo {f : Nat → Nat} : ∀ {n c : Nat}, c < n → f c ≤ sumTo n f
  | n + 1, c, h => by
    show f c ≤ sumTo n f + f n
    by_cases hc : c = n
    · subst hc; exact Nat.le_add_left ..
    · exact Nat.le_trans (le_sumTo (by omega)) (Nat.le_add_right ..)

/-- 확률 1로 떠나는 사람은, 무엇이 되었든 그다음부터도 확률 1로 떠난다. -/
theorem Coin.LeavesSurely.next {W : Intervention S O} {C : Coin W} {T : S → Prop}
    {π : List Nat → O} {s : S} (h : C.LeavesSurely T π s) (hs : T s) {c : Nat}
    (hc : c < C.faces) : C.LeavesSurely T (fun h => π (c :: h)) (C.step s (π []) c) := by
  intro m
  obtain ⟨n, hn⟩ := h (m * C.faces)
  refine ⟨n, ?_⟩
  have h₁ := C.stays_shrinks T n π s
  rw [C.stays_succ hs] at h₁
  have h₂ := Nat.le_trans
    (le_sumTo (f := fun c => C.stays T n (fun h => π (c :: h)) (C.step s (π []) c)) hc) h₁
  have hpos : 0 < C.faces := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc m * C.stays T n (fun h => π (c :: h)) (C.step s (π []) c) * C.faces
      ≤ m * (C.stays T n π s * C.faces) * C.faces :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₂)
    _ = m * C.faces * C.stays T n π s * C.faces := by
        rw [Nat.mul_comm (C.stays T n π s), Nat.mul_assoc m C.faces]
    _ ≤ C.faces ^ n * C.faces := Nat.mul_le_mul_right _ hn

/-- **들르게 하기.** 상태가 유한할 때, 동전을 던지는 사람을 확률 1로 `Q`에 들르게 할 수 있다는 것은,
되돌릴 수 없는 갈림을 피하며 `Q`로 갈 길이 늘 남아 있는 구역에 그가 있다는 것과 같다.
이번에도 오른쪽에는 동전이 나오지 않는다. -/
theorem coin_visits_iff [Nonempty O] {W : Intervention S O} (C : Coin W) (l : List S)
    (hl : ∀ s, s ∈ l) (Q : S → Prop) (p : S) :
    (∃ π, C.LeavesSurely (fun s => ¬ Q s) π p) ↔
      ∃ X : S → Prop, X p ∧ ∀ s, X s → ∃ n, SafeNear W Q X n s := by
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨fun s => ∃ π, C.LeavesSurely (fun s => ¬ Q s) π s, ⟨π, hπ⟩, ?_⟩
    have key : ∀ n π s, C.LeavesSurely (fun s => ¬ Q s) π s →
        C.stays (fun s => ¬ Q s) n π s < C.faces ^ n →
        SafeNear W Q (fun s => ∃ π, C.LeavesSurely (fun s => ¬ Q s) π s) n s := by
      intro n
      induction n with
      | zero =>
        intro π s _ hlt
        apply Classical.byContradiction
        intro hq
        rw [C.stays_zero (T := fun s => ¬ Q s) hq] at hlt
        exact absurd hlt (Nat.lt_irrefl 1)
      | succ n ih =>
        intro π s hs hlt
        by_cases hq : Q s
        · exact .inl hq
        · refine .inr ⟨π [], fun t ht => ?_, ?_⟩
          · obtain ⟨c, hc, rfl⟩ := C.full s (π []) t ht
            exact ⟨_, hs.next hq hc⟩
          · apply Classical.byContradiction
            intro hno
            have hall : ∀ c, c < C.faces → C.faces ^ n ≤
                C.stays (fun s => ¬ Q s) n (fun h => π (c :: h)) (C.step s (π []) c) := by
              intro c hc
              apply Classical.byContradiction
              intro hlt
              exact hno ⟨_, C.lawful s (π []) c hc, ih _ _ (hs.next hq hc) (Nat.lt_of_not_le hlt)⟩
            have := sumTo_le C.faces hall
            rw [sumTo_const] at this
            rw [C.stays_succ (T := fun s => ¬ Q s) hq, Nat.pow_succ, Nat.mul_comm] at hlt
            exact absurd this (Nat.not_le_of_lt hlt)
    rintro s ⟨π, hs⟩
    obtain ⟨n, hn⟩ := hs 2
    have hpos : 0 < C.faces ^ n := by
      obtain ⟨t, ht⟩ := W.nonempty s (π [])
      obtain ⟨c, hc, _⟩ := C.full _ _ _ ht
      exact Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hc)
    exact ⟨n, key n π s hs (by omega)⟩
  · rintro ⟨X, hp, hX⟩
    obtain ⟨f, hf⟩ := coin_visits_region W l hl Q X hX
    exact ⟨C.track f p, hf C p hp⟩

/-- 어디서든 `Q`에 이를 길이 있는 유한한 세계라면, 누구든 확률 1로 `Q`에 들르게 할 수 있다. -/
theorem coin_visits [Nonempty O] (W : Intervention S O) (l : List S) (hl : ∀ s, s ∈ l)
    (Q : S → Prop) (h : ∀ s, ∃ t, Q t ∧ Path W.Change s t) :
    ∃ f : S → O, ∀ (C : Coin W) (s : S),
      C.LeavesSurely (fun s => ¬ Q s) (C.track f s) s := by
  have hnear : ∀ {s t : S}, Path W.Change s t → Q t → ∃ n, SafeNear W Q (fun _ => True) n s := by
    intro s t hp ht
    induction hp with
    | refl => exact ⟨0, ht⟩
    | step hs _ ih =>
      obtain ⟨o, ho⟩ := hs
      obtain ⟨n, hn⟩ := ih ht
      exact ⟨n + 1, .inr ⟨o, fun _ _ => trivial, _, ho, hn⟩⟩
  obtain ⟨f, hf⟩ := coin_visits_region W l hl Q (fun _ => True) fun s _ =>
    let ⟨_, ht, hp⟩ := h s; hnear hp ht
  exact ⟨f, fun C s => hf C s trivial⟩

theorem SafeNear.path {W : Intervention S O} {Q X : S → Prop} :
    ∀ {n : Nat} {s : S}, SafeNear W Q X n s → ∃ t, Q t ∧ Path W.Change s t := by
  intro n
  induction n with
  | zero => intro s h; exact ⟨s, h, .refl _⟩
  | succ n ih =>
    intro s h
    cases h with
    | inl h => exact ⟨s, h, .refl _⟩
    | inr h =>
      obtain ⟨o, _, t, ht, hn⟩ := h
      obtain ⟨q, hq, hp⟩ := ih hn
      exact ⟨q, hq, .step ⟨o, ht⟩ hp⟩

/-- **동전을 던지는 사람에게 F001과 F003(들르기)은 한 질문이다.** 상태가 유한하면, 누구든 어디로든 확률 1로
들르게 할 수 있다는 것은 누구든 어디로든 될 수 있다는 것과 같다. 규칙이 알려진 사람도 그렇다
(`known_force_iff_path`). 고르는 사람만은 그렇지 않다(`one_coin_world`의 셋째 줄). -/
theorem coin_control_iff_reach [Nonempty O] {W : Intervention S O} (C : Coin W) (l : List S)
    (hl : ∀ s, s ∈ l) :
    (∀ p q, ∃ π, C.LeavesSurely (fun s => ¬ s = q) π p) ↔ ∀ p q, Path W.Change p q := by
  constructor
  · intro h p q
    obtain ⟨X, hp, hX⟩ := (coin_visits_iff C l hl (· = q) p).mp (h p q)
    obtain ⟨n, hn⟩ := hX p hp
    obtain ⟨t, rfl, ht⟩ := hn.path
    exact ht
  · intro h p q
    obtain ⟨f, hf⟩ := coin_visits W l hl (· = q) fun s => ⟨q, rfl, h s q⟩
    exact ⟨C.track f p, hf C p⟩

/-! ### 동전 하나의 세계 -/

/-- 상태 둘, 제안 하나. 무엇을 하든 다음은 둘 중 하나다. -/
def flip : Intervention Bool Unit where
  out _ _ _ := True
  nonempty _ _ := ⟨true, trivial⟩

/-- 앞면이면 `true`, 뒷면이면 `false`. -/
def fairCoin : Coin flip where
  faces := 2
  step _ _ c := c == 0
  lawful _ _ _ _ := trivial
  full _ _ t _ := by
    cases t
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨0, by decide, rfl⟩

theorem bool_all (s : Bool) : s ∈ [false, true] := by cases s <;> simp

/-- **판본마다 답이 다른 가장 작은 세계.** 상태 둘, 제안 하나, 공정한 동전 하나. 다음에 무엇이 될지는
어떤 예측자도 절반보다 잘 맞힐 수 없다. 그런데도 확률 1로 어디든 들르게 할 수 있고,
반드시 들르게 할 수는 없으며, 어디에도 머물게 할 수는 없다. -/
theorem one_coin_world :
    (∀ g : Bool, misses g [true, false] = 1) ∧
    (∀ q s, fairCoin.LeavesSurely (fun s => ¬ s = q) (fun _ => ()) s) ∧
    (∀ p q : Bool, p ≠ q → ¬ Force flip (· = q) p) ∧
    (∀ q s, fairCoin.LeavesSurely (fun s => s = q) (fun _ => ()) s) := by
  have hall : ∀ (T : Bool → Prop) (q : Bool), ¬ T q → ∀ s, fairCoin.LeavesSurely T (fun _ => ()) s := by
    intro T q hq s
    refine (coin_leaves [false, true] bool_all T (fun K hT hK s hs => ?_) fairCoin).choose_spec.2 _ s
    obtain ⟨_, ho⟩ := hK s hs
    exact hq (hT q (ho q trivial))
  refine ⟨by decide, fun q s => hall _ q (fun h => h rfl) s, fun p q hpq => ?_, fun q s => ?_⟩
  · rw [not_force_iff_guardable]
    exact ⟨fun s => s = p, rfl, fun s hs hq => hpq (hs.symm.trans hq), fun s hs o =>
      ⟨p, trivial, rfl⟩⟩
  · exact hall _ (!q) (by cases q <;> simp) s

/-! ### 굳어 가는 사람 -/

/-- `k`번째 고비에서 앞면이 `j`번 이어진 뒤 다시 앞면이 나왔을 때. `k`번 이어졌으면 떠난다(`none`). -/
def head (k j : Nat) : Option (Nat × Nat) := if j + 1 < k then some (k, j + 1) else none

/-- 굳어 가는 사람. `k`번째 고비에서는 앞면이 `k`번 이어져야 떠난다. 뒷면이 한 번이라도 나오면
다음 고비로 넘어간다. 상태는 무한히 많다. -/
def hardening : Intervention (Option (Nat × Nat)) Unit where
  out s _ t := match s with
    | none => t = none
    | some (k, j) => t = head k j ∨ t = some (k + 1, 0)
  nonempty s _ := match s with
    | none => ⟨none, rfl⟩
    | some (k, _) => ⟨some (k + 1, 0), .inr rfl⟩

/-- 걸음마다 공정한 동전 하나를 던진다. -/
def hardeningCoin : Coin hardening where
  faces := 2
  step s _ c := match s with
    | none => none
    | some (k, j) => if c = 0 then head k j else some (k + 1, 0)
  lawful s _ c _ := by
    match s with
    | none => rfl
    | some (k, j) =>
      by_cases h : c = 0
      · exact .inl (if_pos h)
      · exact .inr (if_neg h)
  full s _ t ht := by
    match s, ht with
    | none, ht => exact ⟨0, by decide, ht.symm⟩
    | some (k, j), .inl ht => exact ⟨0, by decide, ht.symm⟩
    | some (k, j), .inr ht => exact ⟨1, by decide, ht.symm⟩

theorem hardening_leaks : ∀ s, Leaks hardening (· ≠ none) s := by
  have key : ∀ d k j, k ≤ j + d → Leaks hardening (· ≠ none) (some (k, j)) := by
    intro d
    induction d with
    | zero =>
      intro k j h
      refine .step (fun _ => head k j) (fun _ => .inl rfl) fun _ => ?_
      rw [show head k j = none from if_neg (by omega)]
      exact .out fun h => h rfl
    | succ d ih =>
      intro k j h
      refine .step (fun _ => head k j) (fun _ => .inl rfl) fun _ => ?_
      by_cases hj : j + 1 < k
      · rw [show head k j = some (k, j + 1) from if_pos hj]
        exact ih k (j + 1) (by omega)
      · rw [show head k j = none from if_neg hj]
        exact .out fun h => h rfl
  intro s
  match s with
  | none => exact .out fun h => h rfl
  | some (k, j) => exact key k k j (Nat.le_add_left ..)

theorem hardening_bound : ∀ (n : Nat) (π : List Nat → Unit) (k j : Nat), j < k →
    2 ^ n * 2 ^ k ≤
      2 ^ k * hardeningCoin.stays (· ≠ none) n π (some (k, j)) + 2 ^ n * (2 ^ j + 1) := by
  have double : ∀ m b : Nat, 2 ^ (m + 1) * b = 2 * (2 ^ m * b) := by
    intro m b; rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
  intro n
  induction n with
  | zero =>
    intro π k j _
    rw [Coin.stays_zero _ (by simp)]
    omega
  | succ n ih =>
    intro π k j hj
    rw [Coin.stays_succ _ (by simp)]
    have tail := ih (fun h => π (1 :: h)) (k + 1) 0 (Nat.succ_pos k)
    show _ ≤ 2 ^ k * (0 + hardeningCoin.stays (· ≠ none) n (fun h => π (0 :: h)) (head k j)
      + hardeningCoin.stays (· ≠ none) n (fun h => π (1 :: h)) (some (k + 1, 0))) + _
    generalize hardeningCoin.stays (· ≠ none) n (fun h => π (1 :: h)) (some (k + 1, 0)) = b at tail ⊢
    rw [Nat.mul_comm (2 ^ n), double, double, Nat.mul_comm (2 ^ k) (2 ^ n), Nat.mul_add,
      Nat.pow_zero, Nat.mul_one] at tail
    rw [double, double, Nat.zero_add, Nat.mul_add (2 ^ k), Nat.mul_add (2 ^ n) (2 ^ j), Nat.mul_one]
    by_cases h : j + 1 < k
    · have more := ih (fun h => π (0 :: h)) k (j + 1) h
      rw [show head k j = some (k, j + 1) from if_pos h]
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ n) (2 ^ (j + 1)), double,
        Nat.mul_comm (2 ^ j) (2 ^ n)] at more
      omega
    · obtain rfl : k = j + 1 := by omega
      rw [show head (j + 1) j = none from if_neg h, Coin.stays_out _ (fun h => h rfl)]
      have same : 2 ^ n * 2 ^ (j + 1) = 2 * (2 ^ n * 2 ^ j) := by
        rw [Nat.mul_comm, double, Nat.mul_comm (2 ^ j)]
      have pos : 0 < 2 ^ n := Nat.pow_pos (by decide)
      omega

/-- **굳으면 떠나지 않을 수 있다.** 붙잡아 둘 수 있는 구석은 하나도 없고, 떠날 길은 늘 열려 있으며 걸음마다
확률이 1/2이다. 그런데도 두 번째 고비에 선 사람이 언제까지든 떠나지 않고 있을 확률은 1/2보다 작아지지 않는다.
그러므로 `coin_leaves`에서 상태가 유한하다는 가정은 뺄 수 없다. -/
theorem hardening_may_never_leave :
    (∀ K : Option (Nat × Nat) → Prop, (∀ s, K s → s ≠ none) → Held hardening K → ∀ s, ¬ K s) ∧
    (∀ n, 2 ^ n ≤ 2 * hardeningCoin.stays (· ≠ none) n (fun _ => ()) (some (2, 0))) ∧
    ¬ hardeningCoin.LeavesSurely (· ≠ none) (fun _ => ()) (some (2, 0)) := by
  have half : ∀ n, 2 ^ n ≤ 2 * hardeningCoin.stays (· ≠ none) n (fun _ => ()) (some (2, 0)) := by
    intro n
    have := hardening_bound n (fun _ => ()) 2 0 (by decide)
    omega
  refine ⟨fun K hT hK s hs => (not_leaks_iff_held hardening _ s).mpr ⟨K, hs, hT, hK⟩
    (hardening_leaks s), half, fun h => ?_⟩
  obtain ⟨n, hn⟩ := h 3
  have h₁ := half n
  have h₂ : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have h₃ : 3 * hardeningCoin.stays (· ≠ none) n (fun _ => ()) (some (2, 0)) ≤ 2 ^ n := hn
  omega

/-! ### 접할 작품을 장악한 쪽 -/

/-- 막을 수 없는 경험이 있을 때, 장악자가 동전을 던지는 사람이든 고르는 사람이든 붙잡아 둘 수 있는
구석은 막을 수 없는 경험들이 하나도 밖으로 이끌지 않는 영역이다. 가진 작품은 여기에 나오지 않는다. -/
theorem monopoly_held_iff {E : Type} (step : E → S → S) (u : E → Prop) (hu : ∃ e, u e)
    (K : S → Prop) : Held (monopoly step u) K ↔ ∀ s, K s → ∀ e, u e → K (step e s) := by
  constructor
  · intro h s hs e he
    obtain ⟨m, hm⟩ := h s hs
    exact hm _ ⟨e, m.2.2 e he, rfl⟩
  · intro h s hs
    refine ⟨⟨u, hu, fun _ he => he⟩, ?_⟩
    rintro t ⟨e, he, rfl⟩
    exact h s hs e he

/-- 작품 하나(`true`)와 '그대로 있기'(`false`). 작품을 겪으면 팬(`true`)이 된다. -/
def oneWork : Bool → Bool → Bool
  | true, _ => true
  | false, s => s

/-- **고르는 사람 앞에서는 힘이 아닌 것이 동전을 던지는 사람 앞에서는 힘이 된다.**
'그대로 있기'를 막을 수 없을 때, 작품 하나를 가진 쪽은 고르는 사람을 팬으로 만들지 못하지만,
동전을 던지는 사람은 확률 1로 언젠가 팬이 되게 한다. 그리고 거기 머물게 한다. -/
theorem a_work_is_power_over_a_coin (C : Coin (monopoly oneWork (· = false))) :
    ¬ Force (monopoly oneWork (· = false)) (· = true) false ∧
    (∃ f, ∀ s, C.LeavesSurely (fun s => ¬ s = true) (C.track f s) s) ∧
    ∃ π, C.StaysForever (· = true) π true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [monopoly_force_iff_unblockable oneWork (· = false) ⟨false, rfl⟩, not_force_iff_guardable]
    refine ⟨fun s => s = false, rfl, fun s hs ht => ?_, fun s hs _ => ⟨s, ⟨false, rfl, rfl⟩, hs⟩⟩
    have hs : s = false := hs
    rw [hs] at ht; cases ht
  · have : Nonempty {m : Bool → Prop // (∃ e, m e) ∧ ∀ e, e = false → m e} :=
      ⟨⟨fun _ => True, ⟨true, trivial⟩, fun _ _ => trivial⟩⟩
    obtain ⟨f, hf⟩ := coin_visits (monopoly oneWork (· = false)) [false, true] bool_all (· = true)
      fun s => ⟨true, rfl, .step ⟨⟨fun _ => True, ⟨true, trivial⟩, fun _ _ => trivial⟩,
        true, trivial, rfl⟩ (.refl _)⟩
    exact ⟨f, hf C⟩
  · rw [coin_stays_iff]
    refine ⟨(· = true), rfl, fun _ h => h, ?_⟩
    rw [monopoly_held_iff oneWork (· = false) ⟨false, rfl⟩]
    rintro s hs e rfl
    exact hs

end Intervention

end TasteQueue
