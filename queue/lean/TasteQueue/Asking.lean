/-!
# 합쳐지지 않으면 알아낼 수 있다

사람들의 모임 `S`, 질문 `A`, 답 `O`. 질문은 답을 내고(`out`) 사람을 바꾼다(`next`).
상태의 수도, 거짓이나 망각 같은 층의 수도 정하지 않는다.
-/
namespace TasteQueue.Asking

structure World (S A O : Type) where
  out : S → A → O
  next : S → A → S

variable {S A O : Type} (W : World S A O)

/-- 질문 묶음을 차례로 했을 때의 답들. -/
def answers : S → List A → List O
  | _, [] => []
  | s, a :: w => W.out s a :: answers (W.next s a) w

/-- 질문 묶음을 다 겪은 뒤의 그 사람. -/
def after : S → List A → S
  | s, [] => s
  | s, a :: w => after (W.next s a) w

/-- 어떤 질문도 서로 다른 두 사람을 같은 답, 같은 사람으로 합치지 않는다. -/
def NoMerge : Prop :=
  ∀ s t a, W.out s a = W.out t a → W.next s a = W.next t a → s = t

/-- 서로 다른 두 사람은 어떤 질문 묶음으로든 갈린다. -/
def Reduced : Prop := ∀ s t, s ≠ t → ∃ w, answers W s w ≠ answers W t w

theorem answers_append (s : S) (u v : List A) :
    answers W s (u ++ v) = answers W s u ++ answers W (after W s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => simp [answers, after, ih]

theorem answers_length (s : S) (u : List A) : (answers W s u).length = u.length := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => simp [answers, ih]

/-- 합치는 질문이 없으면, 답이 끝까지 같은 두 사람은 묻고 난 뒤에도 서로 다르다. -/
theorem stays_apart (h : NoMerge W) (s t : S) (u : List A)
    (ans : answers W s u = answers W t u) (fin : after W s u = after W t u) : s = t := by
  induction u generalizing s t with
  | nil => exact fin
  | cons a u ih =>
    simp only [answers, List.cons.injEq] at ans
    exact h s t a ans.1 (ih _ _ ans.2 fin)

theorem separates_pairs (h : NoMerge W) (r : Reduced W) (n : Nat) :
    ∀ L : List (S × S), L.length = n → (∀ p ∈ L, p.1 ≠ p.2) →
      ∃ w, ∀ p ∈ L, answers W p.1 w ≠ answers W p.2 w := by
  induction n with
  | zero =>
    intro L hL _
    exact ⟨[], fun p hp => by simp [List.length_eq_zero_iff.mp hL] at hp⟩
  | succ n ih =>
    intro L hL ne
    match L, hL, ne with
    | (s, t) :: L, hL, ne =>
      obtain ⟨u, hu⟩ := r s t (ne (s, t) (by simp))
      classical
      let later := L.map fun p =>
        if answers W p.1 u = answers W p.2 u then (after W p.1 u, after W p.2 u) else (s, t)
      obtain ⟨v, hv⟩ := ih later (by simpa [later] using hL) (by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        by_cases e : answers W p.1 u = answers W p.2 u
        · simp only [e, if_true]
          exact fun f => ne p (by simp [hp]) (stays_apart W h _ _ u e f)
        · simp only [e, if_false]
          exact ne (s, t) (by simp))
      refine ⟨u ++ v, fun p hp eq => ?_⟩
      rw [answers_append, answers_append] at eq
      have parts := List.append_inj eq (by simp [answers_length])
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hu parts.1
      · have := hv _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        simp only [parts.1, if_true] at this
        exact this parts.2

/-- **정리.** 합치는 질문이 없으면, 유한한 후보를 모두 가르는 질문 묶음이 있다.
답을 보고 질문을 바꿀 필요도 없다. 차례를 미리 정한 묶음 하나면 된다. -/
theorem one_questionnaire (h : NoMerge W) (r : Reduced W) (L : List S) :
    ∃ w, ∀ s ∈ L, ∀ t ∈ L, answers W s w = answers W t w → s = t := by
  classical
  let P := (L.flatMap fun s => L.map fun t => (s, t)).filter fun p => p.1 ≠ p.2
  obtain ⟨w, hw⟩ := separates_pairs W h r P.length P rfl (by
    intro p hp; simpa using (List.mem_filter.mp hp).2)
  refine ⟨w, fun s hs t ht eq => Classical.byContradiction fun ne => ?_⟩
  refine hw (s, t) (List.mem_filter.mpr ⟨?_, by simpa using ne⟩) eq
  exact List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨t, ht, rfl⟩⟩

/-- 거꾸로, 두 사람을 합치는 질문을 먼저 하면 그 뒤에 무엇을 물어도 둘은 갈리지 않는다. -/
theorem merged_forever (s t : S) (a : A) (o : W.out s a = W.out t a)
    (n : W.next s a = W.next t a) (w : List A) :
    answers W s (a :: w) = answers W t (a :: w) := by
  simp [answers, o, n]

/-- 창이 없으면 모른다: 어떤 관측의 답도 다음 상태의 보이는 부분도 숨은 층에 기대지 않으면,
그 층만 다른 두 사람은 무엇을 물어도 갈리지 않는다. -/
theorem no_window {V : Type} (view : S → V) (o : V → A → O) (m : V → A → V)
    (ho : ∀ s a, W.out s a = o (view s) a) (hm : ∀ s a, view (W.next s a) = m (view s) a)
    (s t : S) (same : view s = view t) (w : List A) : answers W s w = answers W t w := by
  induction w generalizing s t with
  | nil => rfl
  | cons a w ih =>
    simp only [answers, List.cons.injEq]
    exact ⟨by rw [ho, ho, same], ih _ _ (by rw [hm, hm, same])⟩

end TasteQueue.Asking
