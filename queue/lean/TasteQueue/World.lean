import TasteQueue.Barriers

/-! # 노트 000의 공리 0~3과 Ker 판본

`notes/000-minimal-axioms.md`의 "남은 일" 가운데 Lean 정의에 해당한다.
대기열 원고 `queue/claude-dimension.md`의 형식 증명이며 채택된 결과가 아니다.
-/

namespace TasteQueue

/-! ## 공리 0~2: 상태, 경험, 반응 -/

/-- `act s e = none`은 상태 `s`에서 `e`를 겪을 수 없다는 뜻이고,
`act s e = some (t, y)`는 `e`를 겪어 `t`가 되며 그 순간의 반응이 `y`라는 뜻이다.
전이와 반응을 한 함수로 묶었으므로, "반응은 전이가 정의될 때 정확히 정의된다"(공리 2)가
가정이 아니라 정의에서 나온다. -/
structure World (S E Y : Type) where
  act : S → E → Option (S × Y)

namespace World

variable {S E Y : Type}

/-- `s·w`. 한 단계라도 겪을 수 없으면 전체가 정의되지 않는다. -/
def run (W : World S E Y) : List E → S → Option S
  | [], s => some s
  | e :: w, s => (W.act s e).bind fun r => W.run w r.1

/-- 반응 기록 `F*(s,w)`. -/
def record (W : World S E Y) : List E → S → Option (List Y)
  | [], _ => some []
  | e :: w, s => (W.act s e).bind fun r => (W.record w r.1).map (r.2 :: ·)

variable (W : World S E Y)

/-- 지평 `L(s)`: 겪을 수 있는 경험열의 모임. -/
def Horizon (s : S) (w : List E) : Prop := (W.run w s).isSome = true

/-- 예측적 동치 `s ∼ t`. `record`는 겪을 수 없는 경험열에서 `none`이므로,
이 등식 하나가 `L(s) = L(t)`와 기록의 일치를 함께 말한다. -/
def Sim (p q : S) : Prop := ∀ w, W.record w p = W.record w q

/-- 결합성: `s·(uv) = (s·u)·v`. -/
theorem run_append (u v : List E) (s : S) :
    W.run (u ++ v) s = (W.run u s).bind (W.run v) := by
  induction u generalizing s with
  | nil => rfl
  | cons e u ih =>
    show (W.act s e).bind _ = ((W.act s e).bind _).bind _
    cases W.act s e with
    | none => rfl
    | some r => exact ih r.1

theorem record_isSome (w : List E) (s : S) :
    (W.record w s).isSome = (W.run w s).isSome := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih =>
    show ((W.act s e).bind _).isSome = ((W.act s e).bind _).isSome
    cases W.act s e with
    | none => rfl
    | some r =>
      show ((W.record w r.1).map (r.2 :: ·)).isSome = (W.run w r.1).isSome
      rw [← ih r.1]
      cases W.record w r.1 <;> rfl

theorem horizon_nil (s : S) : W.Horizon s [] := rfl

/-- 지평은 접두사에 닫혀 있다. -/
theorem horizon_prefix {s : S} {u v : List E} (h : W.Horizon s (u ++ v)) : W.Horizon s u := by
  unfold Horizon at *
  rw [run_append] at h
  cases hu : W.run u s with
  | none => rw [hu] at h; exact h
  | some t => rfl

/-- 예측적으로 같은 두 상태는 지평이 같다. -/
theorem Sim.horizon {p q : S} (h : W.Sim p q) (w : List E) : W.Horizon p w ↔ W.Horizon q w := by
  unfold Horizon
  rw [← record_isSome, ← record_isSome, h w]

/-- 예측적 동치는 경험과 호환된다: 같은 경험을 함께 겪으면 반응도 같고 그 뒤로도 같다. -/
theorem Sim.act {p q p' q' : S} {y y' : Y} {e : E} (h : W.Sim p q)
    (hp : W.act p e = some (p', y)) (hq : W.act q e = some (q', y')) :
    y = y' ∧ W.Sim p' q' := by
  have key : ∀ w, (W.record w p').map (y :: ·) = (W.record w q').map (y' :: ·) := by
    intro w
    have := h (e :: w)
    simp only [record, hp, hq, Option.bind_some] at this
    exact this
  have hy : y = y' := by
    have := key []
    simp only [record, Option.map_some', Option.some.injEq, List.cons.injEq, and_true] at this
    exact this
  refine ⟨hy, fun w => ?_⟩
  subst hy
  have := key w
  cases hp' : W.record w p' <;> cases hq' : W.record w q' <;>
    simp only [hp', hq', Option.map_some', Option.map_none', Option.some.injEq,
      List.cons.injEq, true_and, reduceCtorEq] at this ⊢
  exact this

/-- 001의 `run`은 모든 경험이 가능한 세계(스위치 T)에서의 `run`이다. -/
theorem run_of_total (step : E → S → S) (resp : S → E → Y) (w : List E) (s : S) :
    (World.mk fun s e => some (step e s, resp s e)).run w s = some (Taste.run step w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih => exact ih (step e s)

/-- 어떤 경험 하나가 `s`를 `t`로 옮긴다. -/
def Change (s t : S) : Prop := ∃ e y, W.act s e = some (t, y)

/-- 도달 집합 `Reach(p)`는 `Change`의 길로 이를 수 있는 상태들이다. -/
theorem path_iff_run (p q : S) : Path W.Change p q ↔ ∃ w, W.run w p = some q := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | step h _ ih =>
      obtain ⟨e, y, he⟩ := h
      obtain ⟨w, hw⟩ := ih
      refine ⟨e :: w, ?_⟩
      show (W.act _ e).bind _ = _
      rw [he]
      exact hw
  · rintro ⟨w, hw⟩
    induction w generalizing p with
    | nil => cases hw; exact .refl _
    | cons e w ih =>
      have hw' : (W.act p e).bind (fun r => W.run w r.1) = some q := hw
      cases he : W.act p e with
      | none => rw [he] at hw'; cases hw'
      | some r =>
        rw [he] at hw'
        exact .step ⟨e, r.2, he⟩ (ih r.1 hw')

end World

/-! ## 공리 3: 폐포 -/

structure Closure (D : Type) where
  cl : (D → Prop) → D → Prop
  extensive : ∀ A d, A d → cl A d
  monotone : ∀ A B, (∀ d, A d → B d) → ∀ d, cl A d → cl B d
  idempotent : ∀ A d, cl (cl A) d → cl A d

/-- `A ∪ {x}` -/
def adjoin {D : Type} (A : D → Prop) (x : D) : D → Prop := fun d => A d ∨ d = x

namespace Closure

variable {D : Type} (C : Closure D)

/-- 교환 공리 (X) -/
def Exchange : Prop :=
  ∀ A x y, C.cl (adjoin A x) y → ¬ C.cl A y → C.cl (adjoin A y) x

/-- 반교환 공리 (AX) -/
def AntiExchange : Prop :=
  ∀ A x y, x ≠ y → ¬ C.cl A x → ¬ C.cl A y → C.cl (adjoin A x) y → ¬ C.cl (adjoin A y) x

/-- 000의 관찰: 둘을 함께 만족하면, 원소 하나를 더해도 그 원소 말고는 아무것도 생기지 않는다. -/
theorem nothing_new_of_both (hX : C.Exchange) (hAX : C.AntiExchange) (A : D → Prop) (x : D)
    (hx : ¬ C.cl A x) (y : D) : C.cl (adjoin A x) y ↔ C.cl A y ∨ y = x := by
  constructor
  · intro hy
    apply Classical.byContradiction
    intro hno
    have hy' : ¬ C.cl A y := fun h => hno (.inl h)
    have hne : x ≠ y := fun h => hno (.inr h.symm)
    exact hAX A x y hne hx hy' hy (hX A x y hy hy')
  · rintro (h | rfl)
    · exact C.monotone A _ (fun _ hd => .inl hd) y h
    · exact C.extensive _ _ (.inr rfl)

/-- `A`만으로 모든 것을 만들 수 있다. -/
def Generates (A : D → Prop) : Prop := ∀ d, C.cl A d

end Closure

/-- 기본 판본 Ker: `A`의 구별들이 모두 같게 보는 두 작품을 똑같이 같게 보는 구별 전체. -/
def ker (E Z : Type) : Closure (E → Z) where
  cl A d := ∀ a b, (∀ f, A f → f a = f b) → d a = d b
  extensive _ d hd _ _ h := h d hd
  monotone _ _ hAB _ hd a b h := hd a b fun f hf => h f (hAB f hf)
  idempotent _ _ hd a b h := hd a b fun _ hf => hf a b h

/-- 상수 구별은 아무것도 가지지 않아도 만들어진다. 그래서 Ker에서는 `Cl(∅) ≠ ∅`이다. -/
theorem ker_empty_contains_constants {E Z : Type} (z : Z) :
    (ker E Z).cl (fun _ => False) (fun _ => z) := fun _ _ _ => rfl

end TasteQueue
