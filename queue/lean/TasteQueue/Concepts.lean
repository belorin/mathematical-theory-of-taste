import TasteQueue.Dimension

/-! # 네 개념은 서로 독립인가 (문제 006)

대기열 원고 `queue/claude-dimension.md`의 형식 증명. 채택된 결과가 아니다.
노트 000의 정의(Ker 판본)로 읽은 차원·지평·가소성·안정성을 다룬다.
-/

namespace TasteQueue

namespace World

variable {S E Y : Type} (W : World S E Y)

/-- 상태 `s`에서 작품 `a`에 대한 반응. 겪을 수 없으면 `none`이다(000의 `F̂`). -/
def look (s : S) (a : E) : Option Y := (W.act s a).map Prod.snd

/-- **차원 구조.** 상태 `s`가 두 작품을 다르게 느낀다. -/
def Apart (s : S) (a b : E) : Prop := W.look s a ≠ W.look s b

/-- **가소 경험.** `w`를 겪고 나면, 전에는 같아 보이던 어떤 두 작품이 갈라진다. -/
def Gains (s : S) (w : List E) : Prop :=
  ∃ t, W.run w s = some t ∧ ∃ a b, ¬ W.Apart s a b ∧ W.Apart t a b

/-- **안정 경험.** `w`를 겪고도, 갈라져 있던 두 작품은 모두 갈라져 있다. -/
def Keeps (s : S) (w : List E) : Prop :=
  ∃ t, W.run w s = some t ∧ ∀ a b, W.Apart s a b → W.Apart t a b

/-- 000의 획득 `G = Cl(β(t)) ∖ Cl(β(s))`가 비어 있지 않다는 것은, 같아 보이던 두 작품이
갈라졌다는 것과 같다. -/
theorem gain_iff_new_distinction (s t : S) :
    (∃ d, (ker E (Option Y)).cl (· = W.look t) d ∧ ¬ (ker E (Option Y)).cl (· = W.look s) d) ↔
      ∃ a b, ¬ W.Apart s a b ∧ W.Apart t a b := by
  constructor
  · rintro ⟨d, ht, hs⟩
    apply Classical.byContradiction
    intro hno
    apply hs
    intro a b hab
    apply ht
    intro f hf
    subst hf
    exact Classical.byContradiction fun h => hno ⟨a, b, fun h' => h' (hab _ rfl), h⟩
  · rintro ⟨a, b, hs, ht⟩
    refine ⟨W.look t, (ker E (Option Y)).extensive _ _ rfl, fun h => ht (h a b fun f hf => ?_)⟩
    subst hf
    exact Classical.not_not.mp hs

/-- 000의 상실 `Λ = Cl(β(s)) ∖ Cl(β(t))`가 비어 있다는 것은, 갈라져 있던 두 작품이
모두 갈라져 있다는 것과 같다. -/
theorem no_loss_iff_kept (s t : S) :
    (∀ d, (ker E (Option Y)).cl (· = W.look s) d → (ker E (Option Y)).cl (· = W.look t) d) ↔
      ∀ a b, W.Apart s a b → W.Apart t a b := by
  constructor
  · intro h a b hs ht
    exact hs (h (W.look s) ((ker E (Option Y)).extensive _ _ rfl) a b fun f hf => by
      subst hf; exact ht)
  · intro h d hd a b hab
    apply hd
    intro f hf
    subst hf
    exact Classical.byContradiction fun hne => h a b hne (hab _ rfl)

/-- 끝에서는 묶인다 1: 이미 모든 작품을 가르는 상태는 얻을 것이 없다. -/
theorem no_gain_of_all_apart (s : S) (h : ∀ a b, a ≠ b → W.Apart s a b) (w : List E) :
    ¬ W.Gains s w := by
  rintro ⟨t, _, a, b, hs, ht⟩
  by_cases hab : a = b
  · exact ht (by rw [hab])
  · exact hs (h a b hab)

/-- 끝에서는 묶인다 2: 아무것도 가르지 않는 상태에서는 겪을 수 있는 모든 경험이 안정적이다. -/
theorem keeps_of_none_apart (s : S) (h : ∀ a b, ¬ W.Apart s a b) (w : List E) :
    W.Keeps s w ↔ W.Horizon s w := by
  constructor
  · rintro ⟨t, ht, _⟩
    show (W.run w s).isSome = true
    rw [ht]; rfl
  · intro hw
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hw
    exact ⟨t, ht, fun a b hab => absurd hab (h a b)⟩

end World

/-! ## 열여섯 세계 -/

/-- 처음, `c`를 겪고 달라진 뒤, `d`를 겪고 흐려진 뒤. -/
inductive Stage
  | start | changed | blurred
  deriving DecidableEq

/-- 작품 `a`, `b`는 보기만 하는 작품, `c`는 바꾸는 작품, `d`는 모든 것을 같아 보이게 하는 작품이다.
`far`가 거짓이면 `d` 뒤에는 아무것도 겪을 수 없다. -/
def nextStage (far : Bool) : Stage → Four → Option Stage
  | .start, .a => some .start
  | .start, .b => some .start
  | .start, .c => some .changed
  | .start, .d => some .blurred
  | .changed, _ => some .changed
  | .blurred, _ => if far then some .blurred else none

/-- 반응. `fine`이면 처음부터 셋(a | b | c d), 아니면 둘(a | b c d)로 가른다.
`c`를 겪고 나면 `learns`에 따라 새로 가르고, `keeps`에 따라 가르던 것을 지킨다. -/
def response (fine learns keeps : Bool) : Stage → Four → Nat
  | .start, .a => 1
  | .start, .b => if fine then 2 else 0
  | .start, _ => 0
  | .blurred, _ => 0
  | .changed, .a => if keeps then 1 else 0
  | .changed, .b => if keeps && (fine || learns) then 2 else 0
  | .changed, .c => if learns && !keeps && !fine then 1 else 0
  | .changed, .d => if learns && (fine || !keeps) then 1 + (if keeps then 2 else 0) else 0

def sixteen (fine far learns keeps : Bool) : World Stage Four Nat where
  act s e := (nextStage far s e).map fun t => (t, response fine learns keeps s e)

/-- 상태의 움직임은 `far`에만 달려 있다. -/
def stageAfter (far : Bool) : List Four → Stage → Option Stage
  | [], s => some s
  | e :: w, s => (nextStage far s e).bind (stageAfter far w)

theorem sixteen_run (fine far learns keeps : Bool) (w : List Four) (s : Stage) :
    (sixteen fine far learns keeps).run w s = stageAfter far w s := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih =>
    show ((nextStage far s e).map _).bind _ = (nextStage far s e).bind _
    cases nextStage far s e with
    | none => rfl
    | some t => exact ih t

theorem stageAfter_changed (far : Bool) (w : List Four) :
    stageAfter far w .changed = some .changed := by
  induction w with
  | nil => rfl
  | cons e w ih => exact ih

theorem stageAfter_blurred (far : Bool) (w : List Four) :
    stageAfter far w .blurred = some .blurred ∨ stageAfter far w .blurred = none := by
  induction w with
  | nil => exact .inl rfl
  | cons e w ih =>
    cases far
    · exact .inr rfl
    · exact ih

/-- `d` 뒤의 길이 열려 있든 막혀 있든, 처음에 머물거나 `c`로 달라지는 경험열은 같다. -/
theorem stageAfter_far (far : Bool) (w : List Four) (t : Stage) (ht : t ≠ .blurred) :
    stageAfter far w .start = some t ↔ stageAfter true w .start = some t := by
  induction w with
  | nil => exact Iff.rfl
  | cons e w ih =>
    cases e with
    | a => exact ih
    | b => exact ih
    | c =>
      show stageAfter far w .changed = _ ↔ stageAfter true w .changed = _
      rw [stageAfter_changed, stageAfter_changed]
    | d =>
      show stageAfter far w .blurred = _ ↔ stageAfter true w .blurred = _
      constructor <;> intro h
      · cases stageAfter_blurred far w with
        | inl h' => rw [h'] at h; exact absurd (Option.some.inj h).symm ht
        | inr h' => rw [h'] at h; cases h
      · cases stageAfter_blurred true w with
        | inl h' => rw [h'] at h; exact absurd (Option.some.inj h).symm ht
        | inr h' => rw [h'] at h; cases h

/-- 처음 상태가 가르는 쌍은 `fine`에만 달려 있다. -/
theorem sixteen_apart (fine far learns keeps : Bool) (e f : Four) :
    (sixteen fine far learns keeps).Apart .start e f ↔
      response fine false false .start e ≠ response fine false false .start f := by
  cases e <;> cases f <;> simp [World.Apart, World.look, sixteen, nextStage, response]

/-- 달라진 뒤 새로 갈라진 쌍이 있는가는 `learns`에만 달려 있다. -/
theorem sixteen_changed_gains (fine far learns keeps : Bool) :
    (∃ e f, ¬ (sixteen fine far learns keeps).Apart .start e f ∧
      (sixteen fine far learns keeps).Apart .changed e f) ↔ learns = true := by
  constructor
  · rintro ⟨e, f, h₁, h₂⟩
    cases learns with
    | true => rfl
    | false =>
      exfalso
      revert h₁ h₂
      cases fine <;> cases keeps <;> cases e <;> cases f <;>
        simp [World.Apart, World.look, sixteen, nextStage, response]
  · rintro rfl
    cases fine <;> cases keeps
    · exact ⟨.b, .c, by simp [World.Apart, World.look, sixteen, nextStage, response],
        by simp [World.Apart, World.look, sixteen, nextStage, response]⟩
    · exact ⟨.b, .c, by simp [World.Apart, World.look, sixteen, nextStage, response],
        by simp [World.Apart, World.look, sixteen, nextStage, response]⟩
    · exact ⟨.c, .d, by simp [World.Apart, World.look, sixteen, nextStage, response],
        by simp [World.Apart, World.look, sixteen, nextStage, response]⟩
    · exact ⟨.c, .d, by simp [World.Apart, World.look, sixteen, nextStage, response],
        by simp [World.Apart, World.look, sixteen, nextStage, response]⟩

/-- 달라진 뒤에도 가르던 쌍을 모두 가르는가는 `keeps`에만 달려 있다. -/
theorem sixteen_changed_keeps (fine far learns keeps : Bool) :
    (∀ e f, (sixteen fine far learns keeps).Apart .start e f →
      (sixteen fine far learns keeps).Apart .changed e f) ↔ keeps = true := by
  constructor
  · intro h
    cases keeps with
    | true => rfl
    | false =>
      exfalso
      revert h
      cases fine <;> cases learns <;> intro h
      · exact h .a .b (by simp [World.Apart, World.look, sixteen, nextStage, response])
          (by simp [World.look, sixteen, nextStage, response])
      · exact h .a .b (by simp [World.Apart, World.look, sixteen, nextStage, response])
          (by simp [World.look, sixteen, nextStage, response])
      · exact h .a .b (by simp [World.Apart, World.look, sixteen, nextStage, response])
          (by simp [World.look, sixteen, nextStage, response])
      · exact h .a .b (by simp [World.Apart, World.look, sixteen, nextStage, response])
          (by simp [World.look, sixteen, nextStage, response])
  · rintro rfl e f
    cases fine <;> cases learns <;> cases e <;> cases f <;>
      simp [World.Apart, World.look, sixteen, nextStage, response]

/-- 흐려진 뒤에는 어떤 두 작품도 갈라져 보이지 않는다. -/
theorem sixteen_blurred (fine far learns keeps : Bool) (e f : Four) :
    ¬ (sixteen fine far learns keeps).Apart .blurred e f := by
  cases far <;> simp [World.Apart, World.look, sixteen, nextStage, response]

theorem sixteen_horizon (fine far learns keeps : Bool) (w : List Four) :
    (sixteen fine far learns keeps).Horizon .start w ↔
      (stageAfter far w .start).isSome = true := by
  unfold World.Horizon
  rw [sixteen_run]

theorem sixteen_gains (fine far learns keeps : Bool) (w : List Four) :
    (sixteen fine far learns keeps).Gains .start w ↔
      learns = true ∧ stageAfter true w .start = some .changed := by
  constructor
  · rintro ⟨t, ht, hab⟩
    rw [sixteen_run] at ht
    cases t with
    | start => obtain ⟨_, _, h₁, h₂⟩ := hab; exact absurd h₂ h₁
    | changed =>
      exact ⟨(sixteen_changed_gains fine far learns keeps).mp hab,
        (stageAfter_far far w .changed (by decide)).mp ht⟩
    | blurred => obtain ⟨_, _, _, h₂⟩ := hab; exact absurd h₂ (sixteen_blurred _ _ _ _ _ _)
  · rintro ⟨hl, ht⟩
    refine ⟨.changed, ?_, (sixteen_changed_gains fine far learns keeps).mpr hl⟩
    rw [sixteen_run]
    exact (stageAfter_far far w .changed (by decide)).mpr ht

theorem sixteen_keeps (fine far learns keeps : Bool) (w : List Four) :
    (sixteen fine far learns keeps).Keeps .start w ↔
      stageAfter true w .start = some .start ∨
        (keeps = true ∧ stageAfter true w .start = some .changed) := by
  constructor
  · rintro ⟨t, ht, hab⟩
    rw [sixteen_run] at ht
    cases t with
    | start => exact .inl ((stageAfter_far far w .start (by decide)).mp ht)
    | changed =>
      exact .inr ⟨(sixteen_changed_keeps fine far learns keeps).mp hab,
        (stageAfter_far far w .changed (by decide)).mp ht⟩
    | blurred =>
      refine absurd (hab .a .b ?_) (sixteen_blurred _ _ _ _ .a .b)
      rw [sixteen_apart]
      cases fine <;> decide
  · rintro (ht | ⟨hk, ht⟩)
    · refine ⟨.start, ?_, fun _ _ h => h⟩
      rw [sixteen_run]
      exact (stageAfter_far far w .start (by decide)).mpr ht
    · refine ⟨.changed, ?_, (sixteen_changed_keeps fine far learns keeps).mpr hk⟩
      rw [sixteen_run]
      exact (stageAfter_far far w .changed (by decide)).mpr ht

/-- 두 단계 가운데 뒤의 것이 앞의 것을 품고, 실제로 더 크다. -/
def Grows {A : Type} (f : Bool → A → Prop) : Prop :=
  (∀ x, f false x → f true x) ∧ ∃ x, f true x ∧ ¬ f false x

/-- **006의 답(000의 정의에서).** 차원·지평·가소성·안정성은 서로 독립이다: 넷 가운데
무엇을 늘리고 무엇을 그대로 둘지를 마음대로 정한 열여섯 세계가 있다. -/
theorem four_concepts_independent :
    ∃ (W : Bool → Bool → Bool → Bool → World Stage Four Nat) (s : Stage)
      (D : Bool → Four × Four → Prop) (H G K : Bool → List Four → Prop),
      (∀ i j k l,
        (∀ e f, (W i j k l).Apart s e f ↔ D i (e, f)) ∧
        (∀ w, (W i j k l).Horizon s w ↔ H j w) ∧
        (∀ w, (W i j k l).Gains s w ↔ G k w) ∧
        (∀ w, (W i j k l).Keeps s w ↔ K l w)) ∧
      Grows D ∧ Grows H ∧ Grows G ∧ Grows K := by
  refine ⟨sixteen, .start,
    fun i p => response i false false .start p.1 ≠ response i false false .start p.2,
    fun j w => (stageAfter j w .start).isSome = true,
    fun k w => k = true ∧ stageAfter true w .start = some .changed,
    fun l w => stageAfter true w .start = some .start ∨
      (l = true ∧ stageAfter true w .start = some .changed),
    fun i j k l => ⟨sixteen_apart i j k l, sixteen_horizon i j k l, sixteen_gains i j k l,
      sixteen_keeps i j k l⟩, ⟨?_, (.b, .c), ?_, ?_⟩, ⟨?_, [.d, .a], rfl, ?_⟩,
    ⟨?_, [.c], ⟨rfl, rfl⟩, ?_⟩, ⟨?_, [.c], .inr ⟨rfl, rfl⟩, ?_⟩⟩
  · rintro ⟨e, f⟩
    cases e <;> cases f <;> decide
  · decide
  · decide
  · -- `d` 뒤의 길이 열리면 지평은 넓어지기만 한다.
    intro w
    have key : ∀ (w : List Four) (s : Stage), (stageAfter false w s).isSome = true →
        (stageAfter true w s).isSome = true := by
      intro w
      induction w with
      | nil => intro s _; rfl
      | cons e w ih =>
        intro s h
        cases s with
        | start => cases e <;> exact ih _ h
        | changed => exact ih _ h
        | blurred => exact Bool.noConfusion (show false = true from h)
    exact key w .start
  · decide
  · rintro w ⟨h, _⟩; exact Bool.noConfusion h
  · rintro ⟨h, _⟩; exact Bool.noConfusion h
  · rintro w (h | ⟨h, _⟩)
    · exact .inl h
    · exact Bool.noConfusion h
  · rintro (h | ⟨h, _⟩)
    · exact absurd (Option.some.inj h) (by decide)
    · exact Bool.noConfusion h

end TasteQueue
