import TasteQueue.Barriers

/-! # 제어의 장벽

대기열 원고 `queue/claude-barriers.md`의 형식 증명. 채택된 결과가 아니다.

`out s o t`는 "상태 `s`의 사람에게 제안 `o`를 놓으면 `t`가 될 수 있다"는 뜻이다.
제안 하나가 여러 결과를 가질 때, 그 가운데 무엇이 될지는 제어자가 아니라 당사자가 정한다.
-/

namespace TasteQueue

structure Intervention (S O : Type) where
  out : S → O → S → Prop
  nonempty : ∀ s o, ∃ t, out s o t

namespace Intervention

variable {S O : Type}

/-- 어떤 제안에서든 일어날 수 있는 변화. F001의 도달은 이 관계의 길이다. -/
def Change (W : Intervention S O) (s t : S) : Prop := ∃ o, W.out s o t

/-- `Force W Q s`: 당사자가 매번 무엇을 고르든, 제어자는 유한 번 안에 `Q`로 데려갈 수 있다. -/
inductive Force (W : Intervention S O) (Q : S → Prop) : S → Prop
  | here {s : S} : Q s → Force W Q s
  | offer {s : S} (o : O) : (∀ t, W.out s o t → Force W Q t) → Force W Q s

/-- 지킬 수 있는 영역: 안에 있는 한, 어떤 제안을 받아도 안에 남는 선택지가 있다. -/
def Guardable (W : Intervention S O) (X : S → Prop) : Prop :=
  ∀ s, X s → ∀ o, ∃ t, W.out s o t ∧ X t

theorem not_force_guardable (W : Intervention S O) (Q : S → Prop) :
    Guardable W (fun s => ¬ Force W Q s) := by
  intro s hs o
  apply Classical.byContradiction
  intro hno
  apply hs
  refine .offer o fun t ht => ?_
  apply Classical.byContradiction
  intro hnt
  exact hno ⟨t, ht, hnt⟩

theorem Guardable.not_force {W : Intervention S O} {X Q : S → Prop} (hX : Guardable W X)
    (hd : ∀ s, X s → ¬ Q s) {s : S} (h : Force W Q s) : ¬ X s := by
  induction h with
  | here hq => exact fun hs => hd _ hs hq
  | offer o _ ih =>
    intro hs
    obtain ⟨t, ht, hxt⟩ := hX _ hs o
    exact ih t ht hxt

/-- **제어의 장벽(강제 쪽 정의).** 강제할 수 없다는 사실은 언제나 지킬 수 있는 영역 하나로 증명된다. -/
theorem not_force_iff_guardable (W : Intervention S O) (Q : S → Prop) (p : S) :
    ¬ Force W Q p ↔ ∃ X : S → Prop, X p ∧ (∀ s, X s → ¬ Q s) ∧ Guardable W X := by
  constructor
  · intro h
    exact ⟨_, h, fun s hs hq => hs (.here hq), not_force_guardable W Q⟩
  · rintro ⟨X, hp, hd, hX⟩ h
    exact hX.not_force hd h hp

/-! ## 정책과 보장 -/

/-- 지금까지 거친 상태의 목록(처음부터 현재까지)을 모두 보고 다음 제안을 고르는 정책. -/
abbrev Policy (S O : Type) := List S → O

/-- 생애 `x`에서 시각 `n`까지 거친 상태의 목록. -/
def hist : (Nat → S) → Nat → List S
  | x, 0 => [x 0]
  | x, n + 1 => x 0 :: hist (fun k => x (k + 1)) n

theorem hist_cons (x : Nat → S) (n : Nat) : ∃ rest, hist x n = x 0 :: rest := by
  cases n with
  | zero => exact ⟨[], rfl⟩
  | succ n => exact ⟨_, rfl⟩

/-- 생애 `x`가 정책 `π`의 제안을 받으며 진행된 것이다. -/
def Follows (W : Intervention S O) (π : Policy S O) (x : Nat → S) : Prop :=
  ∀ n, W.out (x n) (π (hist x n)) (x (n + 1))

/-- `π`는 `p`에서 출발한 사람이 무엇을 고르든 언젠가 `Q`에 들르게 한다. -/
def Guarantees (W : Intervention S O) (π : Policy S O) (p : S) (Q : S → Prop) : Prop :=
  ∀ x : Nat → S, x 0 = p → Follows W π x → ∃ n, Q (x n)

theorem exists_policy_of_force [Nonempty O] {W : Intervention S O} {Q : S → Prop} {p : S}
    (h : Force W Q p) : ∃ π, Guarantees W π p Q := by
  induction h with
  | here hq =>
    obtain ⟨o⟩ := ‹Nonempty O›
    exact ⟨fun _ => o, fun x h0 _ => ⟨0, h0 ▸ hq⟩⟩
  | @offer s o _ ih =>
    -- 다음 상태마다 그 뒤를 맡을 정책을 하나씩 고른다.
    let after : S → Policy S O := fun t =>
      @dite _ (W.out s o t) (Classical.propDecidable _)
        (fun ht => Classical.choose (ih t ht)) (fun _ => fun _ => o)
    have hafter : ∀ t, W.out s o t → Guarantees W (after t) t Q := by
      intro t ht
      have : after t = Classical.choose (ih t ht) := dif_pos ht
      rw [this]
      exact Classical.choose_spec (ih t ht)
    let π : Policy S O := fun h => match h with
      | _ :: t :: rest => after t (t :: rest)
      | _ => o
    refine ⟨π, fun x h0 hx => ?_⟩
    have h1 : W.out s o (x 1) := by
      have := hx 0
      rw [h0] at this
      exact this
    have hx' : Follows W (after (x 1)) (fun k => x (k + 1)) := by
      intro n
      have hn := hx (n + 1)
      obtain ⟨rest, hrest⟩ := hist_cons (fun k => x (k + 1)) n
      have hπ : π (hist x (n + 1)) = after (x 1) (hist (fun k => x (k + 1)) n) := by
        show π (x 0 :: hist (fun k => x (k + 1)) n) = _
        rw [hrest]
      rw [hπ] at hn
      exact hn
    obtain ⟨n, hn⟩ := hafter (x 1) h1 (fun k => x (k + 1)) rfl hx'
    exact ⟨n + 1, hn⟩

/-- 방어 규칙 `d`(현재 상태와 현재 제안만 본다)를 따르는 사람의 생애. -/
def play (d : S → O → S) : Policy S O → S → Nat → S
  | _, s, 0 => s
  | π, s, n + 1 => play d (fun h => π (s :: h)) (d s (π [s])) n

theorem play_spec {W : Intervention S O} {X : S → Prop} {d : S → O → S}
    (hd : ∀ s o, W.out s o (d s o)) (hX : ∀ s o, X s → X (d s o)) :
    ∀ (n : Nat) (π : Policy S O) (s : S), X s →
      X (play d π s n) ∧
      W.out (play d π s n) (π (hist (play d π s) n)) (play d π s (n + 1)) := by
  intro n
  induction n with
  | zero => intro π s hs; exact ⟨hs, hd s (π [s])⟩
  | succ n ih =>
    intro π s hs
    exact ih (fun h => π (s :: h)) (d s (π [s])) (hX s _ hs)

/-- **기억 없는 저항.** 지킬 수 있는 영역 안에서는 하나의 규칙이 모든 정책을 이긴다.
규칙은 현재 상태와 현재 제안만 보며, 상대의 계획도 자신의 과거도 필요로 하지 않는다. -/
theorem memoryless_defence {W : Intervention S O} {X : S → Prop} (hX : Guardable W X) :
    ∃ d : S → O → S, (∀ s o, W.out s o (d s o)) ∧
      ∀ (π : Policy S O) (p : S), X p →
        Follows W π (play d π p) ∧ ∀ n, X (play d π p n) := by
  have hex : ∀ s o, ∃ t, W.out s o t ∧ (X s → X t) := by
    intro s o
    by_cases hs : X s
    · obtain ⟨t, h₁, h₂⟩ := hX s hs o
      exact ⟨t, h₁, fun _ => h₂⟩
    · obtain ⟨t, h₁⟩ := W.nonempty s o
      exact ⟨t, h₁, fun h => absurd h hs⟩
  refine ⟨fun s o => Classical.choose (hex s o), fun s o => (Classical.choose_spec (hex s o)).1, ?_⟩
  intro π p hp
  have := play_spec (W := W) (X := X) (d := fun s o => Classical.choose (hex s o))
    (fun s o => (Classical.choose_spec (hex s o)).1)
    (fun s o => (Classical.choose_spec (hex s o)).2)
  exact ⟨fun n => (this n π p hp).2, fun n => (this n π p hp).1⟩

/-- 정책으로 보장할 수 있다는 것과 강제할 수 있다는 것은 같다. -/
theorem guarantee_iff_force [Nonempty O] (W : Intervention S O) (Q : S → Prop) (p : S) :
    (∃ π, Guarantees W π p Q) ↔ Force W Q p := by
  constructor
  · rintro ⟨π, hπ⟩
    apply Classical.byContradiction
    intro hp
    obtain ⟨d, _, hd⟩ := memoryless_defence (not_force_guardable W Q)
    obtain ⟨hf, hs⟩ := hd π p hp
    obtain ⟨n, hn⟩ := hπ _ rfl hf
    exact hs n (.here hn)
  · exact exists_policy_of_force

/-- **제어의 장벽.** 어떤 정책도 `Q`를 보장하지 못한다는 것은,
`p`를 품고 `Q`를 피하는 지킬 수 있는 영역이 있다는 것과 정확히 같다. -/
theorem no_guarantee_iff_guardable [Nonempty O] (W : Intervention S O) (Q : S → Prop) (p : S) :
    (¬ ∃ π, Guarantees W π p Q) ↔
      ∃ X : S → Prop, X p ∧ (∀ s, X s → ¬ Q s) ∧ Guardable W X := by
  rw [guarantee_iff_force, not_force_iff_guardable]

/-- 성질 `P`가 보호된다: 어떤 정책도 `P`가 깨지는 일을 보장하지 못한다. -/
theorem protected_iff_guardable_inside [Nonempty O] (W : Intervention S O) (P : S → Prop) (p : S) :
    (¬ ∃ π, Guarantees W π p (fun s => ¬ P s)) ↔
      ∃ X : S → Prop, X p ∧ (∀ s, X s → P s) ∧ Guardable W X := by
  rw [no_guarantee_iff_guardable]
  constructor
  · rintro ⟨X, h₁, h₂, h₃⟩
    exact ⟨X, h₁, fun s hs => Classical.not_not.mp (h₂ s hs), h₃⟩
  · rintro ⟨X, h₁, h₂, h₃⟩
    exact ⟨X, h₁, fun s hs h => h (h₂ s hs), h₃⟩

/-! ## 완전 제어와 완전 도달 -/

/-- 완전 제어 `K`: 어디서 출발해도 어떤 목표든 보장할 수 있다. -/
def FullyControllable (W : Intervention S O) : Prop := ∀ p q, Force W (· = q) p

/-- 강제는 도달을 함의한다. -/
theorem Force.path {W : Intervention S O} {Q : S → Prop} {p : S} (h : Force W Q p) :
    ∃ q, Q q ∧ Path W.Change p q := by
  induction h with
  | here hq => exact ⟨_, hq, .refl _⟩
  | @offer s o _ ih =>
    obtain ⟨t, ht⟩ := W.nonempty s o
    obtain ⟨q, hq, hp⟩ := ih t ht
    exact ⟨q, hq, .step ⟨o, ht⟩ hp⟩

/-- `K ⇒ R`. 그러므로 (R,C,K) 가운데 001과 011은 없다. -/
theorem FullyControllable.fullyReachable {W : Intervention S O} (h : FullyControllable W) :
    FullyReachable W.Change := by
  intro p q
  obtain ⟨q', hq, hp⟩ := (h p q).path
  exact hq ▸ hp

theorem fullyControllable_iff (W : Intervention S O) :
    FullyControllable W ↔ ∀ X : S → Prop, Guardable W X → (∃ p, X p) → ∀ q, X q := by
  constructor
  · rintro h X hX ⟨p, hp⟩ q
    apply Classical.byContradiction
    intro hq
    refine hX.not_force ?_ (h p q) hp
    intro s hs e
    cases e
    exact hq hs
  · intro h p q
    apply Classical.byContradiction
    intro hp
    exact h _ (not_force_guardable W (· = q)) ⟨p, hp⟩ q (.here rfl)

/-- 단 한 상태에서라도 늘 그대로 있을 수 있으면, 다른 상태가 있는 한 완전 제어는 없다. -/
theorem no_full_control_of_one_refuge (W : Intervention S O) (s₀ t : S) (hne : t ≠ s₀)
    (h : ∀ o, W.out s₀ o s₀) : ¬ FullyControllable W := by
  intro hK
  have hX : Guardable W (· = s₀) := by
    intro s hs o; subst hs; exact ⟨_, h o, rfl⟩
  exact hne ((fullyControllable_iff W).mp hK _ hX ⟨s₀, rfl⟩ t)

/-- 모든 상태에서 늘 그대로 있을 수 있으면, 강제로 될 수 있는 것은 이미 그런 것뿐이다. -/
theorem force_trivial_of_refusal (W : Intervention S O) (h : ∀ s o, W.out s o s)
    (Q : S → Prop) (p : S) : Force W Q p ↔ Q p := by
  constructor
  · intro hf
    induction hf with
    | here hq => exact hq
    | offer o _ ih => exact ih _ (h _ o)
  · exact .here

/-! ## 머물 수 없어도 피할 수는 있다: 세 상태의 예 -/

/-- 제안은 하나뿐이고, `start → a`, `a → start` 또는 `a → b`, `b → start`.
고를 수 있는 곳은 `a` 한 군데뿐이다. -/
def dodge : Intervention Three Unit where
  out s _ t := match s with
    | .start => t = .a
    | .a => t = .start ∨ t = .b
    | .b => t = .start
  nonempty s _ := match s with
    | .start => ⟨.a, rfl⟩
    | .a => ⟨.start, .inl rfl⟩
    | .b => ⟨.start, rfl⟩

/-- 모든 상태에 도달할 수 있고(R=1), 어느 상태에도 머물 수 없지만,
`start`와 `a`를 오가며 `b`가 되는 일을 영영 피할 수 있다(K=0). -/
theorem dodge_reachable_restless_unforced :
    FullyReachable dodge.Change ∧ (∀ s o, ¬ dodge.out s o s) ∧
      ¬ Force dodge (· = .b) .start := by
  refine ⟨?_, ?_, ?_⟩
  · have sa : dodge.Change .start .a := ⟨(), rfl⟩
    have as : dodge.Change .a .start := ⟨(), .inl rfl⟩
    have ab : dodge.Change .a .b := ⟨(), .inr rfl⟩
    have bs : dodge.Change .b .start := ⟨(), rfl⟩
    intro p q
    cases p <;> cases q
    · exact .refl _
    · exact .single sa
    · exact .step sa (.single ab)
    · exact .single as
    · exact .refl _
    · exact .single ab
    · exact .single bs
    · exact .step bs (.single sa)
    · exact .refl _
  · intro s o h
    cases s
    · exact absurd h (by intro h; cases h)
    · cases h <;> contradiction
    · exact absurd h (by intro h; cases h)
  · rw [not_force_iff_guardable]
    refine ⟨(· ≠ .b), (by intro h; cases h), fun s hs h => hs h, ?_⟩
    intro s hs o
    cases s
    · exact ⟨.a, rfl, (by intro h; cases h)⟩
    · exact ⟨.start, .inl rfl, (by intro h; cases h)⟩
    · exact absurd rfl hs

/-- 상태가 둘뿐이면, 완전 제어를 막는 길은 어느 한 상태에 늘 머물 수 있는 것뿐이다. -/
theorem two_states_need_refuge (W : Intervention Bool O) (hK : ¬ FullyControllable W) :
    ∃ s, ∀ o, W.out s o s := by
  apply Classical.byContradiction
  intro hno
  apply hK
  have hmove : ∀ s : Bool, ∃ o, ∀ t, W.out s o t → t = !s := by
    intro s
    apply Classical.byContradiction
    intro h
    apply hno
    refine ⟨s, fun o => ?_⟩
    apply Classical.byContradiction
    intro hso
    apply h
    refine ⟨o, fun t ht => ?_⟩
    cases s <;> cases t <;> first | rfl | exact absurd ht hso
  intro p q
  by_cases h : p = q
  · exact .here h
  · obtain ⟨o, ho⟩ := hmove p
    refine .offer o fun t ht => .here ?_
    rw [ho t ht]
    cases p <;> cases q <;> first | rfl | exact absurd rfl h

/-! ## 새 작품이 누구 손에 들어가는가 -/

/-- 당사자의 선택지가 늘면 제어는 강해지지 않는다. -/
theorem Force.anti {W W' : Intervention S O} (h : ∀ s o t, W.out s o t → W'.out s o t)
    {Q : S → Prop} {p : S} (hf : Force W' Q p) : Force W Q p := by
  induction hf with
  | here hq => exact .here hq
  | offer o _ ih => exact .offer o fun t ht => ih t (h _ o t ht)

/-- 제어자가 놓을 수 있는 제안이 늘면 제어는 약해지지 않는다. -/
theorem Force.mono {O' : Type} {W : Intervention S O} {W' : Intervention S O'} (f : O → O')
    (h : ∀ s o t, W'.out s (f o) t → W.out s o t)
    {Q : S → Prop} {p : S} (hf : Force W Q p) : Force W' Q p := by
  induction hf with
  | here hq => exact .here hq
  | offer o _ ih => exact .offer (f o) fun t ht => ih t (h _ o t ht)

/-! ## 마음을 직접 옮기는 것과 접할 세계를 장악하는 것 -/

/-- 직접 제어: 제어자가 경험을 하나 골라 겪게 한다. -/
def direct {E : Type} (step : E → S → S) : Intervention S E where
  out s e t := step e s = t
  nonempty s e := ⟨step e s, rfl⟩

/-- 자유로운 개인: 제안은 하나, 세계의 모든 경험이 늘 앞에 놓여 있다. -/
def free {E : Type} [Nonempty E] (step : E → S → S) : Intervention S Unit where
  out s _ t := ∃ e, step e s = t
  nonempty s _ := by obtain ⟨e⟩ := ‹Nonempty E›; exact ⟨step e s, e, rfl⟩

/-- 세계 장악: 제어자는 앞에 놓일 경험의 목록을 마음대로 줄일 수 있지만,
막을 수 없는 경험 `u`는 언제나 목록에 남는다. -/
def monopoly {E : Type} (step : E → S → S) (u : E → Prop) :
    Intervention S {m : E → Prop // (∃ e, m e) ∧ ∀ e, u e → m e} where
  out s m t := ∃ e, m.1 e ∧ step e s = t
  nonempty s m := by obtain ⟨e, he⟩ := m.2.1; exact ⟨step e s, e, he, rfl⟩

/-- 직접 제어에서는 갈 수 있는 곳이면 어디로든 데려갈 수 있다(K = R). -/
theorem direct_force_iff_path {E : Type} (step : E → S → S) (p q : S) :
    Force (direct step) (· = q) p ↔ Path (fun s t => ∃ e, step e s = t) p q := by
  constructor
  · intro h
    obtain ⟨q', hq, hp⟩ := h.path
    exact hq ▸ hp
  · intro h
    induction h with
    | refl => exact .here rfl
    | step h _ ih =>
      obtain ⟨e, rfl⟩ := h
      exact .offer e fun t ht => ht ▸ ih

/-- **막을 수 없는 경험이 하나도 없으면, 세계를 장악한 제어는 직접 제어와 같다.** -/
theorem monopoly_eq_direct {E : Type} (step : E → S → S) (p q : S) :
    Force (monopoly step (fun _ => False)) (· = q) p ↔ Force (direct step) (· = q) p := by
  constructor
  · intro h
    rw [direct_force_iff_path]
    obtain ⟨q', hq, hp⟩ := h.path
    have : ∀ {a b}, Path (monopoly step (fun _ => False)).Change a b →
        Path (fun s t => ∃ e, step e s = t) a b := by
      intro a b hab
      induction hab with
      | refl => exact .refl _
      | step h _ ih =>
        obtain ⟨m, e, _, rfl⟩ := h
        exact .step ⟨e, rfl⟩ ih
    exact hq ▸ this hp
  · intro h
    refine h.mono (fun e => ⟨(· = e), ⟨e, rfl⟩, fun _ hf => hf.elim⟩) ?_
    rintro s e t ⟨e', he', rfl⟩
    exact he' ▸ rfl

/-- 막을 수 없는 경험만 늘 앞에 놓여 있는 세계. 제안은 하나뿐이다. -/
def onlyUnblockable {E : Type} (step : E → S → S) (u : E → Prop) (hu : ∃ e, u e) :
    Intervention S Unit where
  out s _ t := ∃ e, u e ∧ step e s = t
  nonempty s _ := by obtain ⟨e, he⟩ := hu; exact ⟨step e s, e, he, rfl⟩

/-- **막을 수 없는 경험이 하나라도 있으면, 장악자가 가진 작품은 강제력에 보탬이 되지 않는다.**
막을 수 있는 것을 모두 막는 것이 언제나 최선이고, 그것으로 안 되면 무엇으로도 안 된다. -/
theorem monopoly_force_iff_unblockable {E : Type} (step : E → S → S) (u : E → Prop)
    (hu : ∃ e, u e) (Q : S → Prop) (p : S) :
    Force (monopoly step u) Q p ↔ Force (onlyUnblockable step u hu) Q p := by
  constructor
  · intro h
    induction h with
    | here hq => exact .here hq
    | offer m _ ih =>
      refine .offer () ?_
      rintro t ⟨e, he, ht⟩
      exact ih t ⟨e, m.2.2 e he, ht⟩
  · intro h
    induction h with
    | here hq => exact .here hq
    | offer _ _ ih =>
      refine .offer ⟨u, hu, fun _ he => he⟩ ?_
      rintro t ⟨e, he, ht⟩
      exact ih t ⟨e, he, ht⟩

/-- 그래서 세계 장악 앞에서 지킬 수 있는 영역은, 막을 수 없는 경험만으로 안에 머물 수 있는 영역이다. -/
theorem monopoly_guardable_iff {E : Type} (step : E → S → S) (u : E → Prop) (hu : ∃ e, u e)
    (X : S → Prop) :
    Guardable (monopoly step u) X ↔ ∀ s, X s → ∃ e, u e ∧ X (step e s) := by
  constructor
  · intro h s hs
    obtain ⟨t, ⟨e, he, rfl⟩, ht⟩ := h s hs ⟨u, hu, fun _ he => he⟩
    exact ⟨e, he, ht⟩
  · intro h s hs m
    obtain ⟨e, he, ht⟩ := h s hs
    exact ⟨step e s, ⟨e, m.2.2 e he, rfl⟩, ht⟩

/-- **보호의 출처.** 갈 수는 있는데 강제할 수는 없다면, 가는 길의 어느 상태에서
막을 수 없는 경험이 그 사람을 강제할 수 없는 곳에 남겨 준 것이다. -/
theorem protection_comes_from_unblockable {E : Type} (step : E → S → S) (u : E → Prop)
    {p q : S} (hpath : Path (fun s t => ∃ e, step e s = t) p q)
    (hnf : ¬ Force (monopoly step u) (· = q) p) :
    ∃ s e, Path (fun s t => ∃ e, step e s = t) p s ∧ u e ∧
      ¬ Force (monopoly step u) (· = q) s ∧ ¬ Force (monopoly step u) (· = q) (step e s) := by
  induction hpath with
  | refl => exact absurd (.here rfl) hnf
  | @step s t q' h _ ih =>
    by_cases ht : Force (monopoly step u) (· = q') t
    · obtain ⟨e₀, rfl⟩ := h
      apply Classical.byContradiction
      intro hno
      apply hnf
      refine .offer ⟨fun e => e = e₀ ∨ u e, ⟨e₀, .inl rfl⟩, fun _ h => .inr h⟩ ?_
      rintro t' ⟨e, he, rfl⟩
      cases he with
      | inl he => exact he ▸ ht
      | inr he =>
        apply Classical.byContradiction
        intro hne
        exact hno ⟨s, e, .refl _, he, hnf, hne⟩
    · obtain ⟨s', e, h₁, h₂, h₃⟩ := ih ht
      exact ⟨s', e, .step h h₁, h₂, h₃⟩

/-! ## 선택이 계산될 때 -/

/-- 당사자의 선택 규칙 `c`(이 상태에서 이 제안을 받으면 이렇게 된다)가 완전히 알려진 세계.
제어자에게는 직접 제어와 같은 모양이 된다. -/
def known (c : S → O → S) : Intervention S O := direct fun o s => c s o

/-- 규칙 `c`가 실제로 주어진 선택지 안에서만 고른다. -/
def Lawful (W : Intervention S O) (c : S → O → S) : Prop := ∀ s o, W.out s o (c s o)

/-- 선택 규칙을 아는 제어자에게 제어 문제(F003)는 도달 문제(F001)로 되돌아간다. -/
theorem known_force_iff_path (c : S → O → S) (p q : S) :
    Force (known c) (· = q) p ↔ Path (fun s t => ∃ o, c s o = t) p q :=
  direct_force_iff_path (fun o s => c s o) p q

/-- 규칙을 아는 제어자는 모르는 제어자보다 약하지 않다. -/
theorem Force.known {W : Intervention S O} {c : S → O → S} (hc : Lawful W c)
    {Q : S → Prop} {p : S} (h : Force W Q p) : Force (Intervention.known c) Q p :=
  h.anti fun s o t ht => by
    have : c s o = t := ht
    exact this ▸ hc s o

/-- **보호에는 비밀이 필요 없다.** 강제할 수 없다는 것은, 제어자에게 완전히 알려져도
안전한 선택 규칙이 하나 있다는 것과 정확히 같다. -/
theorem protected_iff_public_rule (W : Intervention S O) (Q : S → Prop) (p : S) :
    ¬ Force W Q p ↔ ∃ c, Lawful W c ∧ ¬ Force (known c) Q p := by
  constructor
  · intro h
    have hex : ∀ s o, ∃ t, W.out s o t ∧ (¬ Force W Q s → ¬ Force W Q t) := by
      intro s o
      by_cases hs : Force W Q s
      · obtain ⟨t, ht⟩ := W.nonempty s o
        exact ⟨t, ht, fun h => absurd hs h⟩
      · obtain ⟨t, h₁, h₂⟩ := not_force_guardable W Q s hs o
        exact ⟨t, h₁, fun _ => h₂⟩
    refine ⟨fun s o => Classical.choose (hex s o),
      fun s o => (Classical.choose_spec (hex s o)).1, ?_⟩
    rw [not_force_iff_guardable]
    refine ⟨fun s => ¬ Force W Q s, h, fun s hs hq => hs (.here hq), fun s hs o => ?_⟩
    exact ⟨_, rfl, (Classical.choose_spec (hex s o)).2 hs⟩
  · rintro ⟨c, hc, h⟩ hf
    exact h (hf.known hc)

/-! ## 들르게 하기와 머물게 하기 -/

/-- `q`에 있는 사람을 `q`에 붙잡아 두는 제안이 있다. -/
def Holds (W : Intervention S O) (q : S) : Prop := ∃ o, ∀ t, W.out q o t → t = q

/-- 상태 `q`에 들러 그 뒤로 계속 머물게 하는 정책이 있다는 것은,
`q`에 들르게 할 수 있고 `q`에서 붙잡아 둘 수 있다는 것과 같다. -/
theorem stay_iff [Nonempty O] (W : Intervention S O) (p q : S) :
    (∃ π, ∀ x : Nat → S, x 0 = p → Follows W π x → ∃ n, ∀ m, n ≤ m → x m = q) ↔
      Force W (· = q) p ∧ Holds W q := by
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨(guarantee_iff_force W _ p).mp ⟨π, fun x h0 hx => ?_⟩, ?_⟩
    · obtain ⟨n, hn⟩ := hπ x h0 hx
      exact ⟨n, hn n (Nat.le_refl n)⟩
    · apply Classical.byContradiction
      intro hno
      -- `q`에 설 때마다 떠나는 사람.
      have hex : ∀ s o, ∃ t, W.out s o t ∧ (s = q → t ≠ q) := by
        intro s o
        by_cases hs : s = q
        · subst hs
          apply Classical.byContradiction
          intro h
          exact hno ⟨o, fun t ht => Classical.byContradiction fun hne => h ⟨t, ht, fun _ => hne⟩⟩
        · obtain ⟨t, ht⟩ := W.nonempty s o
          exact ⟨t, ht, fun h => absurd h hs⟩
      let d : S → O → S := fun s o => Classical.choose (hex s o)
      have hd : ∀ s o, W.out s o (d s o) := fun s o => (Classical.choose_spec (hex s o)).1
      have hplay := fun n π s => (play_spec (X := fun _ => True) hd (fun _ _ _ => trivial) n π s
        trivial).2
      have hstep : ∀ n π s, ∃ o, play d π s (n + 1) = d (play d π s n) o := by
        intro n
        induction n with
        | zero => intro π s; exact ⟨_, rfl⟩
        | succ n ih => intro π s; exact ih (fun h => π (s :: h)) (d s (π [s]))
      obtain ⟨n, hn⟩ := hπ (play d π p) rfl (fun n => hplay n π p)
      obtain ⟨o, ho⟩ := hstep n π p
      have h₁ := hn n (Nat.le_refl n)
      have h₂ := hn (n + 1) (Nat.le_succ n)
      rw [ho, h₁] at h₂
      exact (Classical.choose_spec (hex q o)).2 rfl h₂
  · rintro ⟨hf, o, ho⟩
    obtain ⟨π, hπ⟩ := exists_policy_of_force hf
    -- `q`를 한 번이라도 지난 뒤로는 붙잡는 제안만 한다.
    let π' : Policy S O := fun h => @ite _ (q ∈ h) (Classical.propDecidable _) o (π h)
    refine ⟨π', fun x h0 hx => ?_⟩
    have mem_hist : ∀ (n : Nat) (x : Nat → S) (k : Nat), k ≤ n → x k ∈ hist x n := by
      intro n
      induction n with
      | zero => intro x k hk; cases Nat.le_zero.mp hk; exact List.mem_singleton.mpr rfl
      | succ n ih =>
        intro x k hk
        cases k with
        | zero => exact List.mem_cons_self ..
        | succ k => exact List.mem_cons_of_mem _ (ih (fun j => x (j + 1)) k (Nat.le_of_succ_le_succ hk))
    have hist_mem : ∀ (n : Nat) (x : Nat → S), q ∈ hist x n → ∃ k, x k = q := by
      intro n
      induction n with
      | zero => intro x h; exact ⟨0, (List.mem_singleton.mp h).symm⟩
      | succ n ih =>
        intro x h
        cases List.mem_cons.mp h with
        | inl h => exact ⟨0, h.symm⟩
        | inr h => obtain ⟨k, hk⟩ := ih _ h; exact ⟨k + 1, hk⟩
    have hvisit : ∃ n, x n = q := by
      apply Classical.byContradiction
      intro hno
      apply hno
      refine hπ x h0 fun n => ?_
      have hn := hx n
      have : π' (hist x n) = π (hist x n) := if_neg fun h => hno (hist_mem n x h)
      rw [this] at hn
      exact hn
    obtain ⟨n, hn⟩ := hvisit
    refine ⟨n, fun m hm => ?_⟩
    induction hm with
    | refl => exact hn
    | @step m hm ih =>
      have h₁ := hx m
      have : π' (hist x m) = o := if_pos (hn ▸ mem_hist m x n hm)
      rw [this, ih] at h₁
      exact ho _ h₁

end Intervention

end TasteQueue
