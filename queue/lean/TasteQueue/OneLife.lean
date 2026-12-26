import TasteQueue.World

/-! # 한 번뿐인 생애에서 알 수 있는 것과 없는 것

대기열 원고 `queue/claude-one-life.md`의 형식 증명. 채택된 결과가 아니다.
-/

namespace TasteQueue

/-- 모든 경험을 시도할 수 있는 세계. 반응은 상태와 경험에 함께 달려 있다. -/
structure Machine (S E Y : Type) where
  step : S → E → S
  resp : S → E → Y

namespace Machine

variable {S E Y : Type}

/-- 경험열 `w`를 차례로 겪은 뒤의 상태. -/
def run (M : Machine S E Y) : List E → S → S
  | [], s => s
  | e :: w, s => M.run w (M.step s e)

/-- 경험열 `w`를 겪는 동안의 반응 기록. -/
def record (M : Machine S E Y) : List E → S → List Y
  | [], _ => []
  | e :: w, s => M.resp s e :: M.record w (M.step s e)

variable (M : Machine S E Y)

theorem run_append (u v : List E) (s : S) : M.run (u ++ v) s = M.run v (M.run u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons e u ih => exact ih (M.step s e)

theorem record_append (u v : List E) (s : S) :
    M.record (u ++ v) s = M.record u s ++ M.record v (M.run u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons e u ih => exact congrArg (M.resp s e :: ·) (ih (M.step s e))

theorem record_length (w : List E) (s : S) : (M.record w s).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih => exact congrArg (· + 1) (ih (M.step s e))

theorem record_append_eq {u v : List E} {p q : S} :
    M.record (u ++ v) p = M.record (u ++ v) q ↔
      M.record u p = M.record u q ∧ M.record v (M.run u p) = M.record v (M.run u q) := by
  rw [record_append, record_append]
  constructor
  · intro h
    exact List.append_inj h (by rw [record_length, record_length])
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]

/-- 예측적 동치: 어떤 경험열에도 같은 반응 기록을 낸다. -/
def Sim (p q : S) : Prop := ∀ w, M.record w p = M.record w q

variable {M}

theorem Sim.refl (p : S) : M.Sim p p := fun _ => rfl
theorem Sim.symm {p q : S} (h : M.Sim p q) : M.Sim q p := fun w => (h w).symm
theorem Sim.trans {p q r : S} (h₁ : M.Sim p q) (h₂ : M.Sim q r) : M.Sim p r :=
  fun w => (h₁ w).trans (h₂ w)

/-- **결정론 세계에서 같은 경험은 두 사람 사이의 차이를 만들지 않는다.** 드러낼 뿐이다. -/
theorem Sim.run {p q : S} (h : M.Sim p q) (w : List E) : M.Sim (M.run w p) (M.run w q) :=
  fun v => (M.record_append_eq.mp (h (w ++ v))).2

end Machine

/-- 000의 부분적인 세계를, 겪을 수 없는 경험도 시도해 볼 수 있는 세계로 읽는다.
시도가 불가능하면 상태는 그대로이고 "겪을 수 없음"이 보인다. 이 두 가지는 모형의 선택이다. -/
def World.attempt {S E Y : Type} (W : World S E Y) : Machine S E (Option Y) where
  step s e := match W.act s e with
    | none => s
    | some r => r.1
  resp s e := (W.act s e).map Prod.snd

/-- 그렇게 읽어도 예측적 동치는 000의 것과 같다. -/
theorem World.sim_iff_attempt {S E Y : Type} (W : World S E Y) (p q : S) :
    W.Sim p q ↔ W.attempt.Sim p q := by
  constructor
  · intro h w
    induction w generalizing p q with
    | nil => rfl
    | cons e w ih =>
      have h₁ := h [e]
      show (W.act p e).map Prod.snd :: _ = (W.act q e).map Prod.snd :: _
      cases hp : W.act p e with
      | none =>
        cases hq : W.act q e with
        | none =>
          have hp' : W.attempt.step p e = p := by simp only [World.attempt, hp]
          have hq' : W.attempt.step q e = q := by simp only [World.attempt, hq]
          rw [hp', hq', ih p q h]
        | some r => simp [World.record, hp, hq] at h₁
      | some r =>
        cases hq : W.act q e with
        | none => simp [World.record, hp, hq] at h₁
        | some r' =>
          obtain ⟨hy, hs⟩ := World.Sim.act W h (p' := r.1) (q' := r'.1) (y := r.2) (y' := r'.2) hp hq
          have hp' : W.attempt.step p e = r.1 := by simp only [World.attempt, hp]
          have hq' : W.attempt.step q e = r'.1 := by simp only [World.attempt, hq]
          rw [hp', hq', ih _ _ hs]
          simp [hy]
  · intro h w
    induction w generalizing p q with
    | nil => rfl
    | cons e w ih =>
      have h₁ : W.attempt.resp p e = W.attempt.resp q e := List.head_eq_of_cons_eq (h [e])
      have h₂ : W.attempt.Sim (W.attempt.step p e) (W.attempt.step q e) := h.run [e]
      show (W.act p e).bind _ = (W.act q e).bind _
      cases hp : W.act p e with
      | none =>
        cases hq : W.act q e with
        | none => rfl
        | some r => simp [World.attempt, hp, hq] at h₁
      | some r =>
        cases hq : W.act q e with
        | none => simp [World.attempt, hp, hq] at h₁
        | some r' =>
          have hp' : W.attempt.step p e = r.1 := by simp only [World.attempt, hp]
          have hq' : W.attempt.step q e = r'.1 := by simp only [World.attempt, hq]
          rw [hp', hq'] at h₂
          have hy : r.2 = r'.2 := by simpa [World.attempt, hp, hq] using h₁
          show (W.record w r.1).map (r.2 :: ·) = (W.record w r'.1).map (r'.2 :: ·)
          rw [ih _ _ h₂, hy]

namespace Machine

variable {S E Y : Type} (M : Machine S E Y)

/-! ## 지금 누구인가: 후보가 유한하면 알 수 있다 -/

/-- **지금은 안다(귀환).** 후보가 유한하면, 어떤 경험열 `w`를 겪은 뒤에는
그동안의 기록만으로 지금의 상태가(예측적 동치까지) 정해진다. -/
theorem homing (l : List S) :
    ∃ w, ∀ p ∈ l, ∀ q ∈ l, M.record w p = M.record w q → M.Sim (M.run w p) (M.run w q) := by
  induction l with
  | nil => exact ⟨[], fun p hp => absurd hp (List.not_mem_nil)⟩
  | cons a l ih =>
    obtain ⟨w, hw⟩ := ih
    by_cases hbad : ∃ b ∈ l, M.record w a = M.record w b ∧ ¬ M.Sim (M.run w a) (M.run w b)
    · -- 기록은 같은데 지금이 다른 `b`가 있으면, 둘을 가르는 `v`를 이어서 겪게 한다.
      obtain ⟨b, hb, hab, hns⟩ := hbad
      have : ∃ v, M.record v (M.run w a) ≠ M.record v (M.run w b) := by
        apply Classical.byContradiction
        intro h
        exact hns fun v => Classical.byContradiction fun hv => h ⟨v, hv⟩
      obtain ⟨v, hv⟩ := this
      have key : ∀ c ∈ l, M.record (w ++ v) a ≠ M.record (w ++ v) c := by
        intro c hc h
        obtain ⟨h₁, h₂⟩ := M.record_append_eq.mp h
        exact hv (h₂.trans ((hw c hc b hb (h₁.symm.trans hab)) v))
      refine ⟨w ++ v, ?_⟩
      intro p hp q hq hpq
      cases List.mem_cons.mp hp with
      | inl hpa =>
        cases List.mem_cons.mp hq with
        | inl hqa => rw [hpa, hqa]; exact Sim.refl _
        | inr hql => exact absurd (hpa ▸ hpq) (key q hql)
      | inr hpl =>
        cases List.mem_cons.mp hq with
        | inl hqa => exact absurd (hqa ▸ hpq).symm (key p hpl)
        | inr hql =>
          rw [run_append, run_append]
          exact (hw p hpl q hql (M.record_append_eq.mp hpq).1).run v
    · refine ⟨w, ?_⟩
      have key : ∀ c ∈ l, M.record w a = M.record w c → M.Sim (M.run w a) (M.run w c) :=
        fun c hc h => Classical.byContradiction fun hn => hbad ⟨c, hc, h, hn⟩
      intro p hp q hq hpq
      cases List.mem_cons.mp hp with
      | inl hpa =>
        cases List.mem_cons.mp hq with
        | inl hqa => rw [hpa, hqa]; exact Sim.refl _
        | inr hql => rw [hpa] at hpq ⊢; exact key q hql hpq
      | inr hpl =>
        cases List.mem_cons.mp hq with
        | inl hqa => rw [hqa] at hpq ⊢; exact (key p hpl hpq.symm).symm
        | inr hql => exact hw p hpl q hql hpq

/-! ## 처음 누구였는가: 모를 수 있다. 복제할 수 있으면 안다 -/

/-- 앞선 반응을 보고 다음 경험을 고르는 실험. -/
inductive Exp (E Y : Type)
  | stop : Exp E Y
  | ask (e : E) (next : Y → Exp E Y) : Exp E Y

/-- 상태 `s`의 사람에게 실험을 했을 때 남는 기록. -/
def transcript (M : Machine S E Y) : Exp E Y → S → List (E × Y)
  | .stop, _ => []
  | .ask e next, s => (e, M.resp s e) :: M.transcript (next (M.resp s e)) (M.step s e)

inductive Past
  | a | b | c

inductive Work
  | x | y

/-- 어느 작품을 먼저 겪든, 두 과거의 차이 하나가 영영 사라지는 세계. -/
def dilemma : Machine Past Work Bool where
  step
    | .a, .x => .a
    | .b, .x => .a
    | .c, .x => .c
    | .a, .y => .a
    | .b, .y => .b
    | .c, .y => .b
  resp
    | .a, .x => false
    | .b, .x => false
    | .c, .x => true
    | .a, .y => true
    | .b, .y => false
    | .c, .y => false

/-- **처음은 모를 수 있다.** 세 과거는 둘씩은 언제나 구별할 수 있는데도,
어떤 실험을 하든 서로 다른 두 과거가 똑같은 기록을 남긴다. -/
theorem origin_can_be_lost :
    (∀ p q : Past, p ≠ q → ¬ dilemma.Sim p q) ∧
      ∀ x : Exp Work Bool, ∃ p q : Past, p ≠ q ∧
        dilemma.transcript x p = dilemma.transcript x q := by
  constructor
  · intro p q hne h
    cases p <;> cases q <;>
      first
        | exact absurd rfl hne
        | exact absurd (h [.x]) (by decide)
        | exact absurd (h [.y]) (by decide)
  · intro x
    cases x with
    | stop => exact ⟨.a, .b, (by intro h; cases h), rfl⟩
    | ask e next =>
      cases e with
      | x => exact ⟨.a, .b, (by intro h; cases h), rfl⟩
      | y => exact ⟨.b, .c, (by intro h; cases h), rfl⟩

/-- **처음이 지워지는 까닭은 하나뿐이다.** 서로 다른 두 사람이 똑같이 반응하면서 같은 사람이 되는
일(말없이 합쳐짐)이 없다면, 후보가 유한할 때 한 생애의 기록만으로 처음도 안다. -/
theorem origin_known_of_no_silent_merge
    (h : ∀ s t e, M.resp s e = M.resp t e → M.Sim (M.step s e) (M.step t e) → M.Sim s t)
    (l : List S) : ∃ w, ∀ p ∈ l, ∀ q ∈ l, M.record w p = M.record w q → M.Sim p q := by
  have back : ∀ w p q, M.record w p = M.record w q → M.Sim (M.run w p) (M.run w q) →
      M.Sim p q := by
    intro w
    induction w with
    | nil => intro p q _ hs; exact hs
    | cons e w ih =>
      intro p q hr hs
      exact h p q e (List.head_eq_of_cons_eq hr) (ih _ _ (List.tail_eq_of_cons_eq hr) hs)
  obtain ⟨w, hw⟩ := M.homing l
  exact ⟨w, fun p hp q hq hr => back w p q hr (hw p hp q hq hr)⟩

/-- **복제하면 처음도 안다.** 후보가 유한하면, 처음 상태의 복제본 유한 개에
각각 다른 경험열을 겪게 하여 처음 상태를(예측적 동치까지) 알아낼 수 있다. -/
theorem copies_identify_origin (l : List S) :
    ∃ ws : List (List E), ∀ p ∈ l, ∀ q ∈ l,
      (∀ w ∈ ws, M.record w p = M.record w q) → M.Sim p q := by
  -- 상태 하나와 목록 전체를 먼저 가른다.
  have one : ∀ (a : S) (l : List S), ∃ ws : List (List E), ∀ q ∈ l,
      (∀ w ∈ ws, M.record w a = M.record w q) → M.Sim a q := by
    intro a l
    induction l with
    | nil => exact ⟨[], fun q hq => absurd hq (List.not_mem_nil)⟩
    | cons b l ih =>
      obtain ⟨ws, hws⟩ := ih
      by_cases hab : M.Sim a b
      · refine ⟨ws, fun q hq h => ?_⟩
        cases List.mem_cons.mp hq with
        | inl hqb => exact hqb ▸ hab
        | inr hql => exact hws q hql h
      · have : ∃ v, M.record v a ≠ M.record v b := by
          apply Classical.byContradiction
          intro h
          exact hab fun v => Classical.byContradiction fun hv => h ⟨v, hv⟩
        obtain ⟨v, hv⟩ := this
        refine ⟨v :: ws, fun q hq h => ?_⟩
        cases List.mem_cons.mp hq with
        | inl hqb => exact absurd (hqb ▸ h v (List.mem_cons_self ..)) hv
        | inr hql => exact hws q hql fun w hw => h w (List.mem_cons_of_mem _ hw)
  have all : ∀ l' : List S, ∃ ws : List (List E), ∀ p ∈ l', ∀ q ∈ l,
      (∀ w ∈ ws, M.record w p = M.record w q) → M.Sim p q := by
    intro l'
    induction l' with
    | nil => exact ⟨[], fun p hp => absurd hp (List.not_mem_nil)⟩
    | cons a l' ih =>
      obtain ⟨ws, hws⟩ := ih
      obtain ⟨vs, hvs⟩ := one a l
      refine ⟨vs ++ ws, fun p hp q hq h => ?_⟩
      cases List.mem_cons.mp hp with
      | inl hpa =>
        subst hpa
        exact hvs q hq fun w hw => h w (List.mem_append_left _ hw)
      | inr hpl => exact hws p hpl q hq fun w hw => h w (List.mem_append_right _ hw)
  exact all l

/-! ## 세계 전체: 상한과 되돌아옴 -/

/-- 시각 `n`까지는 원래 세계와 똑같다가 그 순간 반응 하나가 뒤집히는 세계. -/
def lateChange (flip : Y → Y) (n : Nat) : Machine (S × Nat) E Y where
  step s e := (M.step s.1 e, s.2 + 1)
  resp s e := if s.2 = n then flip (M.resp s.1 e) else M.resp s.1 e

theorem lateChange_run (flip : Y → Y) (n : Nat) (w : List E) (s : S) (k : Nat) :
    (M.lateChange flip n).run w (s, k) = (M.run w s, k + w.length) := by
  induction w generalizing s k with
  | nil => rfl
  | cons e w ih =>
    show (M.lateChange flip n).run w (M.step s e, k + 1) = (M.run w (M.step s e), k + (w.length + 1))
    rw [ih]
    congr 1
    omega

theorem lateChange_record (flip : Y → Y) (n : Nat) (w : List E) (s : S) (k : Nat)
    (h : k + w.length ≤ n) : (M.lateChange flip n).record w (s, k) = M.record w s := by
  induction w generalizing s k with
  | nil => rfl
  | cons e w ih =>
    have hk : k ≠ n := by simp only [List.length_cons] at h; omega
    show (if k = n then _ else M.resp s e) :: (M.lateChange flip n).record w (M.step s e, k + 1) = _
    rw [if_neg hk, ih _ _ (by simp only [List.length_cons] at h; omega)]
    rfl

/-- **상한이 없으면 모른다.** 길이 `n` 이하의 모든 기록이 똑같으면서도 다른 세계가 늘 있다.
길이가 묶인 실험이라면 복제본을 아무리 많이 써도 마찬가지다. -/
theorem no_finite_record_identifies_world (flip : Y → Y) (hflip : ∀ y, flip y ≠ y)
    [Nonempty E] (s : S) (n : Nat) :
    (∀ w : List E, w.length ≤ n → (M.lateChange flip n).record w (s, 0) = M.record w s) ∧
      ∃ w : List E, (M.lateChange flip n).record w (s, 0) ≠ M.record w s := by
  refine ⟨fun w hw => M.lateChange_record flip n w s 0 (by omega), ?_⟩
  obtain ⟨e⟩ := ‹Nonempty E›
  refine ⟨List.replicate n e ++ [e], fun h => ?_⟩
  rw [record_append, record_append,
    M.lateChange_record flip n _ s 0 (by rw [List.length_replicate]; omega),
    lateChange_run, List.length_replicate] at h
  have h' := List.append_cancel_left h
  have h'' : (if 0 + n = n then flip (M.resp (M.run (List.replicate n e) s) e)
      else M.resp (M.run (List.replicate n e) s) e) = M.resp (M.run (List.replicate n e) s) e :=
    List.head_eq_of_cons_eq h'
  rw [if_pos (by omega)] at h''
  exact hflip _ h''

/-- **되돌아올 수 있으면 세계 전체를 안다.** 유한한 후보 가운데 `p`에서 시작한 생애가
어디서든 처음으로 돌아올 길을 가지면, 같은 기록을 남긴 `q`의 세계에는
`p`가 될 수 있는 모든 상태와 똑같이 반응하는 상태가 있다. -/
theorem world_from_one_life (l : List S) :
    ∃ w, ∀ p ∈ l, ∀ q ∈ l, M.record w p = M.record w q →
      (∀ u, ∃ v, M.run v (M.run u p) = p) →
      ∀ u, ∃ v, M.Sim (M.run u p) (M.run v q) := by
  obtain ⟨w, hw⟩ := M.homing l
  refine ⟨w, fun p hp q hq h hret u => ?_⟩
  obtain ⟨v₀, hv₀⟩ := hret w
  refine ⟨w ++ (v₀ ++ u), ?_⟩
  have := (hw p hp q hq h).run (v₀ ++ u)
  rw [run_append M v₀ u (M.run w p), hv₀] at this
  rw [run_append]
  exact this

/-! ## 모르고도 바꾸기: 눈먼 제어, 반응만 보는 제어 -/

/-- 둘씩 합칠 수 있으면 유한한 모두를 한꺼번에 합칠 수 있다(동기화). -/
theorem blind_merge (l : List S) (h : ∀ p q, ∃ w, M.run w p = M.run w q) :
    ∃ w, ∀ p ∈ l, ∀ q ∈ l, M.run w p = M.run w q := by
  induction l with
  | nil => exact ⟨[], fun p hp => absurd hp (List.not_mem_nil)⟩
  | cons a l ih =>
    obtain ⟨w, hw⟩ := ih
    cases l with
    | nil =>
      refine ⟨w, fun p hp q hq => ?_⟩
      rw [List.mem_singleton.mp hp, List.mem_singleton.mp hq]
    | cons b l =>
      obtain ⟨v, hv⟩ := h (M.run w a) (M.run w b)
      have hb : ∀ p ∈ a :: b :: l, M.run (w ++ v) p = M.run v (M.run w b) := by
        intro p hp
        rw [run_append]
        cases List.mem_cons.mp hp with
        | inl hpa => rw [hpa, hv]
        | inr hpl => rw [hw p hpl b (List.mem_cons_self ..)]
      exact ⟨w ++ v, fun p hp q hq => (hb p hp).trans (hb q hq).symm⟩

/-- **눈먼 완전 제어의 조건.** 누구인지도 모르고 반응도 보지 않은 채 모두를 원하는 상태로
만들 수 있다는 것은, 어디로든 갈 수 있고(R) 어느 두 사람이든 같은 경험으로
똑같아질 수 있다는 것과 같다. -/
theorem blind_control_iff (l : List S) (hl : ∀ s, s ∈ l) :
    (∀ q, ∃ w, ∀ p, M.run w p = q) ↔
      (∀ p q, ∃ w, M.run w p = q) ∧ ∀ p q, ∃ w, M.run w p = M.run w q := by
  constructor
  · intro h
    refine ⟨fun p q => ?_, fun p q => ?_⟩
    · obtain ⟨w, hw⟩ := h q; exact ⟨w, hw p⟩
    · obtain ⟨w, hw⟩ := h q; exact ⟨w, (hw p).trans (hw q).symm⟩
  · rintro ⟨hR, hm⟩ q
    obtain ⟨w, hw⟩ := M.blind_merge l hm
    obtain ⟨v, hv⟩ := hR (M.run w q) q
    refine ⟨w ++ v, fun p => ?_⟩
    rw [run_append, hw p (hl p) q (hl q), hv]

/-- 어떤 경험도 두 사람을 똑같게 만들지 않는 세계에서는 눈먼 제어가 불가능하다. -/
theorem no_blind_merge_of_injective (h : ∀ e s t, M.step s e = M.step t e → s = t)
    (w : List E) (p q : S) (hw : M.run w p = M.run w q) : p = q := by
  induction w generalizing p q with
  | nil => exact hw
  | cons e w ih => exact h e p q (ih _ _ hw)

/-- **반응만 보는 완전 제어.** 유한하고 어디로든 갈 수 있는 세계에서는, 처음 누구였는지
끝내 모르더라도 반응만 보고 누구든 원하는 상태로(예측적 동치까지) 데려갈 수 있다. -/
theorem control_by_responses (l : List S) (hR : ∀ p q, ∃ w, M.run w p = q) (q : S) :
    ∃ (w : List E) (plan : List Y → List E), ∀ p ∈ l,
      M.Sim (M.run (plan (M.record w p)) (M.run w p)) q := by
  obtain ⟨w, hw⟩ := M.homing l
  let plan : List Y → List E := fun r =>
    @dite _ (∃ p₀ ∈ l, M.record w p₀ = r) (Classical.propDecidable _)
      (fun h => Classical.choose (hR (M.run w (Classical.choose h)) q)) (fun _ => [])
  refine ⟨w, plan, fun p hp => ?_⟩
  have hex : ∃ p₀ ∈ l, M.record w p₀ = M.record w p := ⟨p, hp, rfl⟩
  have hplan : plan (M.record w p) =
      Classical.choose (hR (M.run w (Classical.choose hex)) q) := dif_pos hex
  have h₀ := Classical.choose_spec hex
  have h₁ := Classical.choose_spec (hR (M.run w (Classical.choose hex)) q)
  have h₂ := (hw p hp _ h₀.1 h₀.2.symm).run (plan (M.record w p))
  rw [hplan] at h₂ ⊢
  rw [h₁] at h₂
  exact h₂

end Machine

/-! ## 말해 버린 예측 -/

/-- 예측을 듣고 반응하는 사람. `f none`은 아무 말도 듣지 않았을 때의 반응,
`f (some y)`는 "당신은 `y`라고 반응할 것이다"를 들었을 때의 반응이다. -/
abbrev Listener (Y : Type) := Option Y → Y

/-- 말하지 않은 예측은 언제나 맞을 수 있다. -/
theorem silent_prediction_exists {Y : Type} (f : Listener Y) : ∃ c, f none = c := ⟨_, rfl⟩

/-- **청개구리.** 반응이 두 가지 이상이면, 어떤 예측이든 듣는 순간 틀리게 만드는 사람이 있다. -/
theorem contrarian_exists {Y : Type} {a b : Y} (hab : a ≠ b) :
    ∃ f : Listener Y, ∀ c, f (some c) ≠ c := by
  refine ⟨fun
    | none => a
    | some c => @ite _ (c = a) (Classical.propDecidable _) b a, fun c => ?_⟩
  show @ite _ (c = a) (Classical.propDecidable _) b a ≠ c
  by_cases h : c = a
  · rw [if_pos h, h]; exact hab.symm
  · rw [if_neg h]; exact fun h' => h h'.symm

/-- 반응이 한 가지뿐이면 청개구리는 없다. -/
theorem no_contrarian_of_single_response {Y : Type} (h : ∀ a b : Y, a = b) (f : Listener Y)
    (c : Y) : f (some c) = c := h _ _

/-- 이진 반응이면, 예측을 들은 사람은 네 종류뿐이다:
늘 좋아함, 늘 싫어함, 들은 대로 되는 사람, 들은 반대로 되는 사람. -/
theorem four_listeners (g : Bool → Bool) :
    (∀ y, g y = true) ∨ (∀ y, g y = false) ∨ (∀ y, g y = y) ∨ (∀ y, g y = !y) := by
  cases h₁ : g true <;> cases h₂ : g false
  · exact .inr (.inl fun y => by cases y <;> assumption)
  · exact .inr (.inr (.inr fun y => by cases y <;> assumption))
  · exact .inr (.inr (.inl fun y => by cases y <;> assumption))
  · exact .inl fun y => by cases y <;> assumption

end TasteQueue
