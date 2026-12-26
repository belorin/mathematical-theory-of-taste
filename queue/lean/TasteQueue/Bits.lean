import TasteQueue.Control

/-! # 도달·계산·제어의 비트표

대기열 원고 `queue/claude-barriers.md`의 형식 증명. 채택된 결과가 아니다.
`FUNDAMENTAL_PROBLEMS.md`가 "나머지 여섯도 존재 증명이 필요하다"고 남긴 부분이다.
-/

namespace TasteQueue

namespace Bits

open Intervention

/-- 작품은 자연수. 0은 `true`로, 1은 `false`로 옮기고, 나머지는 보기만 하는 작품이다. -/
def lively : Nat → Bool → Bool
  | 0, _ => true
  | 1, _ => false
  | _ + 2, s => s

/-- 어떤 작품도 상태를 바꾸지 않는 세계. -/
def still : Nat → Bool → Bool := fun _ s => s

/-- 세계 `step`에서의 완전 도달 `R`. -/
def R (step : Nat → Bool → Bool) : Prop := FullyReachable (fun s t => ∃ e, step e s = t)

theorem lively_reach : R lively := by
  intro p q
  cases q
  · exact .single ⟨1, rfl⟩
  · exact .single ⟨0, rfl⟩

theorem still_not_reach : ¬ R still := by
  intro h
  have hX : Closed (fun s t => ∃ e, still e s = t) (· = true) := by
    rintro s t hs ⟨e, he⟩
    exact he.symm.trans hs
  exact Bool.noConfusion (show false = true from hX.path (h true false) rfl)

/-- 직접 제어에서는 `lively`가 완전히 제어된다: (R,K) = (1,1). -/
theorem lively_direct_control : FullyControllable (direct lively) := by
  intro p q
  rw [direct_force_iff_path]
  exact lively_reach p q

/-- 같은 세계, 같은 작품인데 당사자가 고르면 제어되지 않는다: (R,K) = (1,0). -/
theorem lively_free_no_control : ¬ FullyControllable (free lively) :=
  no_full_control_of_one_refuge _ true false (by decide) (fun _ => ⟨0, rfl⟩)

/-- 아무것도 바뀌지 않는 세계는 직접 제어로도 제어되지 않는다: (R,K) = (0,0). -/
theorem still_no_control : ¬ FullyControllable (direct still) := by
  intro h
  apply still_not_reach
  intro p q
  exact (direct_force_iff_path still p q).mp (h p q)

/-- 대각선 논법: 반응을 계산하는 절차를 어떻게 한 줄로 늘어놓든, 그 목록에 없는 반응 방식이 있다. -/
theorem outside_any_list (φ : Nat → Bool → Nat → Bool) :
    ∃ F : Bool → Nat → Bool, ∀ i, φ i ≠ F :=
  ⟨fun s n => !(φ n s n), fun i h => by
    have := congrFun (congrFun h true) i
    cases hφ : φ i true i <;> simp [hφ] at this⟩

/-- 누가 무엇을 고르는가까지 정한 세계: 전이, 제어 방식, 반응. -/
structure Case where
  O : Type
  step : Nat → Bool → Bool
  control : Intervention Bool O
  resp : Bool → Nat → Bool

/-- **여섯 세계는 모두 있다.** `φ`가 어떤 절차들의 목록이든, `K ⇒ R`만 지키면
(R, C, K)의 어떤 조합도 실현된다. 여기서 `C`는 "반응이 목록 `φ` 안의 절차로 계산된다"이다. -/
theorem six_worlds (φ : Nat → Bool → Nat → Bool) (r c k : Bool) (hkr : k = true → r = true) :
    ∃ W : Case,
      (R W.step ↔ r = true) ∧
      ((∃ i, φ i = W.resp) ↔ c = true) ∧
      (FullyControllable W.control ↔ k = true) := by
  obtain ⟨F, hF⟩ : ∃ F : Bool → Nat → Bool, (∃ i, φ i = F) ↔ c = true := by
    cases c
    · obtain ⟨F, hF⟩ := outside_any_list φ
      exact ⟨F, ⟨fun ⟨i, hi⟩ => absurd hi (hF i), fun h => Bool.noConfusion h⟩⟩
    · exact ⟨φ 0, ⟨fun _ => rfl, fun _ => ⟨0, rfl⟩⟩⟩
  cases r
  · cases k
    · exact ⟨⟨Nat, still, direct still, F⟩,
        ⟨fun h => absurd h still_not_reach, fun h => Bool.noConfusion h⟩, hF,
        ⟨fun h => absurd h still_no_control, fun h => Bool.noConfusion h⟩⟩
    · exact Bool.noConfusion (hkr rfl)
  · cases k
    · exact ⟨⟨Unit, lively, free lively, F⟩,
        ⟨fun _ => rfl, fun _ => lively_reach⟩, hF,
        ⟨fun h => absurd h lively_free_no_control, fun h => Bool.noConfusion h⟩⟩
    · exact ⟨⟨Nat, lively, direct lively, F⟩,
        ⟨fun _ => rfl, fun _ => lively_reach⟩, hF,
        ⟨fun _ => rfl, fun _ => lively_direct_control⟩⟩

end Bits

end TasteQueue
