/-! # Finite deterministic taste-state transitions
These are elementary mathematical facts, not empirical claims about humans.
-/

namespace Taste

def run {S E : Type} (step : E → S → S) : List E → S → S
  | [], s => s
  | e :: es, s => run step es (step e s)

def Reaches {S E : Type} (step : E → S → S) (p q : S) : Prop :=
  ∃ xs : List E, run step xs p = q

def CanMeet {S E : Type} (step : E → S → S) (p q : S) : Prop :=
  ∃ z : S, Reaches step p z ∧ Reaches step q z

theorem run_preserves {S E V : Type} (step : E → S → S)
    (I : S → V) (h : ∀ e s, I (step e s) = I s)
    (xs : List E) (s : S) : I (run step xs s) = I s := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
    change I (run step es (step e s)) = I s
    exact (ih (step e s)).trans (h e s)

theorem no_meeting_of_distinct_invariants {S E V : Type}
    (step : E → S → S) (I : S → V)
    (h : ∀ e s, I (step e s) = I s)
    (p q : S) (hne : I p ≠ I q) : ¬ CanMeet step p q := by
  intro hm
  obtain ⟨z, ⟨xs, hx⟩, ⟨ys, hy⟩⟩ := hm
  have hp := run_preserves step I h xs p
  have hq := run_preserves step I h ys q
  rw [hx] at hp
  rw [hy] at hq
  exact hne (hp.symm.trans hq)

theorem forgetting_irreversible {S T U : Type}
    (f : S → T) (g : T → U) (p q : S)
    (h : f p = f q) : g (f p) = g (f q) :=
  congrArg g h

#print axioms run_preserves
#print axioms no_meeting_of_distinct_invariants
#print axioms forgetting_irreversible

end Taste
