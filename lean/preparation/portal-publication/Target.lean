import Mathlib

open scoped BigOperators

def rankOneMeasurement {N : ℕ} (v : Fin N → Fin 4 → ℂ) : Prop :=
  (∀ a, v a ≠ 0) ∧
  ∀ i j : Fin 4,
    (∑ a, v a i * star (v a j)) = (if i = j then 1 else 0)

def everyFourSpan {N : ℕ} (v : Fin N → Fin 4 → ℂ) : Prop :=
  ∀ s : Finset (Fin N), s.card = 4 →
    Submodule.span ℂ (v '' (s : Set (Fin N))) = ⊤

def symmetricProduct (v : Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  fun i j => v i * v j

def wishpool_target_prop : Prop :=
  ∀ N : ℕ, 8 ≤ N → N ≤ 10 →
    (∃ v : Fin N → Fin 4 → ℂ, rankOneMeasurement v ∧ everyFourSpan v ∧
      ¬ LinearIndependent ℂ (fun a => symmetricProduct (v a))) ∧
    (∃ v : Fin N → Fin 4 → ℂ, rankOneMeasurement v ∧ everyFourSpan v ∧
      LinearIndependent ℂ (fun a => symmetricProduct (v a)))
