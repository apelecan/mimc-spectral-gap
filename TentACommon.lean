import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Finset
open scoped Classical
noncomputable section
namespace MiMC.Envelope

def HasTent (α E : Type) [Field α] [Fintype α] [Field E] [Fintype E] [Algebra α E]
    (ζ : E) (h s N : ℕ) : Prop :=
  ∃ (S : Finset α) (ψ : (Fin h → E) → ℝ),
    s ≤ S.card ∧ (∀ y, 0 ≤ ψ y) ∧ (∑ y, ψ y ^ 2) = 1 ∧
    (∀ (a : Fin h → E), (∀ j, a j = 1 ∨ a j = ζ ∨ a j = ζ ^ 2) →
      ∀ z ∈ S, (1/2:ℝ) ≤ ∑ y, ψ (fun j => y j + a j * algebraMap α E z) * ψ y) ∧
    (univ.filter (fun y => ψ y ≠ 0)).card ≤ N

end MiMC.Envelope
end
