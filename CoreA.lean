import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # The rectangular table and its pairings -/
open Finset Equiv Matrix
noncomputable section
namespace MiMC.Envelope
variable {α M I : Type}
def relcor [Fintype α] [DecidableEq α] (f : (I → α) → ℝ) (x y : I → α) :=
  (∑ γ : Perm α, f (γ ∘ x) * f (γ ∘ y))/Fintype.card (Perm α)

def EraseA.poolTable (b t : ℕ) (f : (Fin b ⊕ Fin t → α) → ℝ) (W : Fin b × Bool → α) :
    Matrix (Fin b → Bool) (Fin t → α) ℝ :=
  Matrix.of fun J X => f (Sum.elim (fun a => W (a,J a)) X)

def PredictA.colMatch [Fintype α] [Fintype I] [DecidableEq α] {t : ℕ}
    (D : (M → α) → Matrix I (Fin t → α) ℝ) (W : M → α) (π : Perm α) : ℝ :=
  (∑ γ : Perm α, ∑ X : Fin t → α, ∑ i,
    D (γ ∘ W) i (γ ∘ X) * D (γ ∘ W) i (γ ∘ π ∘ X)) / Fintype.card (Perm α)
end MiMC.Envelope
end
