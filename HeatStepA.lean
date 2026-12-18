import HeatStepAThreshold
import IncA

/-! # One-step contraction above the interpolation threshold

The incidence estimate supplies the two sparse sections in the weighted
pairing bound. Truncating the new law at a fraction of its previous squared
norm then gives the desired contraction.
-/

open Finset
open scoped Classical
noncomputable section
namespace MiMC.Envelope

variable {α : Type} [Field α] [Fintype α]

theorem incSpec_valid (hq : Fintype.card α % 3 = 2) (h : ℕ) : Heat.IncSpec hq h := by
  intro E e fe ι ω h3 hω hinj d F hF hd
  exact incidenceA hq ι ω h3 hω hinj F hF hd

/-- Contraction for the positive cubic walk. Here `v` is any probability
mass function on ordered lists of `h` distinct field elements. -/
theorem heat_step (hq : Fintype.card α % 3 = 2) {h : ℕ} {r D : ℝ}
    (hh : 2 ≤ h) (hr : 0 < r) (hr1 : r ≤ 1/1000)
    (hhq : 1000 * (h:ℝ) ≤ r * Fintype.card α)
    (hD : D = (h:ℝ)^4 ∨ ∃ V : AddSubgroup α, 256 * (h:ℝ)/r + 1 ≤ (Nat.card V:ℝ) ∧
      D = (h:ℝ) * (Nat.card V:ℝ)^2)
    (v : (Fin h ↪ α) → ℝ) (hv : ∀ x, 0 ≤ v x) (hm : (∑ x, v x) = 1)
    (hb : 1/(r*(r^3*Fintype.card α/(10^12*D))^h) < ∑ x, v x ^ 2) :
    (∑ x, step hq v x ^ 2) ≤ Real.sqrt r * ∑ x, v x ^ 2 :=
  Heat.step_bound hq (incSpec_valid hq h) hh hr hr1 hhq hD v hv hm hb

end MiMC.Envelope
end
