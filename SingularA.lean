import TupleGapA
/-! # The squared singular gap on ordered, distinct tuples

Use the finite sum characterization of the squared operator norm. The
quotient is unchanged if both sums are normalized by the number of tuples.
The zero function contributes zero, including on a one-point state space.
-/
open Finset
noncomputable section
namespace MiMC.Envelope
variable {α : Type} [Field α] [Fintype α] {k : ℕ}

def twoRoundMean (hq : Fintype.card α % 3 = 2) (F : (Fin k ↪ α) → ℝ)
    (x : Fin k ↪ α) : ℝ :=
  (∑ u, F (x.trans (twoRounds hq u).toEmbedding)) / Fintype.card (α × α)

def squaredSingular (hq : Fintype.card α % 3 = 2) (k : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ F : (Fin k ↪ α) → ℝ, (∑ x, F x) = 0 ∧
    r = (∑ x, twoRoundMean hq F x ^ 2) / (∑ x, F x ^ 2)}

lemma comparison_to_singular [DecidableEq α] (hq : Fintype.card α % 3 = 2)
    (hk : k ≤ Fintype.card α) : g (cubicStep hq) k ≤ 1 - squaredSingular hq k := by
  apply le_sub_comm.mpr
  apply csSup_le
  · exact ⟨_, (fun _ => 0), sum_const_zero, rfl⟩
  rintro _ ⟨F,hF,rfl⟩
  rcases (sum_nonneg (s:=univ) (f:=fun x => F x ^ 2) (fun _ _ => sq_nonneg _)).eq_or_lt with hz|hp
  · rw [← hz,div_zero]
    exact sub_nonneg.mpr (g_le _ _)
  exact (div_le_iff₀ hp).mpr (tuple_gap hq hk F hF)

lemma short_le_card {β : ℝ} (hb3 : β < 1/3) (h : (k:ℝ) ≤ (Fintype.card α:ℝ)^β) :
    k ≤ Fintype.card α := by
  have hq1 : (1:ℝ) ≤ Fintype.card α := by
    exact_mod_cast (show 1 ≤ Fintype.card α from Fintype.card_pos)
  have hs := h.trans (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : β≤1))
  rw [Real.rpow_one] at hs
  exact_mod_cast hs

end MiMC.Envelope
end
