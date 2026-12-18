import PredictAPosterior
import Mathlib.Algebra.BigOperators.Field

/-! # Transferring agreement estimates through conditional averages -/

open Finset Equiv
noncomputable section
namespace MiMC.Envelope
open PredictA

private lemma sum_upper {Ω : Type} (s : Finset Ω) (F G : Ω → ℝ)
    (L D : ℝ) (hD : 0 ≤ D) (h : ∀ x, F x ≤ L * G x + D) :
    (∑ x ∈ s, F x) / s.card ≤ L * ((∑ x ∈ s, G x) / s.card) + D := by
  refine (div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x)
    (Nat.cast_nonneg _)).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul, add_div, mul_div_assoc]
  by_cases hs : (s.card:ℝ) = 0
  · simpa [hs] using hD
  · rw [mul_div_cancel_left₀ _ hs]

variable {Ω α M : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype M]

omit [Fintype α] in
lemma post_transfer (σ : Ω → Perm α) (W : M → α) (F G : Ω → Ω → ℝ)
    {L D B : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) (hf : ∀ x y, F x y ≤ L * G x y + D)
    (hg : postMean σ W G ≤ B) : postMean σ W F ≤ L * B + D := by
  refine le_trans (b := L * postMean σ W G + D) ?_
    (add_le_add_right (mul_le_mul_of_nonneg_left hg hL) _)
  unfold postMean
  rw [← card_univ]
  exact sum_upper _ _ _ L D hD (fun x => sum_upper _ _ _ L D hD (hf x))

lemma post_row_bound (σ : Ω → Perm α) (W : M → α) (t : ℕ) (ht : 1 ≤ t) {R : ℝ}
    (h : postMean σ W (fun x y => (agree σ x y:ℝ)^1) ≤ R) :
    postMean σ W (fun x y => (agree σ x y:ℝ)^t) ≤ (Fintype.card α:ℝ)^(t-1)*R := by
  refine le_trans (post_transfer σ W _ _ (L := (Fintype.card α:ℝ)^(t-1)) (D := 0)
    (by positivity) le_rfl ?_ h) (by rw [add_zero])
  intro x y
  have he : (agree σ x y:ℝ) ≤ Fintype.card α := Nat.cast_le.mpr (card_le_univ _)
  rw [add_zero]
  calc
    _ = (agree σ x y:ℝ)^(t-1) * (agree σ x y:ℝ)^1 := by
      rw [← pow_add, Nat.sub_add_cancel ht]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (by positivity)

omit [Fintype Ω] in
lemma fixed_agree (σ : Ω → Perm α) (x y : Ω) :
    (univ.filter fun z => ((σ x)⁻¹ * σ y) z = z).card = agree σ x y := by
  unfold agree
  congr 1
  ext z
  simp only [mem_filter,mem_univ,true_and,Perm.mul_apply]
  change (σ x).symm (σ y z) = z ↔ _
  rw [Equiv.symm_apply_eq,eq_comm]

lemma post_col_bound (σ : Ω → Perm α) (W : M → α) (t b : ℕ) (F : Ω → Ω → ℝ)
    {c : ℝ} (hc : 0 < c) (ht : 2*(t:ℝ) ≤ Fintype.card α*c^2)
    (hF : ∀ x y, F x y ≤ 2 * (2:ℝ)^b *
      (c⁻¹ * ((agree σ x y:ℝ)+2*t+Fintype.card α*c^2))^t)
    (h : postMean σ W (fun x y => (agree σ x y:ℝ)^t) ≤ (Fintype.card α*c^2)^t) :
    postMean σ W F ≤ 4*(4*c)^t*(2:ℝ)^b*(Fintype.card α:ℝ)^t := by
  let B := (Fintype.card α:ℝ)*c^2
  let L := 2 * (2:ℝ)^b * (4*c⁻¹)^t
  have hB : 0 ≤ B := by unfold B; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  change 2*(t:ℝ) ≤ B at ht
  refine (post_transfer σ W F _ hL (D := L * B^t) (by positivity) ?_ h).trans ?_
  · intro x y
    let a := (agree σ x y : ℝ)
    have ha : 0 ≤ a := by unfold a; positivity
    have hx : c⁻¹ * (a + 2*t + B) ≤ 4*c⁻¹*max a B := by
      have hu : a + 2*t + B ≤ 4*max a B := by
        linarith only [ht,le_max_left a B, le_max_right a B,ha]
      linarith only [mul_le_mul_of_nonneg_left hu (inv_pos.mpr hc).le]
    have hmax : (max a B)^t ≤ a^t+B^t := by
      rcases le_total a B with h'|h'
      · rw [max_eq_right h']; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h']; exact le_add_of_nonneg_right (by positivity)
    refine (hF x y).trans ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx t)
      (by positivity : 0 ≤ (2:ℝ)*2^b)).trans ?_
    rw [mul_pow (4*c⁻¹),← mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left hmax hL
  · change L * B^t + L * B^t ≤ _
    rw [← two_mul]
    unfold L B
    rw [mul_assoc (2*2^b),← mul_pow,show (4*c⁻¹)*((Fintype.card α:ℝ)*c^2) =
      4*c*(Fintype.card α:ℝ) by field_simp, mul_pow (4*c)]
    exact le_of_eq (by ring)

end MiMC.Envelope
