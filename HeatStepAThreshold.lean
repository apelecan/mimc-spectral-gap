import HeatStepASparse

/-! # The large entries of the new law force contraction -/
open Finset Equiv Real
open scoped Classical
noncomputable section
namespace MiMC.Envelope.Heat

variable {α : Type} [Field α] [Fintype α] {h : ℕ} {r D : ℝ}

def truncate (f : Rows α h → ℝ) (t : ℝ) (x : Rows α h) := if t < f x then f x else 0

omit [Field α] in
lemma size_truncate {v : Rows α h → ℝ} (hv : ∀ x, 0 ≤ v x) (hm : (∑ x, v x) = 1)
    {b V : ℝ} (hr : 0 < r) (hV : 0 < V) (hb : 1/(r*V) < b) :
    ((support (truncate v (r*b))).card:ℝ) < V := by
  have hp := (div_lt_iff₀ (by positivity)).mp hb
  have hp' : 0 < r*b := by
    have : 0 < b := (by positivity : 0 < 1/(r*V)).trans hb
    positivity
  apply lt_of_mul_lt_mul_right _ hp'.le
  let S := support (truncate v (r*b))
  calc
    _ = ∑ _x ∈ S, r*b := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, v x := by
      refine sum_le_sum fun x hx => ?_
      have hn := (mem_filter.mp hx).2
      unfold truncate at hn
      by_contra! hbad
      exact hn (if_neg (not_lt.mpr hbad.le))
    _ ≤ ∑ x, v x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hv _)
    _ = 1 := hm
    _ < _ := by linarith only [hp]

omit [Field α] in
lemma small_entries {v : Rows α h → ℝ} (hv : ∀ x, 0 ≤ v x) (hm : (∑ x, v x) = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ x, v x ^ 2) ≤ t + ∑ x, truncate v t x * v x := by
  calc
    _ ≤ ∑ x, (t*v x + truncate v t x * v x) := by
      refine sum_le_sum fun x _ => ?_
      unfold truncate
      rw [sq]
      split
      · exact le_add_of_nonneg_left (mul_nonneg ht (hv x))
      · rw [zero_mul,add_zero]
        exact mul_le_mul_of_nonneg_right (le_of_not_gt (by assumption)) (hv x)
    _ = _ := by rw [sum_add_distrib,← mul_sum,hm,mul_one]

lemma step_bound (hq : Fintype.card α % 3 = 2) (hi : IncSpec hq h)
    (hh : 2 ≤ h) (hr : 0 < r) (hr1 : r ≤ 1/1000)
    (hhq : 1000 * (h:ℝ) ≤ r * Fintype.card α)
    (hD : D = (h:ℝ)^4 ∨ ∃ V : AddSubgroup α, 256 * (h:ℝ)/r + 1 ≤ (Nat.card V:ℝ) ∧
      D = (h:ℝ) * (Nat.card V:ℝ)^2)
    (v : Rows α h → ℝ) (hv : ∀ x, 0 ≤ v x) (hm : (∑ x, v x) = 1)
    (hb : 1/(r*(r^3*Fintype.card α/(10^12*D))^h) < ∑ x, v x ^ 2) :
    (∑ x, step hq v x ^ 2) ≤ Real.sqrt r * ∑ x, v x ^ 2 := by
  let b := ∑ x, v x ^ 2
  let w := truncate (step hq v) (r*b)
  have hb0 : 0 ≤ b := sum_nonneg fun _ _ => sq_nonneg _
  have hh0 : 0 < h := by omega
  have hdpos : 0 < D := by
    rcases hD with rfl|⟨V,hV,rfl⟩
    · positivity
    have hp : (0:ℝ) < Nat.card V := lt_of_lt_of_le (by positivity) hV
    positivity
  have hv' := step_nonneg hq hv
  have hm' := (step_mass hq v).trans hm
  have hw : ∀ x, 0 ≤ w x := by
    intro x
    unfold w truncate
    split
    · exact hv' x
    · exact le_rfl
  have htw : transInv w := by
    intro x z
    unfold w truncate
    simp only [step_avg,avg_inv _ x z]
  have hew : (∑ x, w x ^ 2) ≤ b := by
    refine le_trans (sum_le_sum fun x _ => ?_) (step_energy hq v)
    unfold w truncate
    split
    · exact le_rfl
    rw [sq,zero_mul]
    exact sq_nonneg _
  have hqpos : 0 < Fintype.card α := Fintype.card_pos
  have hs := size_truncate hv' hm' hr (by positivity) hb
  have ha := support_sum hq hi hh hr hr1 hhq hD hb0 w (middle hq v) hw (mid_nonneg hq hv)
    htw (avg_inv _) hew (mid_energy hq v) hs
  have hj : (∑ x, w x * step hq v x) ≤ √r/2 * b := by
    rw [step_avg,avg_pair w _ htw]
    exact ha
  have hsqr : r ≤ √r/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,Real.sq_sqrt hr.le]
    nlinarith
  exact (small_entries hv' hm' (show 0 ≤ r*b by positivity)).trans
    ((add_le_add (mul_le_mul_of_nonneg_right hsqr hb0) hj).trans_eq (by unfold b; ring))

end MiMC.Envelope.Heat
end
