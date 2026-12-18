import EraseARootDef
import EraseADilation
import EraseAOps
/-! # Weighted dependence and energy comparison for the two Gram roots -/
open Finset Equiv Matrix
open MiMC.Cubic.Dense MiMC.Cubic.Column
noncomputable section
namespace MiMC.Envelope.EraseA
variable {α M I J W : Type} [Fintype α] [Fintype M] [Fintype I] [Fintype J]
  [DecidableEq M] [DecidableEq I] [DecidableEq J] [Fintype W]

omit [DecidableEq J] in
private lemma root_sq (D : Matrix I J ℝ) : hs (gramRoot D) (gramRoot D) = hs D D := by
  have h {K : Type} [Fintype K] (A : Matrix I K ℝ) :
      hs A A = trace (A * Aᵀ) := by
    simp only [hs_squares_rows,trace,diag_apply,mul_apply,transpose_apply,sq]
  rw [h,gramRoot_symm,gramRoot_mul,← h]

omit [DecidableEq J] in
lemma mass_rows (D : Tab α M I J) : mass (rows D) = mass D := by
  simp only [mass,rows,root_sq]

omit [DecidableEq I] in
lemma mass_cols (D : Tab α M I J) : mass (cols D) = mass D := by
  simp only [mass,cols,root_sq]
  exact sum_congr rfl fun X _ => by rw [hs_squares,hs_squares_rows (D X)]; rfl

lemma root_energy (P : W → Perm α) (e : Perm α → Perm I) (k : Perm α → Perm J)
    (D : Tab α M I J) :
    energy P e e (rows D) + energy P k k (cols D) ≤ 2*energy P e k D := by
  simp only [energy,← add_div,← mul_div_assoc,← sum_add_distrib,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun w _ => sum_le_sum fun X _ => ?_) (by positivity)
  have h := both_root_contraction (rel e k D (P w) X) (D X)
  simp only [rel,transpose_submatrix,gramRoot_submatrix] at h
  exact h

variable [Nonempty α]

private lemma overlap (D : Tab α M I J) (a : M) {r s : ℝ} (hr : 0<r)
    (hs' : 0<s) (hrs : 1 ≤ r*s) :
    2*mass (hide a D) ≤ r*mass (hide a (rows D)) + s*mass (hide a (cols D)) := by
  rw [← hide_sq,← hide_sq,← hide_sq]
  simp only [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  simp only [hide_pair,← mul_div_assoc,← add_div,Finset.mul_sum,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun y _ =>
    root_weighted (D X) (D (Function.update X a y)) hr hs' hrs) (by positivity)

lemma weighted_dep (D : Tab α M I J) {B R Z : ℝ} (hB : 0<B)
    (hR : 0<R) (hZ : 0<Z) (hprod : B^2 ≤ R*Z) :
    R*dep (rows D) + Z*dep (cols D) ≤ 2*B*dep D + (Fintype.card M:ℝ)*(R+Z-2*B)*mass D := by
  have hprod' : 1 ≤ (R/B)*(Z/B) := by
    rw [div_mul_div_comm,one_le_div (by positivity),← sq]; exact hprod
  have h (a : M) : R*mass (rows D-hide a (rows D)) + Z*mass (cols D-hide a (cols D)) ≤
      2*B*mass (D-hide a D) + (R+Z-2*B)*mass D := by
    have hu := overlap D a (div_pos hR hB) (div_pos hZ hB) hprod'
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,le_div_iff₀ hB] at hu
    have hr := mass_split a (rows D)
    have hz := mass_split a (cols D)
    rw [mass_rows] at hr
    rw [mass_cols] at hz
    linarith only [hu,congrArg (R * ·) hr,congrArg (Z * ·) hz,congrArg (B * ·) (mass_split a D)]
  have ht := sum_le_sum (s:=univ) fun a _ => h a
  simp only [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul] at ht
  rw [mul_comm (Fintype.card M:ℝ),mul_assoc (R+Z-2*B)]
  exact ht

end MiMC.Envelope.EraseA
end
