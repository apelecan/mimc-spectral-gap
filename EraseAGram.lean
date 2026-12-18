import EraseABase
import Mathlib.Analysis.Matrix.Order
open Matrix Equiv
open scoped MatrixOrder
noncomputable section
namespace MiMC.Cubic.Dense
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

def gramRoot (D : Matrix I J ℝ) : Matrix I I ℝ := CFC.sqrt (D * Dᵀ)

lemma gramRoot_psd (D : Matrix I J ℝ) : (gramRoot D).PosSemidef :=
  (CFC.sqrt_nonneg _).posSemidef

lemma gramRoot_symm (D : Matrix I J ℝ) : (gramRoot D)ᵀ = gramRoot D := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (gramRoot_psd D).isHermitian

omit [DecidableEq I] in
lemma gram_nonneg (D : Matrix I J ℝ) : 0 ≤ D * Dᵀ := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_self_mul_conjTranspose D).nonneg

lemma gramRoot_mul (D : Matrix I J ℝ) : gramRoot D * gramRoot D = D * Dᵀ :=
  CFC.sqrt_mul_sqrt_self _ (gram_nonneg D)

lemma gramRoot_submatrix (D : Matrix I J ℝ) (e : Perm I) (k : Perm J) :
    gramRoot (D.submatrix e k) = (gramRoot D).submatrix e e := by
  apply (CFC.sqrt_eq_iff _ _ (gram_nonneg _) ((gramRoot_psd D).submatrix e).nonneg).mpr
  rw [submatrix_mul_equiv,gramRoot_mul,transpose_submatrix,submatrix_mul_equiv]

end MiMC.Cubic.Dense
end
