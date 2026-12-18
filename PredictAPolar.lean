import EraseAGram
/-! # Polar factors without a rank hypothesis

On the finite spectrum of the positive square root, inversion with
zero sent to zero is continuous. This supplies a partial isometry even
when the rectangular matrix has a nontrivial kernel.
-/
open Matrix Finset
open scoped MatrixOrder
open MiMC.Cubic.Dense
noncomputable section
namespace MiMC.Envelope.PredictA

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

private def pinv (G : Matrix I I ℝ) : Matrix I I ℝ := cfc (fun x : ℝ => x⁻¹) G

private lemma pinv_symm (G : Matrix I I ℝ) : (pinv G)ᵀ = pinv G := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact cfc_predicate (fun x : ℝ => x⁻¹) G

private lemma pinv_mul (G : Matrix I I ℝ) (hg : G.IsHermitian) :
    G * G * pinv G = G := by
  have hid := cfc_id' ℝ G hg
  have hi : ContinuousOn (fun x : ℝ => x⁻¹) (spectrum ℝ G) :=
    Matrix.finite_real_spectrum.continuousOn _
  calc
    _ = cfc (fun x : ℝ => x*x*x⁻¹) G := by
      rw [cfc_mul (fun x : ℝ => x*x) (fun x => x⁻¹) G (by fun_prop) hi,
        cfc_mul (fun x : ℝ => x) (fun x => x) G,hid]
      rfl
    _ = cfc (fun x : ℝ => x) G := by
      apply cfc_congr
      intro x _
      by_cases hx : x = 0
      · simp [hx]
      · simp only [mul_assoc,mul_inv_cancel₀ hx,mul_one]
    _ = _ := hid

def polar (D : Matrix I J ℝ) : Matrix I J ℝ := pinv (gramRoot D) * D

theorem polar_identity (D : Matrix I J ℝ) : D * (polar D)ᵀ = gramRoot D := by
  rw [polar,transpose_mul,pinv_symm,← Matrix.mul_assoc,← gramRoot_mul]
  exact pinv_mul _ (gramRoot_psd D).isHermitian

private lemma projection (D : Matrix I J ℝ) :
    let P := polar D * (polar D)ᵀ
    P * P = P := by
  let G := gramRoot D
  let U := pinv G
  let P := polar D * (polar D)ᵀ
  have hp : P = U*G := by
    change U*D*(polar D)ᵀ = U*G
    rw [Matrix.mul_assoc,polar_identity]
  have ht : P = G*U := by
    have h := congrArg Matrix.transpose hp
    simpa only [P,U,G,transpose_mul,transpose_transpose,gramRoot_symm,pinv_symm] using h
  calc
    P * P = U * G * (G * U) := congrArg₂ (· * ·) hp ht
    _ = U * (G * G * U) := by simp only [Matrix.mul_assoc]
    _ = U * G := by rw [pinv_mul G (gramRoot_psd D).isHermitian]
    _ = P := hp.symm

omit [DecidableEq I] in
private lemma hs_trace (A B : Matrix I J ℝ) :
    hs A B = (A * Bᵀ).trace := by
  rw [hs_sum,Fintype.sum_prod_type,sum_comm]
  simp only [Matrix.trace,Matrix.diag_apply,mul_apply,transpose_apply]

omit [DecidableEq I] in
private lemma hs_product {K : Type} [Fintype K] (B : Matrix K I ℝ) (Q : Matrix I J ℝ) :
    hs (B*Q) (B*Q) = hs (B * (Q*Qᵀ)) B := by
  rw [hs_trace,hs_trace,transpose_mul]
  simp only [Matrix.mul_assoc]

theorem polar_contraction (D : Matrix I J ℝ) {K : Type} [Fintype K] (B : Matrix K I ℝ) :
    hs (B * polar D) (B * polar D) ≤ hs B B := by
  let P := polar D * (polar D)ᵀ
  have hp : P * P = P := projection D
  have ht : Pᵀ = P := by simp [P]
  have h : 0 ≤ dist2 (B*P) B := hs_nonneg _
  rw [dist2_eq,hs_product B P,ht,hp] at h
  rw [hs_product]
  change hs (B*P) B ≤ hs B B
  linarith

end MiMC.Envelope.PredictA
end
