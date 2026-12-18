import EraseAGram
/-! # Simultaneous comparison of the two Gram roots

Take the absolute value of a symmetric block matrix. The two diagonal
blocks of that absolute value are the two Gram roots.
-/
open Matrix Equiv Finset
open scoped MatrixOrder
noncomputable section
namespace MiMC.Cubic.Dense
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private lemma block_abs (A : Matrix I I ℝ) (hA : IsSelfAdjoint A) :
    0 ≤ CFC.sqrt (A*A) + A := by
  let f := fun x : ℝ => |x|
  have hv : CFC.sqrt (A*A) = cfc f A := by
    apply (CFC.sqrt_eq_iff _ _ (by rw [← sq]; exact hA.sq_nonneg)
      (cfc_nonneg (fun x _ => abs_nonneg x))).mpr
    rw [← cfc_mul f f A (by unfold f; fun_prop) (by unfold f; fun_prop)]
    have he : (fun x => f x * f x) = (fun x : ℝ => id x * id x) := by
      funext x; simp [f,← sq]
    rw [he,cfc_mul id id A,cfc_id ℝ A hA]
  have hp : 0 ≤ cfc (fun x => f x + id x) A :=
    cfc_nonneg fun x _ => by change 0 ≤ |x| + x; linarith [neg_le_abs x]
  rw [cfc_add A f id (by unfold f; fun_prop),cfc_id ℝ A hA,← hv] at hp
  exact hp

private lemma diag_psd {A : Matrix I I ℝ} {B : Matrix J J ℝ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (fromBlocks A 0 0 B).PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose
    (fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt B))
  rw [fromBlocks_conjTranspose,(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq,
    (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq,fromBlocks_multiply] at h
  simpa only [conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,
    CFC.sqrt_mul_sqrt_self A ha.nonneg,CFC.sqrt_mul_sqrt_self B hb.nonneg] using h

private lemma dilation (D : Matrix I J ℝ) :
    (fromBlocks (gramRoot D) D Dᵀ (gramRoot Dᵀ)).PosSemidef := by
  let A := fromBlocks 0 D Dᵀ 0
  have h : IsSelfAdjoint A := by
    change Aᴴ = A
    simp [A,conjTranspose_eq_transpose_of_trivial,fromBlocks_transpose]
  have he : CFC.sqrt (A*A) = fromBlocks (gramRoot D) 0 0 (gramRoot Dᵀ) := by
    apply (CFC.sqrt_eq_iff _ _ (by rw [← sq]; exact h.sq_nonneg)
      (diag_psd (gramRoot_psd D) (gramRoot_psd Dᵀ)).nonneg).mpr
    simp [A,fromBlocks_multiply,gramRoot_mul]
  have hn := block_abs A h
  rw [he] at hn
  simpa only [A,fromBlocks_add,add_zero,zero_add] using hn.posSemidef

private lemma trace_pos {A B : Matrix I I ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ trace (A*B) := by
  have h := (hb.mul_mul_conjTranspose_same (CFC.sqrt A)).trace_nonneg
  rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq,trace_mul_cycle,
    CFC.sqrt_mul_sqrt_self A ha.nonneg] at h
  exact h

omit [DecidableEq I] [DecidableEq J] in
private lemma trace_pair (D H : Matrix I J ℝ) : trace (D*Hᵀ) = hs D H := by
  rw [hs_sum,Fintype.sum_prod_type,sum_comm]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply]

omit [DecidableEq I] [DecidableEq J] in
private lemma trace_blocks (A : Matrix I I ℝ) (D : Matrix I J ℝ) (C : Matrix J I ℝ)
    (B : Matrix J J ℝ) : trace (fromBlocks A D C B) = trace A + trace B := by
  simp [Matrix.trace,Fintype.sum_sum_type]

private lemma scale_dilation (D : Matrix I J ℝ) (r : ℝ) :
    (fromBlocks ((r*r) • gramRoot D) (-(r • D)) (-(r • Dᵀ)) (gramRoot Dᵀ)).PosSemidef := by
  let M : Matrix (I ⊕ J) (I ⊕ J) ℝ := fromBlocks ((-r) • 1) 0 0 1
  have h := (dilation D).mul_mul_conjTranspose_same M
  simpa [M,conjTranspose_eq_transpose_of_trivial,fromBlocks_transpose,
    fromBlocks_multiply,Matrix.smul_mul,Matrix.mul_smul,smul_smul] using h

omit [DecidableEq J] in
private lemma trace_roots (D H : Matrix I J ℝ) :
    trace (gramRoot D * gramRoot H) = hs (gramRoot D) (gramRoot H) := by
  rw [← trace_pair,gramRoot_symm]

theorem root_weighted (D H : Matrix I J ℝ) {r s : ℝ} (hr : 0<r) (_hs : 0<s)
    (hrs : 1 ≤ r*s) :
    2 * hs D H ≤ r * hs (gramRoot D) (gramRoot H) + s * hs (gramRoot Dᵀ) (gramRoot Hᵀ) := by
  have h := trace_pos (dilation D) (scale_dilation H r)
  have hz := trace_pos (gramRoot_psd Dᵀ) (gramRoot_psd Hᵀ)
  rw [trace_roots] at hz
  rw [fromBlocks_multiply,trace_blocks] at h
  simp only [Matrix.mul_neg,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul,trace_neg,
    trace_roots,trace_pair,trace_mul_comm Dᵀ H,MiMC.Cubic.Column.hs_symm H D] at h
  apply le_of_mul_le_mul_left _ hr
  linarith only [h,mul_le_mul_of_nonneg_right hrs hz]

omit [DecidableEq J] in
private lemma hs_root (D : Matrix I J ℝ) : hs (gramRoot D) (gramRoot D) = hs D D := by
  rw [← trace_roots,gramRoot_mul,trace_pair]

omit [DecidableEq I] [DecidableEq J] in
private lemma hs_T (D : Matrix I J ℝ) : hs Dᵀ Dᵀ = hs D D := by
  rw [← trace_pair,transpose_transpose,trace_mul_comm,trace_pair]

theorem both_root_contraction (D H : Matrix I J ℝ) :
    dist2 (gramRoot D) (gramRoot H) + dist2 (gramRoot Dᵀ) (gramRoot Hᵀ) ≤ 2*dist2 D H := by
  have h := root_weighted D H (r:=1) (s:=1) (by norm_num) (by norm_num) (by norm_num)
  simp only [dist2_eq,hs_root,hs_T]
  linarith

end MiMC.Cubic.Dense
end
