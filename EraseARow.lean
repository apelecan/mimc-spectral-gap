import EraseARowCount
/-! # Row correlation after relabeling the pool -/
open Finset Equiv
noncomputable section
namespace MiMC.Envelope.EraseA
open RowCount
variable {α : Type} [Fintype α] [DecidableEq α] {b t : ℕ}
  {f : (Fin b ⊕ Fin t → α) → ℝ}
local notation "q" => Fintype.card α

section
variable (hcoll : ∀ x, ¬Function.Injective x → f x = 0)
  (hcor : ∀ x y, |relcor f x y| ≤ 2*(1/5:ℝ)^((univ.image y \ univ.image x).card))

include hcoll hcor
private lemma row_point (A B : Fin b → α) (I J : Fin b → Bool) (X : Fin t → α) :
    let W := (poolEquiv I).symm (A,B)
    let S := univ.image (Sum.elim A X)
    (relcor f (readRow W I X) (readRow W J X))^2 ≤ 4 * ∏ i, cell S (I i) (J i) (B i) := by
  intro W S
  have he : readRow W I X = Sum.elim A X := by simp [readRow,W,poolEquiv]
  rw [he]
  by_cases hy : Function.Injective (readRow W J X)
  · have hr := pow_le_pow_left₀ (abs_nonneg _) (hcor (Sum.elim A X) (readRow W J X)) 2
    rw [sq_abs,mul_pow,show (2:ℝ)^2 = 4 by norm_num,pow_right_comm] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left (cells_le A B I J X hy) (by norm_num))
  · have hz (γ : Perm α) := hcoll (γ ∘ readRow W J X) (fun h => hy h.of_comp)
    simp only [relcor,hz,mul_zero,sum_const_zero,zero_div,sq]
    exact mul_nonneg (by norm_num) (prod_nonneg fun _ _ => cell_nonneg _ _ _ _)

private lemma row_cross (hsmall : 100*(b+t) ≤ q) (I : Fin b → Bool) (X : Fin t → α) :
    (∑ W, ∑ J, (relcor f (readRow W I X) (readRow W J X))^2) ≤
      (q:ℝ)^b * (4 * (4/3*(q:ℝ))^b) := by
  rw [← (poolEquiv (α:=α) I).symm.sum_comp (fun W => ∑ J,
    (relcor f (readRow W I X) (readRow W J X))^2),Fintype.sum_prod_type]
  have H (A : Fin b → α) : (∑ B, ∑ J,
      (relcor f (readRow ((poolEquiv I).symm (A,B)) I X)
        (readRow ((poolEquiv I).symm (A,B)) J X))^2) ≤ 4 * (4/3*(q:ℝ))^b := by
    have hc : #(univ.image (Sum.elim A X)) ≤ b+t := card_image_le.trans (by simp)
    have hs := (Nat.mul_le_mul_left 100 hc).trans hsmall
    refine (sum_le_sum fun B _ => sum_le_sum fun J _ => row_point hcoll hcor A B I J X).trans ?_
    simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (cells_sum _ hs I) (by norm_num)
  refine (sum_le_sum fun A _ => H A).trans_eq ?_
  simp

private lemma row_one (hsmall : 100*(b+t) ≤ q) (I : Fin b → Bool) :
    (∑ W, ∑ J, (row_avg f W I J)^2) ≤
      (q:ℝ)^t * ((q:ℝ)^t * ((q:ℝ)^b * (4 * (4/3*(q:ℝ))^b))) := by
  have hs (W : Fin b × Bool → α) (J : Fin b → Bool) :
      (row_avg f W I J)^2 ≤
        (q:ℝ)^t * ∑ X, (relcor f (readRow W I X) (readRow W J X))^2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin t → α => (1:ℝ))
      (fun X => relcor f (readRow W I X) (readRow W J X))
    simpa [row_avg,Fintype.card_fun] using h
  refine (sum_le_sum fun W _ => sum_le_sum fun J _ => hs W J).trans ?_
  simp only [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh (W : Fin b × Bool → α) :
      (∑ J, ∑ X, (relcor f (readRow W I X) (readRow W J X))^2) =
        ∑ X, ∑ J, (relcor f (readRow W I X) (readRow W J X))^2 := sum_comm
  simp only [hh]
  rw [sum_comm]
  refine (sum_le_sum fun X _ => row_cross hcoll hcor hsmall I X).trans_eq ?_
  simp
end

theorem row_comb
    (hnorm : (∑ x, f x ^ 2) = (q:ℝ)^Fintype.card (Fin b ⊕ Fin t))
    (hcoll : ∀ x, ¬Function.Injective x → f x = 0)
    (hcancel : ∀ x i, (∑ y, f (Function.update x i y)) = 0)
    (hsize : 100*(b+t)*(b+t)≤q) (hi : 1 ≤ b+t) :
    (Fintype.card (Fin b × Bool → α):ℝ)*(∑ W, ∑ I, ∑ J, (row_avg f W I J)^2) ≤
      4*(2/3)^b*((Fintype.card (Fin b × Bool → α):ℝ)*2^b*(q:ℝ)^t)^2 := by
  have hsmall : 100*(b+t) ≤ q := (Nat.le_mul_of_pos_right _ hi).trans hsize
  have hsz : 4*Fintype.card (Fin b ⊕ Fin t)*Fintype.card (Fin b ⊕ Fin t) ≤ q := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 100))).trans hsize
  have hlo : 2*(Fintype.card (Fin b ⊕ Fin t):ℝ) ≤ 1/5*q := by
    have hh : 100*((b:ℝ)+t) ≤ q := by exact_mod_cast hsmall
    simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
    linarith [Nat.cast_nonneg (α:=ℝ) q]
  have hcor := relcor_bound hnorm hcoll hcancel hsz (by norm_num : (0:ℝ)<1/5) hlo
  rw [sum_comm]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum fun I _ => row_one hcoll hcor hsmall I) (by positivity)).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_pow,show (4/3:ℝ)=2*(2/3) by norm_num,mul_pow,show b*2=b+b by omega,pow_add]
  ring

end MiMC.Envelope.EraseA
end
