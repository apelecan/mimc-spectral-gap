import PredictAAv
import EraseARootDef

/-! # Permutations conditioned on the pool observation -/
open Finset Equiv Matrix
open MiMC.Envelope.EraseA MiMC.Cubic.Column
noncomputable section
namespace MiMC.Envelope.PredictA

variable {Ω α M I J K : Type} [Fintype Ω] [Fintype α] [Fintype M] [Fintype I] [Fintype J]
  [Fintype K] [DecidableEq α]

lemma trace_pair (A B : Matrix I J ℝ) : hs A B = (Aᵀ * B).trace := by
  simp only [hs_sum,trace,diag_apply,mul_apply,transpose_apply,Fintype.sum_prod_type]

lemma hs_adj (A : Matrix I J ℝ) (B : Matrix J K ℝ) (C : Matrix I K ℝ) :
    hs (A * B) C = hs B (Aᵀ * C) := by
  rw [trace_pair,trace_pair,transpose_mul,Matrix.mul_assoc]

lemma hs_adj' (A : Matrix I J ℝ) (B : Matrix J K ℝ) (C : Matrix I K ℝ) :
    hs (A * B) C = hs A (C * Bᵀ) := by
  rw [trace_pair,trace_pair,transpose_mul,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]

lemma hs_tr (A B : Matrix I J ℝ) : hs Aᵀ Bᵀ = hs A B := by
  simp only [hs_sum,Fintype.sum_prod_type,transpose_apply]
  rw [sum_comm]

lemma gram_norm (X : Matrix I J ℝ) (Y : Matrix I K ℝ) :
    hs (X * Xᵀ) (Y * Yᵀ) = hs (Xᵀ * Y) (Xᵀ * Y) := by
  rw [hs_adj,← Matrix.mul_assoc,hs_symm,hs_adj',transpose_transpose]

variable [DecidableEq J]
def U (e : Perm J) : Matrix J J ℝ :=
  Matrix.of fun i j => if i = e j then 1 else 0

omit [Fintype I] in
lemma U_right (e : Perm J) (D : Matrix I J ℝ) (i : I) (j : J) :
    (D * U e) i j = D i (e j) := by
  simp [Matrix.mul_apply,U,mul_ite]

lemma U_prod (e f : Perm J) : (U e)ᵀ * U f = U (e⁻¹*f) := by
  ext i j
  rw [U_right,transpose_apply]
  change (if f j = e i then (1:ℝ) else 0) = (if i = e.symm (f j) then 1 else 0)
  simp only [Equiv.eq_symm_apply,show f j = e i ↔ e i = f j from eq_comm]

lemma U_overlap (e f : Perm J) (D : Matrix I J ℝ) :
    hs (D * (U e)ᵀ) (D * (U f)ᵀ) = hs D (D * U (e⁻¹*f)) := by
  rw [hs_symm,hs_adj',transpose_transpose,Matrix.mul_assoc,U_prod]

omit [Fintype Ω] in
lemma U_count (t : ℕ) (σ : Ω → Perm α) (a b : Ω) :
    hs (U (act (Fin t) (σ a))) (U (act (Fin t) (σ b))) = (agree σ a b:ℝ)^t := by
  rw [trace_pair,U_prod,Matrix.trace]
  simp only [diag_apply,U,of_apply]
  let S := univ.filter fun x => σ a x = σ b x
  let F := univ.filter fun X : Fin t → α =>
      X = ((act (Fin t) (σ a))⁻¹ * (act (Fin t) (σ b))) X
  have hf (X : Fin t → α) : X ∈ F ↔ ∀ j, X j ∈ S := by
    simp only [F,S,mem_filter,mem_univ,true_and,Perm.mul_apply]
    change X = (act (Fin t) (σ a)).symm (act (Fin t) (σ b) X) ↔ _
    rw [Equiv.eq_symm_apply]
    exact funext_iff
  have hcard : F.card = Fintype.card (Fin t → ↥S) := by
    rw [← card_univ]
    symm
    apply card_bij (fun f _ => fun i => (f i).val)
    · exact fun f _ => (hf _).mpr fun j => (f j).property
    · exact fun f _ g _ h => funext fun j => Subtype.ext (congrFun h j)
    · intro X hX
      exact ⟨fun j => ⟨X j,(hf X).mp hX j⟩,mem_univ _,rfl⟩
  rw [Fintype.card_fun, Fintype.card_fin,Fintype.card_coe] at hcard
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change (F.card:ℝ) = (S.card:ℝ)^t
  rw [hcard,Nat.cast_pow]

variable (σ : Ω → Perm α) (W : M → α)

def comp (t : ℕ) (a : Ω) :=
  matmean (fiber σ W a) (fun b => U (act (Fin t) (σ b)))

lemma comp_count (t : ℕ) :
    av (fun a => hs (comp σ W t a) (comp σ W t a)) =
    postMean σ W (fun a b => (agree σ a b:ℝ)^t) := by
  simp only [comp,hs_mean]
  simp only [hs_mean_right,U_count]
  exact pairing σ W (fun a b => (agree σ a b:ℝ)^t)

lemma comp_overlap (t : ℕ) (D : Matrix I (Fin t → α) ℝ) :
    av (fun a => hs (D * (comp σ W t a)ᵀ) (D * (comp σ W t a)ᵀ)) =
    postMean σ W (fun a b => hs D (D * U (act (Fin t) ((σ a)⁻¹ * σ b)))) := by
  simp only [comp,mean_trans,mean_mul,hs_mean]
  simp only [hs_mean_right,U_overlap]
  exact pairing σ W (fun a b => hs D (D * U (act (Fin t) ((σ a)⁻¹ * σ b))))

lemma comp_pair {t : ℕ} (D : (M → α) → Matrix I (Fin t → α) ℝ)
    (B : Matrix I (Fin t → α) ℝ) :
    av (fun a => hs (D (σ a ∘ W) * comp σ W t a) B) =
      av (fun a => hs (D (σ a ∘ W) * U (act (Fin t) (σ a))) B) := by
  refine Eq.trans ?_ (resample σ W (fun a => hs (D (σ a ∘ W) * U (act (Fin t) (σ a))) B))
  simp only [comp,mean_mul,hs_mean]
  apply av_eq
  intro a
  unfold fmean
  congr 1
  refine sum_congr rfl fun b hb => ?_
  dsimp only
  rw [(mem_filter.mp hb).2]

lemma eig_pair {t : ℕ} (D : (M → α) → Matrix I (Fin t → α) ℝ) {l : ℝ}
    (he : eig σ D l) (B : Matrix I (Fin t → α) ℝ) :
    av (fun a => hs (D (σ a ∘ W) * comp σ W t a) B) = l * hs (D W) B := by
  rw [comp_pair]
  simp only [hs_sum,av_sum,U_right,Finset.mul_sum]
  refine sum_congr rfl fun ij _ => ?_
  rw [← mul_assoc,he]
  simp only [av,← Finset.sum_mul,div_mul_eq_mul_div]
  rfl

end MiMC.Envelope.PredictA
end
