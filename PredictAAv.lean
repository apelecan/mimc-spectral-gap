import Mathlib.Tactic.Positivity
import PredictAPosterior
import EraseABase
/-! # Finite averages and conditioning on a permutation restriction -/
open Finset Equiv Matrix MiMC.Cubic.Column
noncomputable section
namespace MiMC.Envelope.PredictA
variable {Ω α M I J : Type} [Fintype Ω] [Fintype α] [Fintype M] [Fintype I] [Fintype J]
  [DecidableEq α]

def av (F : Ω → ℝ) := (∑ a, F a) / (Fintype.card Ω : ℝ)
lemma av_nonneg {F : Ω → ℝ} (h : ∀ a, 0 ≤ F a) : 0 ≤ av F :=
  div_nonneg (sum_nonneg fun i _ => h i) (by positivity)
lemma av_mono {F G : Ω → ℝ} (h : ∀ a, F a ≤ G a) : av F ≤ av G :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)
lemma av_const [Nonempty Ω] (c : ℝ) : av (fun _ : Ω => c) = c := by
  rw [av,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]
lemma av_mul (c : ℝ) (F : Ω → ℝ) : av (fun a => c * F a) = c * av F := by
  rw [av,av,← Finset.mul_sum,mul_div_assoc]
lemma av_swap {Z : Type} [Fintype Z] (F : Ω → Z → ℝ) :
    av (fun a => av (F a)) = av (fun z => av (fun a => F a z)) := by
  simp only [av, ← Finset.sum_div]
  rw [Finset.sum_comm, div_div, div_div,mul_comm (Fintype.card Z:ℝ)]
lemma av_sum (F : Ω → I → ℝ) : av (fun a => ∑ i, F a i) = ∑ i, av (fun a => F a i) := by
  simp only [av,← sum_div]
  rw [sum_comm]
lemma av_eq {F G : Ω → ℝ} (h : ∀ a, F a = G a) : av F = av G := congrArg av (funext h)
lemma av_perm (F : Ω → ℝ) (e : Perm Ω) : av (fun a => F (e a)) = av F := by
  rw [av,av,Equiv.sum_comp e F]
omit [Fintype α] in
lemma av_postMean (σ : Ω → Perm α) (W : M → α) (F : I → Ω → Ω → ℝ) :
    av (fun i => postMean σ W (F i)) =
    postMean σ W (fun a b => av (fun i => F i a b)) := by
  simp only [postMean,av,Finset.sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [div_div]
  apply sum_congr rfl; intro i _
  ring

lemma cs_sum {X Y Z : Ω → ℝ} (hy : ∀ i, 0 ≤ Y i) (hz : ∀ i, 0 ≤ Z i)
    (h : ∀ i, X i ^ 2 ≤ Y i * Z i) :
    (∑ i, X i)^2 ≤ (∑ i, Y i) * (∑ i, Z i) := by
  have h' (i : Ω) : |X i| ≤ Real.sqrt (Y i) * Real.sqrt (Z i) := by
    apply le_of_sq_le_sq _ (by positivity)
    simpa only [mul_pow,sq_abs,Real.sq_sqrt (hy i),Real.sq_sqrt (hz i)] using h i
  have hsum := (abs_sum_le_sum_abs X univ).trans (sum_le_sum fun i _ => h' i)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hsum 2).trans ?_
  have hh := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (Y i)) (fun i => Real.sqrt (Z i))
  simpa only [fun i => Real.sq_sqrt (hy i),fun i => Real.sq_sqrt (hz i)] using hh

lemma cs_av {X Y Z : Ω → ℝ} (hy : ∀ i, 0 ≤ Y i) (hz : ∀ i, 0 ≤ Z i)
    (h : ∀ i, X i ^ 2 ≤ Y i * Z i) : av X ^ 2 ≤ av Y * av Z := by
  unfold av
  rw [div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (cs_sum hy hz h) (sq_nonneg _)

def fmean (s : Finset Ω) (F : Ω → ℝ) := (∑ a ∈ s, F a) / s.card
def matmean (s : Finset Ω) (F : Ω → Matrix I J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j => fmean s (fun a => F a i j)

omit [Fintype Ω] in
lemma hs_mean (s : Finset Ω) (F : Ω → Matrix I J ℝ) (B : Matrix I J ℝ) :
    hs (matmean s F) B = fmean s (fun a => hs (F a) B) := by
  simp only [hs_sum,matmean,of_apply,fmean,div_mul_eq_mul_div,Finset.sum_mul,← Finset.sum_div]
  rw [Finset.sum_comm]

omit [Fintype Ω] in
lemma hs_mean_right (s : Finset Ω) (F : Ω → Matrix I J ℝ) (B : Matrix I J ℝ) :
    hs B (matmean s F) = fmean s (fun a => hs B (F a)) := by
  rw [hs_symm,hs_mean]
  simp_rw [fun a => hs_symm (F a) B]

omit [Fintype Ω] [Fintype J] in
lemma mean_mul (s : Finset Ω) (F : Ω → Matrix I J ℝ) {K : Type} [Fintype K]
    (B : Matrix K I ℝ) :
    B * matmean s F = matmean s (fun a => B * F a) := by
  ext i j
  simp only [matmean,mul_apply,of_apply,fmean,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  rw [Finset.sum_comm]
omit [Fintype Ω] [Fintype I] [Fintype J] in
lemma mean_trans (s : Finset Ω) (F : Ω → Matrix I J ℝ) :
    (matmean s F)ᵀ = matmean s (fun a => (F a)ᵀ) := rfl

omit [Fintype α] in
lemma fiber_eq (σ : Ω → Perm α) (W : M → α) {a b : Ω} (he : σ a ∘ W = σ b ∘ W) :
    fiber σ W a = fiber σ W b := by simp only [fiber,he]
omit [Fintype α] in
lemma resample (σ : Ω → Perm α) (W : M → α) (F : Ω → ℝ) :
    av (fun a => fmean (fiber σ W a) F) = av F := by
  unfold av
  congr 1
  have h : ∀ a, fmean (fiber σ W a) F =
      ∑ b, if σ b ∘ W = σ a ∘ W then F b / (fiber σ W b).card else 0 := by
    intro a
    rw [← sum_filter]
    change _ = ∑ b ∈ fiber σ W a, _
    rw [fmean,Finset.sum_div]
    refine sum_congr rfl fun b hb => ?_
    rw [fiber_eq σ W (mem_filter.mp hb).2]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  have hpos : 0 < ((fiber σ W b).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  simp_rw [show ∀ a, σ b ∘ W = σ a ∘ W ↔ σ a ∘ W = σ b ∘ W from fun _ => eq_comm]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_div_cancel₀ _ hpos.ne'

omit [Fintype α] in
lemma pairing (σ : Ω → Perm α) (W : M → α) (F : Ω → Ω → ℝ) :
    av (fun a => fmean (fiber σ W a) (fun b => fmean (fiber σ W a) (F b))) =
    postMean σ W F := by
  refine Eq.trans ?_ (resample σ W (fun a => fmean (fiber σ W a) (F a)))
  unfold av
  apply congrArg (· / (Fintype.card Ω:ℝ))
  refine sum_congr rfl fun a _ => ?_
  unfold fmean
  apply congrArg (· / ((fiber σ W a).card:ℝ))
  refine sum_congr rfl fun b hb => ?_
  dsimp only
  rw [fiber_eq σ W (mem_filter.mp hb).2]

end MiMC.Envelope.PredictA
end
