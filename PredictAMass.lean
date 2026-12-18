import PredictAComplete
/-! # Averaging a Gram root over all relabelings -/
open Finset Equiv Matrix
open MiMC.Envelope.EraseA MiMC.Cubic.Column
noncomputable section
namespace MiMC.Envelope.PredictA

variable {Ω α M I J : Type} [Fintype Ω] [Fintype α] [Fintype M] [Fintype I] [Fintype J]
  [DecidableEq α]

variable (e : Perm α → Perm I) (he : ∀ σ τ, e (σ*τ) = e σ * e τ)
variable (D : (M → α) → Matrix I I ℝ)

omit [Fintype M] in
lemma av_hs_avg (A : Matrix I I ℝ) (W : M → α) :
    av (fun γ => hs A (rel e e D γ W)) = hs A (avg e e D W) := by
  have h := (hs_mean_right univ (fun γ => rel e e D γ W) A).symm
  rw [fmean,card_univ] at h
  unfold matmean at h
  simp only [fmean,card_univ] at h
  exact h

include he in
omit [Fintype M] [Fintype I] in
lemma avg_inv (σ : Perm α) (W : M → α) (i j : I) :
    avg e e D (σ ∘ W) (e σ i) (e σ j) = avg e e D W i j := by
  have h := av_perm (fun γ : Perm α => D (γ ∘ W) (e γ i) (e γ j)) (Equiv.mulRight σ)
  simp only [Equiv.coe_mulRight,he,Perm.mul_apply] at h
  exact h

variable [DecidableEq M]
include he in
lemma sum_hs_avg :
    (∑ W, hs (D W) (avg e e D W)) = mass (avg e e D) := by
  have h (σ : Perm α) (W : M → α) :
      hs (avg e e D W) (rel e e D σ W) = hs (D (σ ∘ W)) (avg e e D (σ ∘ W)) := by
    rw [hs_symm,hs_sum,hs_sum,← Equiv.sum_comp (Equiv.prodCongr (e σ) (e σ))
      (fun ij : I × I => D (σ ∘ W) ij.2 ij.1 * avg e e D (σ ∘ W) ij.2 ij.1)]
    simp only [Equiv.prodCongr_apply,Prod.map,avg_inv e he]
    rfl
  symm
  calc
    mass (avg e e D) = ∑ W, av (fun σ => hs (avg e e D W) (rel e e D σ W)) := by
      simp only [av_hs_avg,mass]
    _ = av (fun σ : Perm α => ∑ W, hs (D (σ ∘ W)) (avg e e D (σ ∘ W))) := by simp only [av_sum,h]
    _ = _ := by
      have hh (σ : Perm α) :
          ∑ W, hs (D (σ ∘ W)) (avg e e D (σ ∘ W)) = ∑ W, hs (D W) (avg e e D W) :=
        Equiv.sum_comp (act M σ) (fun W => hs (D W) (avg e e D W))
      simp only [hh,av_const]

include he in
lemma mass_expr (l : ℝ) :
    (∑ W, av (fun γ => l * hs (D W) (rel e e D γ W))) = l * mass (avg e e D) := by
  simp only [av_mul,av_hs_avg,← Finset.mul_sum,sum_hs_avg e he]

omit [DecidableEq α] in
lemma sum_observed [Nonempty Ω] (σ : Ω → Perm α) (F : (M → α) → ℝ) :
    (∑ W, av (fun a => F (σ a ∘ W))) = ∑ W, F W := by
  have hh (a : Ω) : ∑ W, F (σ a ∘ W) = ∑ W, F W := Equiv.sum_comp (act M (σ a)) F
  rw [← av_sum (fun a W => F (σ a ∘ W))]
  simp only [hh,av_const]

lemma cs_join {F G H : (M → α) → Perm α → Ω → ℝ}
    (hg : ∀ W γ a, 0 ≤ G W γ a) (hh : ∀ W γ a, 0 ≤ H W γ a)
    (ht : ∀ W γ a, F W γ a ^2 ≤ G W γ a * H W γ a) :
    (∑ W, av (fun γ => av (F W γ)))^2 ≤
    (∑ W, av (fun γ => av (G W γ))) * (∑ W, av (fun γ => av (H W γ))) :=
  cs_sum (fun W => av_nonneg fun γ => av_nonneg (hg W γ))
    (fun W => av_nonneg fun γ => av_nonneg (hh W γ)) fun W =>
  cs_av (fun γ => av_nonneg (hg W γ)) (fun γ => av_nonneg (hh W γ)) fun γ =>
  cs_av (hg W γ) (hh W γ) (ht W γ)
end MiMC.Envelope.PredictA
end
