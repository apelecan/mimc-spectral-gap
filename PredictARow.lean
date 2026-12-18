import PredictAMass
import PredictAPolar
/-! # Prediction test on the row Gram root -/
open Finset Equiv Matrix
open MiMC.Envelope.EraseA MiMC.Cubic.Column MiMC.Cubic.Dense
noncomputable section
namespace MiMC.Envelope.PredictA

variable {Ω α M I J : Type} [Fintype Ω] [Fintype α] [Fintype M] [Fintype I] [Fintype J]
  [DecidableEq α] [DecidableEq M] [DecidableEq I] {t : ℕ}

lemma polar_dual (D : Matrix I J ℝ) (V : Matrix I I ℝ) :
    hs D (V * polar D) = hs (gramRoot D) V := by
  rw [hs_symm,hs_adj',polar_identity,hs_symm]

lemma product_test (D A : Matrix I J ℝ) (V : Matrix J J ℝ) (H : Matrix I I ℝ) :
    hs (A * V) (H * polar D)^2 ≤ hs V V * hs (A * Aᵀ) (H * Hᵀ) := by
  rw [hs_adj,← Matrix.mul_assoc,gram_norm]
  exact (hs_cs _ _).trans (mul_le_mul_of_nonneg_left
    (polar_contraction D (Aᵀ * H)) (hs_nonneg _))

variable (σ : Ω → Perm α) (D : (M → α) → Matrix I (Fin t → α) ℝ)

local notation "triv" => (fun _ : Perm α => Equiv.refl I)

omit [DecidableEq I] in
lemma row_norm_avg [Nonempty Ω] :
    (∑ W, av (fun γ : Perm α => av (fun a =>
      hs (rowGram D (σ a ∘ W)) (rowGram D (γ ∘ W))))) =
    mass (avg triv triv (rowGram D)) := by
  let R := rowGram D
  rw [← sum_hs_avg triv (fun _ _ => rfl)]
  refine Eq.trans ?_ (sum_observed σ (fun W => hs (R W) (avg triv triv R W)))
  refine sum_congr rfl fun W _ => ?_
  rw [av_swap]
  apply av_eq
  intro a
  have h := av_perm (fun γ : Perm α => hs (R (σ a ∘ W)) (R (γ ∘ W))) (Equiv.mulRight (σ a))
  refine h.symm.trans ?_
  exact av_hs_avg triv R (R (σ a ∘ W)) (σ a ∘ W)

omit [Fintype I] [DecidableEq I] in
lemma count_all (t : ℕ) :
    (∑ W : M → α, av (fun _ : Perm α => av (fun a =>
      hs (comp σ W t a) (comp σ W t a)))) =
    ∑ W : M → α, postMean σ W (fun a b => (agree σ a b:ℝ)^t) := by
  simp only [comp_count,av_const]

theorem predict_row [Nonempty Ω] {l : ℝ} (he : eig σ D l) :
    (l * mass (avg triv triv (rows D)))^2 ≤
      (∑ W : M → α, postMean σ W (fun a b => (agree σ a b:ℝ)^t)) *
      mass (avg triv triv (rowGram D)) := by
  let B (W : M → α) (γ : Perm α) := rows D (γ ∘ W) * polar (D W)
  let F (W : M → α) (γ : Perm α) (a : Ω) :=
    hs (D (σ a ∘ W) * comp σ W t a) (B W γ)
  let G (W : M → α) (_ : Perm α) (a : Ω) := hs (comp σ W t a) (comp σ W t a)
  let H (W : M → α) (γ : Perm α) (a : Ω) :=
    hs (rowGram D (σ a ∘ W)) (rowGram D (γ ∘ W))
  have hh (W γ a) : 0 ≤ H W γ a := by
    unfold H rowGram
    rw [gram_norm]
    exact hs_nonneg _
  have ht (W γ a) : F W γ a ^2 ≤ G W γ a * H W γ a := by
    have hp := product_test (D W) (D (σ a ∘ W)) (comp σ W t a) (gramRoot (D (γ ∘ W)))
    rw [gramRoot_symm,gramRoot_mul] at hp
    exact hp
  have hf (W γ) : av (F W γ) = l * hs (rows D W) (rel triv triv (rows D) γ W) := by
    rw [show av (F W γ) = l * hs (D W) (B W γ) from eig_pair σ W D he (B W γ),
      show hs (D W) (B W γ) = hs (rows D W) (rows D (γ ∘ W)) from polar_dual _ _]
    rfl
  have h := cs_join (G := G) (fun _ _ _ => hs_nonneg _) hh ht
  simp only [hf,mass_expr triv (fun _ _ => rfl)] at h
  rw [← count_all σ t,← row_norm_avg σ D]
  exact h

end MiMC.Envelope.PredictA
end
