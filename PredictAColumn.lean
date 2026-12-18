import PredictAMass
import PredictAPolar
/-! # Prediction test on the column Gram root -/
open Finset Equiv Matrix
open MiMC.Envelope.EraseA MiMC.Cubic.Column MiMC.Cubic.Dense
noncomputable section
namespace MiMC.Envelope.PredictA
variable {Ω α M I : Type} [Fintype Ω] [Fintype α] [Fintype M] [Fintype I]
  [DecidableEq α] [DecidableEq M] {t : ℕ}

local notation "triv" => (fun _ : Perm α => Equiv.refl I)
local notation "e" => (act (α := α) (Fin t))

omit [Fintype M] [DecidableEq M] in
lemma col_gram (D : (M → α) → Matrix I (Fin t → α) ℝ)
    (γ : Perm α) (W : M → α) :
    let H := rel e e (cols D) γ W
    let L := rel triv e D γ W
    H * Hᵀ = Lᵀ * L := by
  let L := rel triv e D γ W
  let H := rel e e (cols D) γ W
  have hid : H = gramRoot Lᵀ := by
    unfold L rel
    rw [transpose_submatrix,gramRoot_submatrix]
    rfl
  change H * Hᵀ = Lᵀ * L
  rw [hid,gramRoot_symm,gramRoot_mul,transpose_transpose]

variable (σ : Ω → Perm α) (D : (M → α) → Matrix I (Fin t → α) ℝ)

omit [Fintype M] [DecidableEq M] in
lemma col_match_eq (W : M → α) (π : Perm α) :
    av (fun γ => hs (rel triv e D γ W) (rel triv e D γ W * U (e π))) = colMatch D W π := by
  simp only [av,colMatch,hs_sum,Fintype.sum_prod_type,U_right]
  rfl

omit [DecidableEq M] in
lemma col_av_eq (W : M → α) :
    av (fun γ : Perm α => av (fun a =>
      hs ((comp σ W t a)ᵀ*(comp σ W t a))
        ((rel triv e D γ W)ᵀ * rel triv e D γ W))) =
    postMean σ W (fun a b => colMatch D W ((σ a)⁻¹ * σ b)) := by
  have he (γ : Perm α) (a : Ω) :
      hs ((comp σ W t a)ᵀ*(comp σ W t a))
        ((rel triv e D γ W)ᵀ * rel triv e D γ W) =
      hs (rel triv e D γ W * (comp σ W t a)ᵀ) (rel triv e D γ W * (comp σ W t a)ᵀ) := by
    rw [hs_symm]
    simpa only [transpose_transpose] using gram_norm (rel triv e D γ W)ᵀ (comp σ W t a)ᵀ
  simp_rw [he,comp_overlap σ W t]
  rw [av_postMean]
  simp_rw [col_match_eq]

lemma col_mass_eq [Nonempty Ω] :
    (∑ W : M → α, av (fun _ : Perm α => av (fun a =>
      hs (D (σ a ∘ W)) (D (σ a ∘ W))))) = mass D := by
  simp only [av_const]
  exact sum_observed σ (fun W => hs (D W) (D W))

theorem predict_col [Nonempty Ω] {l : ℝ} (he : eig σ D l) :
    (l * mass (avg e e (cols D)))^2 ≤ mass D *
      (∑ W : M → α, postMean σ W (fun a b => colMatch D W ((σ a)⁻¹ * σ b))) := by
  let B (W : M → α) (γ : Perm α) := rel e e (cols D) γ W * polar (D W)ᵀ
  let F (W : M → α) (γ : Perm α) (a : Ω) :=
    hs (D (σ a ∘ W) * comp σ W t a) (B W γ)ᵀ
  let G (W : M → α) (_ : Perm α) (a : Ω) :=
    hs (D (σ a ∘ W)) (D (σ a ∘ W))
  let H (W : M → α) (γ : Perm α) (a : Ω) :=
    hs ((comp σ W t a)ᵀ*(comp σ W t a))
      ((rel triv e D γ W)ᵀ * rel triv e D γ W)
  have hg : ∀ W γ a, 0 ≤ G W γ a := fun _ _ _ => hs_nonneg _
  have hH (W : M → α) (γ : Perm α) (a : Ω) :
      H W γ a =
      hs (comp σ W t a * rel e e (cols D) γ W)
        (comp σ W t a * rel e e (cols D) γ W) := by
    unfold H
    rw [← col_gram D γ W]
    simpa only [transpose_transpose] using gram_norm (comp σ W t a)ᵀ (rel e e (cols D) γ W)
  have hh (W : M → α) (γ : Perm α) (a : Ω) : 0 ≤ H W γ a := by
    rw [hH]
    exact hs_nonneg _
  have ht (W : M → α) (γ : Perm α) (a : Ω) :
      F W γ a ^2 ≤ G W γ a * H W γ a := by
    unfold F G
    rw [← hs_tr,transpose_transpose,transpose_mul,hs_adj,transpose_transpose,hH]
    refine (hs_cs _ _).trans ?_
    rw [hs_tr]
    refine mul_le_mul_of_nonneg_left ?_ (hs_nonneg _)
    unfold B
    rw [← Matrix.mul_assoc]
    exact polar_contraction _ _
  have hF (W : M → α) (γ : Perm α) :
      av (F W γ) = l * hs (cols D W) (rel e e (cols D) γ W) := by
    refine (eig_pair σ W D he (B W γ)ᵀ).trans ?_
    unfold B
    rw [← hs_tr,transpose_transpose]
    unfold cols
    rw [← polar_identity (D W)ᵀ,hs_adj',transpose_transpose]
  have hsum := cs_join hg hh ht
  simp only [hF,mass_expr e (fun _ _ => rfl)] at hsum
  unfold G H at hsum
  rw [col_mass_eq σ D] at hsum
  simp only [col_av_eq σ D] at hsum
  exact hsum

end MiMC.Envelope.PredictA
end
