import CoreA
/-! # Conditioning on a restriction of a permutation -/
open Finset Equiv Matrix
noncomputable section
namespace MiMC.Envelope.PredictA
variable {Ω α M I J : Type} [Fintype Ω] [Fintype α] [Fintype M] [Fintype I] [Fintype J]
  [DecidableEq α] [DecidableEq M]
def fiber (σ : Ω → Perm α) (W : M → α) (a : Ω) :=
  univ.filter fun b => σ b ∘ W = σ a ∘ W

def postMean (σ : Ω → Perm α) (W : M → α) (F : Ω → Ω → ℝ) :=
  (∑ a, (∑ b ∈ fiber σ W a, F a b) / (fiber σ W a).card) / Fintype.card Ω

def agree (σ : Ω → Perm α) (a b : Ω) :=
  (univ.filter fun x => σ a x = σ b x).card

def rowGram (D : (M → α) → Matrix I J ℝ) (W : M → α) := D W * (D W)ᵀ
def eig (σ : Ω → Perm α) {t : ℕ} (D : (M → α) → Matrix I (Fin t → α) ℝ) (l : ℝ) : Prop :=
  ∀ W i X, l * D W i X = (∑ a, D (σ a ∘ W) i (σ a ∘ X)) / Fintype.card Ω
end MiMC.Envelope.PredictA
end
