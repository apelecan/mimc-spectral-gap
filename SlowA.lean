import GapA
import PredictAPosterior
open Equiv Finset Real
noncomputable section
namespace MiMC.Envelope
open PredictA
variable {α I : Type} [Field α] [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]

structure SlowA (hq : Fintype.card α % 3 = 2) (f : (I → α) → ℝ) : Prop where
  norm : (∑ x, f x ^ 2) = (Fintype.card α:ℝ)^(Fintype.card I)
  coll : ∀ x : I → α, ¬Function.Injective x → f x = 0
  cancel : ∀ x : I → α, ∀ i : I, (∑ y, f (Function.update x i y)) = 0
  eigen : ∀ n : ℕ, ∀ x : I → α,
    (∑ w, f (walkPerm hq n w ∘ x)) / Fintype.card (Fin n → KeyA α) =
      (1 - g (cubicStep hq) (Fintype.card I))^n * f x

def SampleA (hq : Fintype.card α % 3 = 2) (C : ℕ) (δ ε : ℝ) (m : ℕ) : Prop :=
  ∃ n : ℕ, n ≤ C*m ∧ ∀ (M : Type) [Fintype M] [DecidableEq M], Fintype.card M = m →
    ∀ W : M → α, ∀ t : ℕ, t ≤ m →
     postMean (walkPerm hq n) W (fun a b => (agree (walkPerm hq n) a b:ℝ)^t) ≤
       (min (exp (ε*m)) (exp ((1-δ)*Real.log (Fintype.card α))))^t
end MiMC.Envelope
end
