import WalkA
noncomputable section
namespace MiMC.Envelope
def RangeA (α : Type) [Field α] [Fintype α] (β ν : ℝ) : Prop :=
  β < 1/4 ∨ ∃ H : AddSubgroup α, (Fintype.card α:ℝ)^(β+ν) ≤ (Nat.card H:ℝ) ∧
    (Fintype.card α:ℝ)^β * (Nat.card H:ℝ)^2 ≤ (Fintype.card α:ℝ)^(1-ν)
end MiMC.Envelope
end
