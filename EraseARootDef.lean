import EraseAGram
open Matrix
open MiMC.Cubic.Dense
noncomputable section
namespace MiMC.Envelope.EraseA
variable {α M I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
def rows (D : (M → α) → Matrix I J ℝ) (X : M → α) := gramRoot (D X)
def cols (D : (M → α) → Matrix I J ℝ) (X : M → α) := gramRoot (D X)ᵀ
end MiMC.Envelope.EraseA
end
