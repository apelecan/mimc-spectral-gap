import MiMCLongLists
open Finset Equiv
noncomputable section
namespace MiMC.Envelope
variable {α : Type} [Field α] [Fintype α] [DecidableEq α] {k : ℕ}

abbrev KeyA (α : Type) := α × α × α

def step (hq : Fintype.card α % 3 = 2) (v : (Fin k ↪ α) → ℝ) (x : Fin k ↪ α) : ℝ :=
  (∑ z : KeyA α, v (x.trans (cubicStep hq z).toEmbedding)) / Fintype.card (KeyA α)

def pointA (y : Fin k ↪ α) (x : Fin k ↪ α) : ℝ := if x = y then 1 else 0

def kernelA (hq : Fintype.card α % 3 = 2) (n : ℕ) (x y : Fin k ↪ α) : ℝ :=
  (step hq)^[n] (pointA y) x

def walkPerm (hq : Fintype.card α % 3 = 2) :
    (n : ℕ) → (Fin n → KeyA α) → Perm α
  | 0, _ => 1
  | n+1, w => walkPerm hq n (Fin.tail w) * cubicStep hq (w 0)

end MiMC.Envelope
end
