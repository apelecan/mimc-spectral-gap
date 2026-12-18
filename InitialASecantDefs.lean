import InitialARegular
/-! # Variables and equations of a cubic path -/
namespace MiMC.Envelope.Initial
abbrev Col (n h : ℕ) := (Fin n × Fin 3) ⊕ (Fin (n+1) × Fin h)
abbrev Row (n h : ℕ) := (Fin n × Fin h) ⊕ (Fin 2 × Fin h)
variable {n h : ℕ} {α : Type} [Field α]

def Valid (x y : Fin h ↪ α) (v : Col n h → α) : Prop :=
  (∀ (i : Fin n) (j : Fin h), (v (.inr (i.succ,j)) - v (.inl (i,2)))^3 =
    (v (.inr (i.castSucc,j)) + v (.inl (i,0)))^3 + v (.inl (i,1))) ∧
  (∀ j, v (.inr (0,j)) = x j) ∧
  (∀ j, v (.inr (Fin.last n,j)) = y j)

def deriv (v d : Col n h → α) : Row n h → α
  | .inl (i,j) =>
    3*(v (.inr (i.succ,j)) - v (.inl (i,2)))^2 * (d (.inr (i.succ,j)) - d (.inl (i,2))) -
    3*(v (.inr (i.castSucc,j)) + v (.inl (i,0)))^2 * (d (.inr (i.castSucc,j)) + d (.inl (i,0))) -
    d (.inl (i,1))
  | .inr (s,j) => d (.inr (if s = 0 then 0 else Fin.last n,j))

end MiMC.Envelope.Initial
