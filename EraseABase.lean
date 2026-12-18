import CoreA
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
/-! # Relabeling and coordinate averages for a pool of independent labels -/
open Finset Equiv Matrix
noncomputable section
namespace MiMC
variable {I J : Type} [Fintype I] [Fintype J]
def hs (A B : Matrix I J ℝ) := ∑ ij : J × I, A ij.2 ij.1 * B ij.2 ij.1
lemma hs_sum (A B : Matrix I J ℝ) :
    hs A B = ∑ ij : J × I, A ij.2 ij.1 * B ij.2 ij.1 := rfl
lemma hs_nonneg (A : Matrix I J ℝ) : 0 ≤ hs A A :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _
lemma hs_cs (A B : Matrix I J ℝ) : hs A B ^ 2 ≤ hs A A * hs B B := by
  simp only [hs_sum, ← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun ij : J × I => A ij.2 ij.1) (fun ij : J × I => B ij.2 ij.1)

namespace Cubic.Column
lemma hs_squares (D : Matrix I J ℝ) : hs D D = ∑ x, ∑ i, (D i x)^2 := by
  rw [hs_sum, Fintype.sum_prod_type]
  simp only [sq]
lemma hs_squares_rows (D : Matrix I J ℝ) : hs D D = ∑ i, ∑ x, (D i x)^2 := by
  rw [hs_squares, sum_comm]
lemma hs_symm (D H : Matrix I J ℝ) : hs D H = hs H D := by
  rw [hs_sum, hs_sum]
  exact sum_congr rfl fun _ _ => mul_comm _ _
end Cubic.Column
namespace Cubic.Dense
def dist2 (D H : Matrix I J ℝ) : ℝ := hs (D-H) (D-H)
lemma dist2_eq (D H : Matrix I J ℝ) :
    dist2 D H = hs D D + hs H H - 2*hs D H := by
  simp only [dist2,hs_sum,Matrix.sub_apply,← sum_add_distrib,← sum_sub_distrib,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring
end Cubic.Dense
end MiMC
open MiMC.Cubic.Dense
namespace MiMC.Envelope.EraseA
variable {α M I J W : Type} [Fintype α] [Fintype M] [Fintype I] [Fintype J] [Fintype W]
  [DecidableEq α] [DecidableEq M] [DecidableEq I] [DecidableEq J]
abbrev Tab (α M I J : Type) := (M → α) → Matrix I J ℝ
def act (K : Type) (σ : Perm α) : Perm (K → α) where
  toFun f := σ ∘ f
  invFun f := σ.symm ∘ f
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
def mass (D : (M → α) → Matrix I J ℝ) := ∑ X, hs (D X) (D X)
def rel (e : Perm α → Perm I) (k : Perm α → Perm J) (D : (M → α) → Matrix I J ℝ)
    (σ : Perm α) (X : M → α) : Matrix I J ℝ := (D (σ ∘ X)).submatrix (e σ) (k σ)
def avg (e : Perm α → Perm I) (k : Perm α → Perm J) (D : (M → α) → Matrix I J ℝ)
    (X : M → α) : Matrix I J ℝ :=
  Matrix.of fun i j => (∑ σ : Perm α, D (σ ∘ X) (e σ i) (k σ j)) / Fintype.card (Perm α)
def energy (P : W → Perm α) (e : Perm α → Perm I) (k : Perm α → Perm J)
    (D : (M → α) → Matrix I J ℝ) :=
  (∑ w, ∑ X, dist2 (rel e k D (P w) X) (D X)) / (2 * Fintype.card W)
def hide (a : M) (D : (M → α) → Matrix I J ℝ) (X : M → α) : Matrix I J ℝ :=
  Matrix.of fun i j => (∑ y, D (Function.update X a y) i j) / Fintype.card α
def dep (D : (M → α) → Matrix I J ℝ) :=
  ∑ a : M, mass (D - hide a D)
end MiMC.Envelope.EraseA
end
