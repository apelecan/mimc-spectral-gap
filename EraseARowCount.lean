import RelCorA
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Counting unshared labels between two rows of the pool -/
open Finset Equiv
noncomputable section
namespace MiMC.Envelope.EraseA
variable {α : Type} [Fintype α] [DecidableEq α] {b t : ℕ}
local notation "q" => Fintype.card α

def poolEquiv (I : Fin b → Bool) : (Fin b × Bool → α) ≃ ((Fin b → α) × (Fin b → α)) where
  toFun W := (fun i => W (i,I i),fun i => W (i,!(I i)))
  invFun u p := if p.2 = I p.1 then u.1 p.1 else u.2 p.1
  left_inv W := by
    funext ⟨i,j⟩
    cases h : I i <;> cases j <;> simp [h]
  right_inv u := by
    ext i <;> simp

def readRow (W : Fin b × Bool → α) (I : Fin b → Bool) (X : Fin t → α) :=
  Sum.elim (fun i => W (i,I i)) X

def row_avg (f : (Fin b ⊕ Fin t → α) → ℝ) (W : Fin b × Bool → α)
    (I J : Fin b → Bool) : ℝ :=
  ∑ X : Fin t → α, relcor f (readRow W I X) (readRow W J X)

namespace RowCount

def cell (S : Finset α) (i j : Bool) (x : α) :=
  if j ≠ i ∧ x ∉ S then (1/5:ℝ)^2 else 1

omit [Fintype α] in
lemma cell_nonneg (S : Finset α) (i j : Bool) (x : α) : 0 ≤ cell S i j x := by
  unfold cell
  split <;> positivity

lemma cell_sum (S : Finset α) (hs : 100*S.card ≤ q) (i : Bool) :
    (∑ x, ∑ j, cell S i j x) ≤ 4/3*(q:ℝ) := by
  have hx (x : α) : (∑ j, cell S i j x) =
      (1+(1/5:ℝ)^2)+(if x∈S then 1-(1/5:ℝ)^2 else 0) := by
    rw [Fintype.sum_bool]
    by_cases h : x ∈ S <;> cases i <;> norm_num [cell,h]
  simp only [hx,sum_add_distrib,Finset.sum_ite_mem,univ_inter,sum_const,card_univ,nsmul_eq_mul]
  have hh : 100*(S.card:ℝ) ≤ q := by exact_mod_cast hs
  linarith [Nat.cast_nonneg (α:=ℝ) S.card]

lemma cells_sum (S : Finset α) (hs : 100*S.card ≤ q) (I : Fin b → Bool) :
    (∑ B : Fin b → α, ∑ J : Fin b → Bool, ∏ i, cell S (I i) (J i) (B i)) ≤
      (4/3*(q:ℝ))^b := by
  have hh (B : Fin b → α) : (∑ J : Fin b → Bool, ∏ i, cell S (I i) (J i) (B i)) =
      ∏ i, ∑ j, cell S (I i) j (B i) :=
    (Fintype.prod_sum (fun i j => cell S (I i) j (B i))).symm
  simp only [hh]
  rw [← Fintype.prod_sum (fun i x => ∑ j, cell S (I i) j x)]
  refine (prod_le_prod (fun i _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => cell_nonneg _ _ _ _)
    (fun i _ => cell_sum S hs (I i))).trans_eq ?_
  simp

omit [Fintype α] in
lemma cells_le (A B : Fin b → α) (I J : Fin b → Bool) (X : Fin t → α)
    (h : Function.Injective (readRow ((poolEquiv I).symm (A,B)) J X)) :
    let y := readRow ((poolEquiv I).symm (A,B)) J X
    let S := univ.image (Sum.elim A X)
    ((1/5:ℝ)^2)^((univ.image y \ S).card) ≤ ∏ i, cell S (I i) (J i) (B i) := by
  intro y S
  let T := univ.filter fun i => J i ≠ I i ∧ B i ∉ S
  have hsub : T.image (fun i => y (.inl i)) ⊆ univ.image y \ S := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hne,hout⟩ := (mem_filter.mp hi).2
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,?_⟩
    simpa [y,readRow,poolEquiv,hne] using hout
  have hinj : Function.Injective (fun i => y (.inl i)) := fun i j hij => Sum.inl.inj (h hij)
  have hc := card_le_card hsub
  rw [card_image_of_injective _ hinj] at hc
  unfold cell
  rw [← prod_filter,prod_const]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hc

end RowCount
end MiMC.Envelope.EraseA
end
