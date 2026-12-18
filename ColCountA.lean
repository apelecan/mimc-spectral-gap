import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Linarith

/-! # Counting the extra labels of a permuted list -/
open Finset Equiv
noncomputable section
namespace MiMC.Envelope.ColCount

variable {α : Type} [Fintype α] [DecidableEq α] {t : ℕ} {c : ℝ}

def fixed (π : Perm α) := univ.filter fun x => π x = x

def bad (π : Perm α) (X : Fin t → α) : Finset α :=
  fixed π ∪ (univ.image (π ∘ X) ∪ univ.image (π.symm ∘ X))

def labels (π : Perm α) (X : Fin t → α) : Finset α :=
  univ.image (π ∘ X) ∪ univ.image X

def weight (c : ℝ) (π : Perm α) (X : Fin t → α) :=
  if Function.Injective X then c^(labels π X).card else 0

lemma bad_card (π : Perm α) (X : Fin t → α) :
    ((bad π X).card:ℝ) ≤ (fixed π).card + 2 * (t:ℝ) := by
  have h (f : Fin t → α) : #(univ.image f) ≤ t := card_image_le.trans (by simp)
  have hu : #(bad π X) ≤ #(fixed π) + (t+t) :=
    (card_union_le (fixed π) _).trans (Nat.add_le_add le_rfl
      ((card_union_le _ _).trans (Nat.add_le_add (h (π ∘ X)) (h (π.symm ∘ X)))))
  rw [two_mul]
  exact_mod_cast hu

omit [Fintype α] in
lemma cons_labels (π : Perm α) (X : Fin t → α) (x : α) :
    labels π (Fin.cons x X) = insert (π x) (insert x (labels π X)) := by
  ext y
  simp only [labels,mem_union,mem_image,mem_univ,true_and,Fin.exists_fin_succ,
    Function.comp_apply,Fin.cons_zero,Fin.cons_succ,mem_insert]
  grind

lemma cons_card (π : Perm α) (X : Fin t → α) (x : α)
    (hi : Function.Injective (Fin.cons x X)) (hx : x ∉ bad π X) :
    (labels π (Fin.cons x X)).card = (labels π X).card + 2 := by
  have hn := (Fin.cons_injective_iff.mp hi).1
  have hm : x ∉ labels π X := by
    intro h
    rcases mem_union.mp h with h|h
    · exact hx (mem_union.mpr (.inr (mem_union.mpr (.inl h))))
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    exact hn ⟨j,hj⟩
  have hm' : π x ∉ insert x (labels π X) := by
    intro h
    rcases mem_insert.mp h with h|h
    · exact hx (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,h⟩)))
    rcases mem_union.mp h with h|h
    · obtain ⟨j,_,hj⟩ := mem_image.mp h
      exact hn ⟨j,π.injective hj⟩
    obtain ⟨j,hj,hjx⟩ := mem_image.mp h
    apply hx
    refine mem_union.mpr (.inr (mem_union.mpr (.inr (mem_image.mpr ⟨j,hj,?_⟩))))
    simp [hjx]
  rw [cons_labels,card_insert_of_notMem hm',card_insert_of_notMem hm]

lemma weight_cons (hc : 0 < c) (hc1 : c ≤ 1) (π : Perm α) (X : Fin t → α) (x : α) :
    weight c π (Fin.cons x X) ≤ ((if x ∈ bad π X then 1 else 0) + c^2) * weight c π X := by
  unfold weight
  split
  next hi =>
    rw [if_pos (Fin.cons_injective_iff.mp hi).2]
    by_cases hx : x ∈ bad π X
    · rw [if_pos hx,add_mul,one_mul]
      refine le_add_of_le_of_nonneg (pow_le_pow_of_le_one hc.le hc1 ?_) (by positivity)
      rw [cons_labels]
      exact card_le_card ((subset_insert _ _).trans (subset_insert _ _))
    rw [if_neg hx,zero_add,cons_card π X x hi hx,pow_add,mul_comm]
  next =>
    split_ifs <;> positivity

lemma weight_sum_cons (hc : 0 < c) (hc1 : c ≤ 1) (π : Perm α) (X : Fin t → α) :
    (∑ x, weight c π (Fin.cons x X)) ≤
      ((fixed π).card + 2*(t:ℝ) + Fintype.card α*c^2) * weight c π X := by
  refine (sum_le_sum fun x _ => weight_cons hc hc1 π X x).trans ?_
  rw [← sum_mul,sum_add_distrib,sum_ite_mem,univ_inter,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,mul_one,card_univ]
  apply mul_le_mul_of_nonneg_right (add_le_add (bad_card π X) le_rfl)
  unfold weight
  split <;> positivity

lemma weight_sum (hc : 0 < c) (hc1 : c ≤ 1) (π : Perm α) (t : ℕ) :
    (∑ X : Fin t → α, weight c π X) ≤
      ((fixed π).card + 2*(t:ℝ) + Fintype.card α*c^2)^t := by
  induction t with
  | zero =>
    simp [weight,labels,Function.Injective]
  | succ t ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (t+1) => α)).sum_comp (weight (t:=t+1) c π),
      Fintype.sum_prod_type,sum_comm]
    change (∑ X : Fin t → α, ∑ x : α, weight c π (Fin.cons x X)) ≤ _
    refine (sum_le_sum (fun X _ => weight_sum_cons hc hc1 π X)).trans ?_
    rw [← mul_sum,pow_succ' _ t]
    have h : ((fixed π).card:ℝ) + 2*t + Fintype.card α*c^2 ≤
        (fixed π).card + 2*((t+1:ℕ):ℝ) + Fintype.card α*c^2 := by push_cast; linarith
    refine mul_le_mul h (ih.trans (pow_le_pow_left₀ (by positivity) h _)) ?_ (by positivity)
    exact sum_nonneg fun X _ => by unfold weight; split <;> positivity

end MiMC.Envelope.ColCount
end
