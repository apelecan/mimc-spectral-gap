import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Relabeling and cancellation at an unshared coordinate -/
open Finset Equiv
noncomputable section
namespace MiMC.CancelB
variable {I α : Type} [Fintype I] [Fintype α] [DecidableEq α]
local notation "q" => Fintype.card α
local notation "nI" => Fintype.card I

omit [Fintype α] in
lemma remove_fresh {x y : I ↪ α} {a b : α}
    (ha : a ∈ univ.map y \ univ.map x)
    (hb : b ∈ univ.map x \ univ.map y) :
    univ.map (y.trans (swap a b).toEmbedding) \ univ.map x =
      (univ.map y \ univ.map x).erase a := by
  obtain ⟨_,hax⟩ := mem_sdiff.mp ha
  obtain ⟨hbx,hby⟩ := mem_sdiff.mp hb
  rw [← map_map]
  ext z
  by_cases hza : z = a
  · subst z; simp [hby]
  by_cases hzb : z = b
  · subst z; simp [hbx]
  simp [swap_apply_of_ne_of_ne hza hzb, hza]

variable (C : (I ↪ α) → (I ↪ α) → ℝ)
    (rel : ∀ (x y : I ↪ α) (σ : Perm α),
      C (x.trans σ.toEmbedding) (y.trans σ.toEmbedding) = C x y)
    (slot : ∀ (x y : I ↪ α) (a : α), a ∈ univ.map y →
      ∑ b ∈ insert a (univ.map y)ᶜ, C x (y.trans (swap a b).toEmbedding) = 0)

include rel slot
theorem cancel (x y : I ↪ α) {a : α} {j : ℕ}
    (ha : a ∈ univ.map y \ univ.map x)
    (hj : #(univ.map y \ univ.map x) = j+1) :
    (((q-nI-j : ℕ) : ℝ) * C x y) =
      -∑ b ∈ univ.map x \ univ.map y, C x (y.trans (swap a b).toEmbedding) := by
  obtain ⟨hay,hax⟩ := mem_sdiff.mp ha
  let U := insert a (univ.map y)ᶜ
  let V := univ.map x
  let z (b : α) := C x (y.trans (swap a b).toEmbedding)
  have inter : U ∩ V = univ.map x \ univ.map y := by
    ext k
    by_cases he : k = a
    · subst k; simp [U,V,hax]
    simp [U,V,he,and_comm]
  have hc : #(U \ V) = q-nI-j := by
    have hU : #U = q-nI+1 := by
      rw [show U = insert a (univ.map y)ᶜ from rfl,card_insert_of_notMem (by simpa using hay),
        card_compl,card_map,card_univ]
    have hh := card_sdiff_add_card_inter U V
    rw [inter,card_sdiff_comm (s := univ.map x) (t := univ.map y) (by simp),hj,hU] at hh
    omega
  have fresh : (∑ b ∈ U \ V, z b) = ((q-nI-j : ℕ):ℝ) * C x y := by
    rw [← hc, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl ?_
    intro b hb
    have hbx := (mem_sdiff.mp hb).2
    have hfix : x.trans (swap a b).toEmbedding = x := by
      refine Function.Embedding.ext fun i => swap_apply_of_ne_of_ne ?_ ?_
      · exact fun e => hax (mem_map.mpr ⟨i,mem_univ _,e⟩)
      · exact fun e => hbx (mem_map.mpr ⟨i,mem_univ _,e⟩)
    have he := rel x y (swap a b)
    rwa [hfix] at he
  have hz : (∑ b ∈ U ∩ V, z b) + (∑ b ∈ U \ V, z b) = 0 :=
    (sum_inter_add_sum_diff U V z).trans (slot x y a hay)
  rw [fresh,inter,add_comm] at hz
  exact eq_neg_of_add_eq_zero_left hz

end MiMC.CancelB
end
