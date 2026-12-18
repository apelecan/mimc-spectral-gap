import EraseAOrbit
/-! # Orthogonal coordinate projections -/
open Finset Equiv Matrix
open MiMC.Cubic.Dense MiMC.Cubic.Column
noncomputable section
namespace MiMC.Envelope.EraseA
variable {α M I J W : Type} [Fintype α] [DecidableEq M]
variable (a b : M) (D H : Tab α M I J)

lemma hide_diff : hide a (D-H) = hide a D - hide a H := by
  ext X i j
  simp only [hide,of_apply,Pi.sub_apply,Matrix.sub_apply,sum_sub_distrib,sub_div]

lemma hide_zero : hide a (0 : Tab α M I J) = 0 := by
  ext X i j
  simp [hide]

lemma hide_face (X : M → α) (y : α) : hide a D (Function.update X a y) = hide a D X := by
  ext i j
  simp only [hide,of_apply,Function.update_idem]

variable [Nonempty α]

lemma hide_idem : hide a (hide a D) = hide a D := by
  ext X i j
  change (∑ y, hide a D (Function.update X a y) i j) / Fintype.card α = _
  simp only [hide_face,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (Fintype.card_ne_zero (α:=α)))

omit [Nonempty α] in
lemma hide_comm : hide a (hide b D) = hide b (hide a D) := by
  by_cases h : a = b
  · rw [h]
  ext X i j
  simp only [hide,of_apply,← sum_div]
  rw [sum_comm]
  simp only [Function.update_comm h]

omit [Nonempty α] in
lemma hide_rel (e : Perm α → Perm I) (k : Perm α → Perm J) (σ : Perm α) :
    hide a (rel e k D σ) = rel e k (hide a D) σ := by
  ext X i j
  simp only [hide,of_apply,rel,submatrix_apply]
  congr 1
  refine Fintype.sum_equiv σ _ _ fun y => ?_
  have hh : σ ∘ Function.update X a y = Function.update (σ ∘ X) a (σ y) := by
    funext b
    by_cases h : b = a
    · subst b; simp
    · simp [h]
  rw [hh]

omit [Nonempty α] in
lemma hide_avg [DecidableEq α] (e : Perm α → Perm I) (k : Perm α → Perm J) :
    hide a (avg e k D) = avg e k (hide a D) := by
  ext X i j
  have h (σ : Perm α) : (∑ y, rel e k D σ (Function.update X a y) i j)/Fintype.card α =
      rel e k (hide a D) σ X i j := congrFun (congrFun (congrFun (hide_rel a D e k σ) X) i) j
  change (∑ y, (∑ σ, rel e k D σ (Function.update X a y) i j)/Fintype.card (Perm α)) /
      Fintype.card α = (∑ σ, rel e k (hide a D) σ X i j)/Fintype.card (Perm α)
  simp only [← h,← sum_div]
  rw [sum_comm,div_div,div_div,mul_comm]

omit [DecidableEq M] [Nonempty α] in
lemma avg_diff [DecidableEq α] (e : Perm α → Perm I) (k : Perm α → Perm J) :
    avg e k (D-H) = avg e k D - avg e k H := by
  ext X i j
  simp only [avg,of_apply,Pi.sub_apply,Matrix.sub_apply,sum_sub_distrib,sub_div]

variable [Fintype M] [Fintype I] [Fintype J]

omit [Fintype M] [Nonempty α] in
lemma hide_pair (X : M → α) :
    hs (D X) (hide a H X) =
      (∑ y, hs (D X) (H (Function.update X a y))) / Fintype.card α := by
  simp only [hs_sum,hide,of_apply,← mul_div_assoc,Finset.mul_sum,← sum_div]
  rw [sum_comm]

omit [Nonempty α] in
lemma hide_adj : (∑ X, hs (D X) (hide a H X)) = ∑ X, hs (hide a D X) (H X) := by
  let E : ((M → α) × α) → ((M → α) × α) := fun p =>
    (Function.update p.1 a p.2,p.1 a)
  have hE : Function.Involutive E := fun p => by simp [E]
  have hh := Equiv.sum_comp hE.toPerm
    (fun p => hs (H p.1) (D (Function.update p.1 a p.2)))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  simp only [Function.Involutive.toPerm,Equiv.coe_fn_mk,E,Function.update_idem,Function.update_eq_self] at hh
  simp_rw [hide_pair,fun X => hs_symm (hide a D X),hide_pair]
  simp only [← sum_div]
  simp_rw [fun X y => hs_symm (D X) (H (Function.update X a y))]
  rw [hh]

lemma hide_sq : (∑ X, hs (D X) (hide a D X)) = mass (hide a D) := by
  have hh := hide_adj a D (hide a D)
  rw [hide_idem] at hh
  exact hh

lemma mass_split : mass D = mass (hide a D) + mass (D-hide a D) := by
  have h : mass (D-hide a D) = mass D + mass (hide a D) - 2*mass (hide a D) := by
    change (∑ X, dist2 (D X) (hide a D X)) = _
    simp only [dist2_eq,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,hide_sq]
    rfl
  linarith only [h]

lemma dep_split : dep D = dep (hide a D) + dep (D-hide a D) := by
  unfold dep
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [mass_split a (D-hide b D),hide_diff,hide_comm a b,hide_diff]
  rw [sub_sub_sub_comm D (hide b D)]

variable [Fintype W]
lemma energy_split (P : W → Perm α) (e : Perm α → Perm I) (k : Perm α → Perm J) :
    energy P e k D = energy P e k (hide a D) + energy P e k (D-hide a D) := by
  simp only [energy_motion,← add_div,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  rw [mass_split a (rel e k D (P w)-D),hide_diff,hide_rel]
  have hh : rel e k (D-hide a D) (P w) = rel e k D (P w)-rel e k (hide a D) (P w) := rfl
  rw [hh,sub_sub_sub_comm (rel e k D (P w)) D]

lemma avg_split [DecidableEq α] (e : Perm α → Perm I) (k : Perm α → Perm J) :
    mass (avg e k D) = mass (avg e k (hide a D)) + mass (avg e k (D-hide a D)) := by
  rw [mass_split a,hide_avg,avg_diff]

end MiMC.Envelope.EraseA
end
