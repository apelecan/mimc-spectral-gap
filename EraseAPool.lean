import EraseABase
import EraseARow
/-! # One of two choices at each slot -/
open Finset Equiv Matrix
open MiMC.Cubic.Dense MiMC.Cubic.Column
noncomputable section
namespace MiMC.Envelope.EraseA
variable {α : Type} [Fintype α] {b t : ℕ}

def poolFull (I : Fin b → Bool) :
    ((Fin b × Bool → α) × (Fin t → α)) ≃ ((Fin b → α) × (Fin b ⊕ Fin t → α)) where
  toFun p := (fun a => p.1 (a,!I a), Sum.elim (fun a => p.1 (a,I a)) p.2)
  invFun p := (fun j => if j.2 = I j.1 then p.2 (.inl j.1) else p.1 j.1,
    fun j => p.2 (.inr j))
  left_inv p := by
    ext i
    · rcases i with ⟨a,c⟩
      change (if c = I a then p.1 (a,I a) else p.1 (a,!I a)) = p.1 (a,c)
      cases c <;> cases I a <;> rfl
    · rfl
  right_inv p := by
    apply Prod.ext
    · funext a
      change (if (!I a) = I a then p.2 (.inl a) else p.1 a) = p.1 a
      simp
    · funext j
      cases j with
      | inl a => exact if_pos rfl
      | inr j => rfl

lemma pool_sum (f : (Fin b ⊕ Fin t → α) → ℝ) (I : Fin b → Bool) :
    (∑ W, ∑ X, poolTable b t f W I X) =
      (Fintype.card α:ℝ)^b * ∑ x, f x := by
  have he := Equiv.sum_comp (poolFull (α := α) (t := t) I) (fun p => f p.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simpa only [poolFull,Equiv.coe_fn_mk,poolTable,of_apply,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using he

lemma pool_mass (f : (Fin b ⊕ Fin t → α) → ℝ) :
    mass (poolTable b t f) = 2^b * (Fintype.card α:ℝ)^b * ∑ x, f x ^ 2 := by
  simp only [mass,hs_squares_rows]
  rw [sum_comm]
  have he (I : Fin b → Bool) : (∑ W, ∑ X, poolTable b t f W I X ^ 2) =
      (Fintype.card α:ℝ)^b * ∑ x, f x^2 := by
    simpa only [poolTable, Matrix.of_apply] using pool_sum (fun x => f x ^ 2) I
  simp only [he,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]

lemma pool_hide [Nonempty α] (f : (Fin b ⊕ Fin t → α) → ℝ)
    (hz : ∀ (x : Fin b ⊕ Fin t → α) (a : Fin b ⊕ Fin t), (∑ y, f (Function.update x a y)) = 0)
    (W : Fin b × Bool → α) (I : Fin b → Bool) (X : Fin t → α) (a : Fin b) (c : Bool) :
    hide (a,c) (poolTable b t f) W I X = if c = I a then 0 else poolTable b t f W I X := by
  simp only [hide,poolTable,Matrix.of_apply]
  split
  next e =>
    subst c
    have he (y : α) :
        Sum.elim (fun i => Function.update W (a,I a) y (i,I i)) X =
        Function.update (Sum.elim (fun i => W (i,I i)) X) (.inl a) y := by
      funext j
      cases j with
      | inl i =>
        by_cases h : i = a
        · subst i; simp
        · simp [Function.update_of_ne, h]
      | inr j => simp
    simp only [he,hz,zero_div]
  next e =>
    have he (y : α) :
        (fun i => Function.update W (a,c) y (i,I i)) = (fun i => W (i,I i)) := by
      funext i
      apply Function.update_of_ne
      intro h
      obtain ⟨rfl,hc⟩ := Prod.mk.inj h
      exact e hc.symm
    simp only [he,sum_const,card_univ,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast (Fintype.card_ne_zero (α:=α)))

lemma pool_dep [Nonempty α] (f : (Fin b ⊕ Fin t → α) → ℝ)
    (hz : ∀ (x : Fin b ⊕ Fin t → α) (a : Fin b ⊕ Fin t), (∑ y, f (Function.update x a y)) = 0) :
    dep (poolTable b t f) = (b:ℝ) * mass (poolTable b t f) := by
  let D := poolTable b t f
  have he (a : Fin b) : (∑ c : Bool, mass (D - hide (a,c) D)) = mass D := by
    simp only [Fintype.sum_bool,mass,hs_squares_rows,Pi.sub_apply,Matrix.sub_apply,
      D, pool_hide f hz,← sum_add_distrib]
    refine sum_congr rfl fun W _ => sum_congr rfl fun I _ => sum_congr rfl fun X _ => ?_
    cases I a <;> simp
  change (∑ a, mass (D - hide a D)) = (b:ℝ) * mass D
  rw [Fintype.sum_prod_type]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end MiMC.Envelope.EraseA
end
