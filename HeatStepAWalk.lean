import Mathlib.Algebra.BigOperators.Field
import WalkA
import HeatStepABox

/-! # Splitting the cubic walk into translation averages -/
open Finset Equiv
open scoped Classical
noncomputable section
namespace MiMC.Envelope.Heat

variable {α : Type} [Field α] [Fintype α] {h : ℕ}

def avg (f : Rows α h → ℝ) (x : Rows α h) :=
  (∑ z : α, f (shift x z)) / Fintype.card α

omit [Fintype α] in
lemma shift_shift (x : Rows α h) (u v : α) : shift (shift x u) v = shift x (u+v) := by
  ext i
  exact add_assoc _ _ _

lemma shift_sum (f : Rows α h → ℝ) (z : α) :
    (∑ x : Rows α h, f (shift x z)) = ∑ x, f x :=
  Equiv.sum_comp (post (Fin h) (Equiv.addRight z)) f

lemma cube_sum (hq : Fintype.card α % 3 = 2) (f : Rows α h → ℝ) :
    (∑ x : Rows α h, f (cube hq x)) = ∑ x, f x :=
  Equiv.sum_comp (post (Fin h) (cubePerm hq)) f

lemma root_sum (hq : Fintype.card α % 3 = 2) (f : Rows α h → ℝ) :
    (∑ x : Rows α h, f (root hq x)) = ∑ x, f x :=
  Equiv.sum_comp (post (Fin h) (cubePerm hq)⁻¹) f

lemma cube_root (hq : Fintype.card α % 3 = 2) (x : Rows α h) :
    cube hq (root hq x) = x := by
  ext i
  exact (cubePerm hq).apply_symm_apply (x i)

lemma avg_inv (f : Rows α h → ℝ) : transInv (avg f) := by
  intro x z
  unfold avg
  simp only [shift_shift]
  exact congrArg (· / (Fintype.card α : ℝ))
    (Equiv.sum_comp (Equiv.addLeft z) (fun u => f (shift x u)))

lemma avg_nonneg {f : Rows α h → ℝ} (hf : ∀ x, 0 ≤ f x) (x) : 0 ≤ avg f x :=
  div_nonneg (sum_nonneg fun _ _ => hf _) (Nat.cast_nonneg _)

lemma avg_pair (w f : Rows α h → ℝ) (hw : transInv w) :
    (∑ x, w x * avg f x) = ∑ x, w x * f x := by
  have hu (z : α) : (∑ x, w x * f (shift x z)) = ∑ x, w x * f x := by
    simpa only [hw _ z] using shift_sum (fun x => w x * f x) z
  simp only [avg, ← mul_div_assoc, ← sum_div, Finset.mul_sum]
  rw [sum_comm]
  simp only [hu, sum_const, card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_pos.ne')

lemma avg_mass (f : Rows α h → ℝ) : (∑ x, avg f x) = ∑ x, f x := by
  simpa only [one_mul] using avg_pair (fun _ => 1) f (fun _ _ => rfl)

lemma avg_energy (f : Rows α h → ℝ) : (∑ x, avg f x ^ 2) ≤ ∑ x, f x ^ 2 := by
  have ha := avg_pair (avg f) f (avg_inv f)
  simp only [← sq] at ha
  have hh : (∑ x, 2*(avg f x * f x)) ≤ ∑ x, (avg f x ^ 2 + f x ^ 2) := by
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (avg f i - f i)]
  rw [← mul_sum,← ha,sum_add_distrib] at hh
  linarith

def middle (hq : Fintype.card α % 3 = 2) (v : Rows α h → ℝ) :=
  avg (fun y => avg v (root hq y))

lemma step_avg (hq : Fintype.card α % 3 = 2) (v : Rows α h → ℝ) :
    step hq v = avg (fun x => middle hq v (cube hq x)) := by
  funext x
  simp only [step,KeyA,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
    avg,middle,← sum_div,div_div,mul_assoc]
  rfl

lemma mid_nonneg (hq : Fintype.card α % 3 = 2) {v : Rows α h → ℝ} (hv : ∀ x, 0 ≤ v x) :
    ∀ x, 0 ≤ middle hq v x :=
  avg_nonneg (fun _ => avg_nonneg hv _)

lemma step_nonneg (hq : Fintype.card α % 3 = 2) {v : Rows α h → ℝ} (hv : ∀ x, 0 ≤ v x) :
    ∀ x, 0 ≤ step hq v x := by
  rw [step_avg]
  exact avg_nonneg (fun _ => mid_nonneg hq hv _)

lemma mid_energy (hq : Fintype.card α % 3 = 2) (v : Rows α h → ℝ) :
    (∑ x, middle hq v x ^ 2) ≤ ∑ x, v x ^ 2 :=
  (avg_energy _).trans ((root_sum hq (fun y => avg v y ^ 2)).trans_le (avg_energy v))

lemma step_energy (hq : Fintype.card α % 3 = 2) (v : Rows α h → ℝ) :
    (∑ x, step hq v x ^ 2) ≤ ∑ x, v x ^ 2 := by
  rw [step_avg]
  exact (avg_energy _).trans ((cube_sum hq (fun y => middle hq v y ^ 2)).trans_le
    (mid_energy hq v))

lemma step_mass (hq : Fintype.card α % 3 = 2) (v : Rows α h → ℝ) :
    (∑ x, step hq v x) = ∑ x, v x := by
  rw [step_avg,avg_mass,cube_sum]
  unfold middle
  rw [avg_mass,root_sum,avg_mass]

end MiMC.Envelope.Heat
end
