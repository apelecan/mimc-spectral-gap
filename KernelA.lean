import WalkA
import Mathlib.Algebra.BigOperators.Field
/-! # Path law and reversibility of the symmetrized walk -/
open Finset Equiv Real
noncomputable section
namespace MiMC.Envelope
variable {α : Type} [Field α] [Fintype α] [DecidableEq α] {k : ℕ}
variable (hq : Fintype.card α % 3 = 2)

omit [DecidableEq α] in
theorem cubic_reverse (F : Perm α → ℝ) :
    (∑ w, F ((cubicStep hq w)⁻¹)) = ∑ w, F (cubicStep hq w) := by
  let R (w : KeyA α) := (-w.2.2,-w.2.1,-w.1)
  have he : Function.Involutive R := fun w => by simp [R]
  refine Fintype.sum_equiv (Function.Involutive.toPerm R he) _ _ ?_
  intro w
  change F _ = F (cubicStep hq (R w))
  have h (z : α) : (Equiv.addRight z)⁻¹ = Equiv.addRight (-z) := by
    ext; rfl
  simp only [cubicStep,mul_inv_rev,h,inv_inv,mul_assoc,R]

omit [DecidableEq α] in
theorem walk_succ (n : ℕ) (F : Perm α → ℝ) :
    (∑ w, F (walkPerm hq (n+1) w)) / Fintype.card (Fin (n+1) → KeyA α) =
    (∑ z, (∑ w, F (walkPerm hq n w * cubicStep hq z)) / Fintype.card (Fin n → KeyA α)) /
      Fintype.card (KeyA α) := by
  let e := Fin.consEquiv (n := n) (fun _ => KeyA α)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, ← Fintype.card_congr e,Fintype.card_prod,
    Nat.cast_mul,← Finset.sum_div, div_div,mul_comm (Fintype.card (KeyA α) : ℝ)]
  congr 1

theorem kernel_count (n : ℕ) (x y : Fin k ↪ α) :
    kernelA hq n x y =
    ((univ.filter fun w => x.trans (walkPerm hq n w).toEmbedding = y).card : ℝ) /
    Fintype.card (Fin n → KeyA α) := by
  have h : kernelA hq n x y =
      (∑ w, pointA y (x.trans (walkPerm hq n w).toEmbedding)) /
      Fintype.card (Fin n → KeyA α) := by
    induction n generalizing x with
    | zero => simp [kernelA,walkPerm,show x.trans (1 : Perm α).toEmbedding = x by rfl]
    | succ n ih =>
      rw [walk_succ hq n (fun s => pointA y (x.trans s.toEmbedding))]
      unfold kernelA
      rw [Function.iterate_succ_apply',step]
      exact congrArg (· / (Fintype.card (KeyA α):ℝ)) (sum_congr rfl fun z _ => ih _)
  rw [h]
  simp only [pointA,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem kernel_nonneg (n : ℕ) (x y : Fin k ↪ α) : 0 ≤ kernelA hq n x y := by
  rw [kernel_count]; positivity

theorem kernel_mass (n : ℕ) (x : Fin k ↪ α) : (∑ y, kernelA hq n x y) = 1 := by
  simp_rw [kernel_count]
  rw [← sum_div,div_eq_iff (by exact_mod_cast (Fintype.card_ne_zero (α:=Fin n → KeyA α))),one_mul,← Nat.cast_sum]
  exact_mod_cast (card_eq_sum_card_fiberwise (f := fun w => x.trans
    (walkPerm hq n w).toEmbedding) (s := univ) (t := univ) (fun _ _ => mem_univ _)).symm.trans card_univ

theorem kernel_next (n : ℕ) (x y : Fin k ↪ α) :
    kernelA hq (n+1) x y = step hq (fun z => kernelA hq n z y) x := by
  unfold kernelA
  rw [Function.iterate_succ_apply']

omit [DecidableEq α] in
theorem step_adj (f v : (Fin k ↪ α) → ℝ) :
    (∑ x, step hq f x * v x) = ∑ x, f x * step hq v x := by
  simp only [step,div_mul_eq_mul_div,← mul_div_assoc,Finset.sum_mul,Finset.mul_sum,← sum_div]
  rw [sum_comm,sum_comm (f := fun x w => f x * v (x.trans (cubicStep hq w).toEmbedding))]
  congr 1
  rw [← cubic_reverse hq (fun s => ∑ x, f x * v (x.trans s.toEmbedding))]
  refine sum_congr rfl fun w _ => ?_
  refine Fintype.sum_equiv (post (Fin k) (cubicStep hq w)) _ _ fun x => ?_
  have hh : (post (Fin k) (cubicStep hq w) x).trans (cubicStep hq w)⁻¹.toEmbedding = x := by
    ext j
    exact (cubicStep hq w).symm_apply_apply (x j)
  rw [hh]
  rfl

omit [DecidableEq α] in
theorem iter_adj (n : ℕ) (f v : (Fin k ↪ α) → ℝ) :
    (∑ x, (step hq)^[n] f x * v x) = ∑ x, f x * (step hq)^[n] v x := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',step_adj,ih,Function.iterate_succ_apply]

theorem kernel_split (n : ℕ) (x y : Fin k ↪ α) :
    kernelA hq (n+n) x y = ∑ z, kernelA hq n z y * kernelA hq n z x := by
  unfold kernelA
  rw [Function.iterate_add_apply, ← iter_adj]
  simp [pointA]

theorem kernel_symm (n : ℕ) (x y : Fin k ↪ α) :
    kernelA hq n x y = kernelA hq n y x := by
  have h := iter_adj hq n (pointA y) (pointA x)
  simpa [kernelA,pointA] using h

end MiMC.Envelope
end
