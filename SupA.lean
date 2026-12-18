import SlowA
import KernelA
import InitialA

/-! # A pointwise bound for a slow eigenfunction

After two steps per coordinate the heat kernel has a usable pointwise
bound. The eigenfunction identity allows us to transfer this bound back
to the starting point, at cost at most two per step.
-/

open Equiv Real Finset
noncomputable section
namespace MiMC.Envelope
variable {α I : Type} [Field α] [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]
    {hq : Fintype.card α % 3 = 2} {f : (I → α) → ℝ}

private lemma sup_kernel_apply {k : ℕ} (hq : Fintype.card α % 3 = 2)
    (n : ℕ) (x : Fin k ↪ α) (F : (Fin k ↪ α) → ℝ) :
    (∑ w, F (x.trans (walkPerm hq n w).toEmbedding)) / Fintype.card (Fin n → KeyA α) =
      ∑ y, kernelA hq n x y * F y := by
  let a := fun w => x.trans (walkPerm hq n w).toEmbedding
  rw [← sum_fiberwise univ a, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [kernel_count,div_mul_eq_mul_div]
  congr 1
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun w hw => congrArg F (mem_filter.mp hw).2

private lemma sup_bound_kernel {k : ℕ} (hq : Fintype.card α % 3 = 2)
    (n : ℕ) (x : Fin k ↪ α) (F : (Fin k ↪ α) → ℝ) {M N : ℝ}
    (hF : (∑ y, F y^2) ≤ N) (hM : 0 < M) (hN : 0 < N)
    (hker : ∀ y, kernelA hq n x y ≤ M / N) :
    |∑ y, kernelA hq n x y * F y| ≤ M + 1 := by
  calc
    _ ≤ ∑ y, |kernelA hq n x y * F y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, (M/N * F y^2 + kernelA hq n x y) := by
      refine sum_le_sum fun y _ => ?_
      have hk := kernel_nonneg hq n x y
      rw [abs_mul,abs_of_nonneg hk]
      have h : |F y| ≤ F y^2 + 1 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (F y + 1),sq_nonneg (F y - 1)]
      exact (mul_le_mul_of_nonneg_left h hk).trans (by
        rw [mul_add,mul_one]
        exact add_le_add (mul_le_mul_of_nonneg_right (hker y) (sq_nonneg _)) le_rfl)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,kernel_mass]
      exact add_le_add ((mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ M/N)).trans_eq
        (div_mul_cancel₀ _ hN.ne')) le_rfl

private lemma sup_solve {k : ℕ} (hi : 2 ≤ k) {a v : ℝ} (ha : 1/2 ≤ a)
    (h : |a^(2*k) * v| ≤ exp (20*(k:ℝ)^2)+1) :
    |v| ≤ exp (50*(k:ℝ)^2) := by
  have hv : 0 < a := by linarith
  rw [abs_mul,abs_of_pos (by positivity : 0 < a^(2*k))] at h
  have h1 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h2 : 1 ≤ exp (20*(k:ℝ)^2) := one_le_exp (by positivity)
  have hk : 2 ≤ (k:ℝ) := by exact_mod_cast hi
  have ha' : 1 ≤ (2*a)^(2*k) := one_le_pow₀ (by linarith)
  calc
    _ ≤ (2*a)^(2*k) * |v| := le_mul_of_one_le_left (abs_nonneg _) ha'
    _ = 2^(2*k) * (a^(2*k)*|v|) := by rw [mul_pow,mul_assoc]
    _ ≤ exp 1^(2*k) * (exp 1 * exp (20*(k:ℝ)^2)) := by
      refine mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 _) (h.trans ?_) (by positivity)
        (by positivity)
      exact (show exp (20*(k:ℝ)^2)+1 ≤ 2 * exp (20*(k:ℝ)^2) by linarith).trans
        (mul_le_mul_of_nonneg_right h1 (exp_pos _).le)
    _ ≤ _ := by
      rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
      push_cast
      nlinarith

local notation "i" => Fintype.card I

theorem slow_sup_of_kernel (hf : SlowA hq f) (hi : 2 ≤ i)
    (hg : g (cubicStep hq) i ≤ 1/2)
    (hker : ∀ x y : Fin i ↪ α, kernelA hq (2*i) x y ≤
      exp (20*(i:ℝ)^2) / (Fintype.card α:ℝ)^i) (x : I → α) :
    |f x| ≤ exp (50*(i:ℝ)^2) := by
  by_cases hx : Function.Injective x
  · let e := Fintype.equivFin I
    let u : Fin i ↪ α := ⟨x ∘ e.symm,hx.comp e.symm.injective⟩
    let a : (Fin i ↪ α) → (I → α) := fun y => y ∘ e
    have ha : Function.Injective a := by
      intro y z h
      ext j
      simpa only [a,Function.comp_apply,e.apply_symm_apply] using congrFun h (e.symm j)
    have hn : (∑ y : Fin i ↪ α, (f (a y))^2) ≤ (Fintype.card α:ℝ)^i := by
      rw [← sum_image (f:=fun y => f y^2) ha.injOn,← hf.norm]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    have hq0 := Fintype.card_pos (α:=α)
    have hu := sup_bound_kernel hq (2*i) u (fun y => f (a y)) hn
      (exp_pos (20*(i:ℝ)^2)) (by positivity) (hker u)
    rw [← sup_kernel_apply] at hu
    have he (w : Fin (2*i) → KeyA α) :
        a (u.trans (walkPerm hq (2*i) w).toEmbedding) = walkPerm hq (2*i) w ∘ x := by
      funext j
      change walkPerm hq (2*i) w (x (e.symm (e j))) = _
      rw [e.symm_apply_apply]
      rfl
    simp_rw [he] at hu
    rw [hf.eigen] at hu
    exact sup_solve hi (by linarith : 1/2 ≤ 1 - g (cubicStep hq) i) hu
  rw [hf.coll x hx,abs_zero]
  exact (exp_pos _).le

theorem slow_sup (hf : SlowA hq f) (hi : 2 ≤ i) (hs : 10*i ≤ Fintype.card α)
    (hg : g (cubicStep hq) i ≤ 1/2) (x : I → α) :
    |f x| ≤ exp (50*(i:ℝ)^2) :=
  slow_sup_of_kernel hf hi hg (initialA hq hi hs) x

end MiMC.Envelope
end
