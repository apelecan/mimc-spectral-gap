import HeatStepA
import HeatParamsA
import InitialA
import KernelA

/-!
# Iterating the heat estimate
The first two steps per coordinate leave at most an exponential excess over
q⁻ʰ. Above the chosen target, each further step removes a fixed amount
from the logarithm of that excess. Below it, energy cannot increase.
-/
open Real Finset
noncomputable section
namespace MiMC.Envelope
namespace HeatIter

private lemma threshold {q r D M : ℝ} {h : ℕ} (hh : 2 ≤ h)
    (hq : 0 < q) (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 < D)
    (hcap : 10^12*D/r^4 ≤ M) :
    1/(r*(r^3*q/(10^12*D))^h) ≤ (M/q)^h := by
  calc
    _ ≤ 1/(r^h*(r^3*q/(10^12*D))^h) := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hr.le hr1 (by omega)) (by positivity)
    _ = (10^12*D/r^4/q)^h := by
      rw [← mul_pow,← one_pow h,← div_pow]
      congr 1
      field_simp
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hcap hq.le) _

private lemma contraction (t : ℝ) : √(exp (-t)/1000) ≤ exp (-t/2) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq_sqrt (by positivity),sq,← exp_add,show -t/2 + -t/2 = -t by ring]
  exact div_le_self (exp_pos _).le (by norm_num)

private lemma iterate_energy {h c : ℕ} {γ L q M : ℝ}
    (hc : 40 ≤ (c:ℝ)*γ) (hL : 0 ≤ L) (hq : 0 < q) (hM : 1 ≤ M)
    (b : ℕ → ℝ)
    (h0 : b 0 ≤ exp (20*h*L)/q^h)
    (hmono : ∀ n, b (n+1) ≤ b n)
    (hdrop : ∀ n, (M/q)^h < b n → b (n+1) ≤ exp (-(γ*L)/2) * b n) :
    b (c*h) ≤ (M/q)^h := by
  have H (n : ℕ) : b n ≤ (M/q)^h ∨ b n ≤ exp ((20*h - (n:ℝ)*γ/2)*L)/q^h := by
    induction n with
    | zero => right; simpa using h0
    | succ n ih =>
      rcases le_or_gt (b n) ((M/q)^h) with h1|h1
      · exact Or.inl ((hmono n).trans h1)
      right
      refine (hdrop n h1).trans ((mul_le_mul_of_nonneg_left (ih.resolve_left h1.not_ge)
        (exp_pos _).le).trans_eq ?_)
      rw [← mul_div_assoc,← exp_add]
      push_cast
      congr 2
      ring
  rcases H (c*h) with h1|h1
  · exact h1
  refine h1.trans ?_
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (exp_le_one_iff.mpr ?_) (one_le_pow₀ hM)
  apply mul_nonpos_of_nonpos_of_nonneg _ hL
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg h : (0:ℝ) ≤ h)]

variable {α : Type} [Field α] [Fintype α] [DecidableEq α] {h : ℕ}

private lemma col_mass (hq : Fintype.card α % 3 = 2) (n : ℕ) (y : Fin h ↪ α) :
    ∑ x, kernelA hq n x y = 1 := by
  rw [← kernel_mass hq n y]
  exact sum_congr rfl (fun x _ => kernel_symm hq n x y)

private lemma initial_energy (hq : Fintype.card α % 3 = 2) (hh : 2 ≤ h)
    (hu : 10*h ≤ Fintype.card α) (y : Fin h ↪ α) :
    (∑ x, kernelA hq (2*h) x y ^ 2) ≤
      exp (20*h*min (h:ℝ) (log (Fintype.card α))) / (Fintype.card α:ℝ)^h := by
  let q := (Fintype.card α:ℝ)
  have hq1 : 1 ≤ q := by unfold q; exact_mod_cast (show 1 ≤ Fintype.card α by omega)
  have hqp : 0 < q := by positivity
  let M := exp (20*h*min (h:ℝ) (log q)) / q^h
  have hx (x : Fin h ↪ α) : kernelA hq (2*h) x y ≤ M := by
    unfold M
    rcases le_total (h:ℝ) (log q) with h1|h1
    · rw [min_eq_left h1,show 20*(h:ℝ)*h = 20*h^2 by ring]
      exact initialA hq hh hu _ _
    rw [min_eq_right h1]
    refine (single_le_sum (f := fun z => kernelA hq (2*h) z y)
      (fun _ _ => kernel_nonneg _ _ _ _) (mem_univ x)).trans ?_
    rw [col_mass,le_div_iff₀ (by positivity),one_mul]
    calc
      _ = exp (h * log q) := by rw [exp_nat_mul,exp_log hqp]
      _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (log_nonneg hq1))
  calc
    _ ≤ ∑ x, M * kernelA hq (2*h) x y := sum_le_sum fun x _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hx x) (kernel_nonneg _ _ _ _)
    _ = M := by rw [← mul_sum,col_mass,mul_one]

private lemma pointwise_of_energy (hq : Fintype.card α % 3 = 2) {n : ℕ} {B : ℝ}
    (he : ∀ y : Fin h ↪ α, (∑ x, kernelA hq n x y ^ 2) ≤ B)
    (x y : Fin h ↪ α) : kernelA hq (n+n) x y ≤ B := by
  rw [kernel_split]
  have hu : 0 ≤ ∑ z, (kernelA hq n z y - kernelA hq n z x) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum] at hu
  linarith only [hu,he x,he y]

end HeatIter

open HeatIter

theorem heat_iter
    {β ν : ℝ} (hb : 0 < β) (hb3 : β < 1/3) (hn : 0 < ν) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧
    ∀ η A : ℝ, 0 < η → 1 ≤ A → ∃ C Q m₀ : ℕ,
    ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α % 3 = 2),
    RangeA α β ν → Q ≤ Fintype.card α →
    ∀ h : ℕ, m₀ ≤ h → (h:ℝ) ≤ A*(Fintype.card α:ℝ)^β →
    ∃ n : ℕ, n ≤ C*h ∧ ∀ x y : Fin h ↪ α, kernelA hq n x y ≤
      (min (exp (η*h)) (exp ((1-δ)*log (Fintype.card α))) / Fintype.card α)^h := by
  obtain ⟨δ,hd,hd4,hchoice⟩ := heat_params hb hb3 hn
  refine ⟨δ,hd,hd4,?_⟩
  intro η A he hA
  obtain ⟨γ,hg,Q,m,H⟩ := hchoice η A he hA
  obtain ⟨c,hc⟩ := exists_nat_ge (40/γ)
  have hc' := (div_le_iff₀ hg).mp hc
  refine ⟨2*(2+c),Q,max m 2,?_⟩
  intro α _ _ _ hq hrange hQ h hm hbound
  have hh := (max_le_iff.mp hm).2
  obtain ⟨D,hdp,hdcase,hsize,hcap⟩ := H α hrange hQ h (max_le_iff.mp hm).1 hbound
  let q := (Fintype.card α : ℝ)
  let L := min (h:ℝ) (log q)
  let r := exp (-(γ*L))/1000
  let M := min (exp (η*h)) (exp ((1-δ)*log q))
  have hq1 : 1 ≤ q := by unfold q; exact_mod_cast (show 1 ≤ Fintype.card α by omega)
  have hqp : 0 < q := by positivity
  have hl := log_nonneg hq1
  have hL : 0 ≤ L := le_min (by positivity) hl
  have hM : 1 ≤ M := le_min (one_le_exp (by positivity))
    (one_le_exp (mul_nonneg (by linarith) hl))
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1/1000 :=
    div_le_div_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hg.le hL)))
      (by norm_num)
  have hr2 : r ≤ 1 := by linarith
  have hu : 10*h ≤ Fintype.card α := by
    change 1000*(h:ℝ) ≤ r*q at hsize
    have hqh : 10*(h:ℝ) ≤ q := by linarith only [hsize,mul_le_of_le_one_left hqp.le hr2,
      (Nat.cast_nonneg h : (0:ℝ) ≤ h)]
    unfold q at hqh
    exact_mod_cast hqh
  have ht := threshold hh hqp hr hr2 hdp hcap
  let t := 2*h + c*h
  refine ⟨t+t,by unfold t; exact le_of_eq (by ring),pointwise_of_energy hq ?_⟩
  intro y
  let v := fun (n : ℕ) (x : Fin h ↪ α) => kernelA hq (2*h+n) x y
  have vsucc (n : ℕ) : v (n+1) = step hq (v n) := by
    funext x
    unfold v
    rw [← Nat.add_assoc,kernel_next]
  refine iterate_energy (h:=h) hc' hL hqp hM (fun n => ∑ x, v n x ^ 2)
    (initial_energy hq hh hu y) ?_ ?_
  · intro n
    change (∑ x, v (n+1) x ^ 2) ≤ ∑ x, v n x ^ 2
    rw [vsucc]
    exact Heat.step_energy hq (v n)
  · intro n hb'
    change (∑ x, v (n+1) x ^ 2) ≤ exp (-(γ*L)/2) * ∑ x, v n x ^ 2
    rw [vsucc]
    refine (heat_step hq hh hr hr1 hsize hdcase (v n)
      (fun x => kernel_nonneg hq (2*h+n) x y) (col_mass hq (2*h+n) y) (ht.trans_lt hb')).trans ?_
    exact mul_le_mul_of_nonneg_right (contraction (γ*L)) (sum_nonneg fun _ _ => sq_nonneg _)

end MiMC.Envelope
end
