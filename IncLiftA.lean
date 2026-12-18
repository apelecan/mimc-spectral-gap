import IncBasicA

/-!
# Lifting the cube map to power series

An iteration that gains one correct coefficient per step has a formal fixed
point. For a nonzero centre, lifting the cube map reduces to such an iteration.
-/

open PowerSeries
noncomputable section
namespace MiMC.Envelope.IncA

variable {E : Type} [Field E]

private lemma formal_fixed_point (f : PowerSeries E → PowerSeries E)
    (h : ∀ (n : ℕ) (a b : PowerSeries E), X ^ n ∣ a - b →
      X ^ (n+1) ∣ f a - f b) : ∃ v, f v = v := by
  let u : ℕ → PowerSeries E := fun n => f^[n] 0
  have hu (n : ℕ) : u (n+1) = f (u n) := Function.iterate_succ_apply' f n 0
  have stable (n i : ℕ) : X^n ∣ u (i + n) - u n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, hu, hu]
      exact h n _ _ ih
  let v : PowerSeries E := mk (fun n => coeff n (u (n+1)))
  have approx (n : ℕ) : X ^ n ∣ v - u n := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have hs := X_pow_dvd_iff.mp (stable (i+1) (n-(i+1))) i (by omega)
    rw [Nat.sub_add_cancel (by omega), map_sub, sub_eq_zero] at hs
    rw [map_sub, sub_eq_zero]
    exact (coeff_mk i _).trans hs.symm
  refine ⟨v, ?_⟩
  ext n
  have hs := X_pow_dvd_iff.mp (h n _ _ (approx n)) n (by omega)
  rw [map_sub, sub_eq_zero, ← hu] at hs
  exact hs.trans (coeff_mk n (fun i => coeff i (u (i+1)))).symm

theorem lift_cube (x : E) (hx : x ≠ 0) (h3 : (3:E) ≠ 0) :
    ∃ v : PowerSeries E, constantCoeff v = 1/(3*x^2) ∧
      (C x + X * v)^3 = C (x^3) + X := by
  let d := 1/(3*x^2)
  let f : PowerSeries E → PowerSeries E :=
    fun v => C d * (1 - X * v^2 * (3 * C x + X*v))
  have gain : ∀ (n : ℕ) (a b : PowerSeries E), X ^ n ∣ a - b →
      X ^ (n+1) ∣ f a - f b := by
    intro n a b hab
    have hfactor : f a - f b = X * (a-b) *
        (-C d * (3 * C x * (a+b) + X * (a^2+a*b+b^2))) := by
      dsimp [f]
      ring
    rw [hfactor, pow_succ']
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left X hab) _
  obtain ⟨v,hv⟩ := formal_fixed_point f gain
  have hd : 3 * C x ^ 2 * C d = 1 := by
    have hdE : 3*x^2*d = 1 := by
      unfold d
      field_simp
    simpa using congrArg (C : E →+* PowerSeries E) hdE
  have hv' : 3 * C x ^ 2 * v = 1 - X * v^2 * (3 * C x + X*v) := by
    calc
      _ = 3 * C x ^ 2 * f v := by rw [hv]
      _ = _ := by dsimp [f]; rw [← mul_assoc, hd, one_mul]
  refine ⟨v, ?_, ?_⟩
  · calc
      _ = constantCoeff (f v) := by rw [hv]
      _ = _ := by simp [f,d]
  · rw [map_pow]
    calc
      _ = C x ^ 3 + X * (3*C x^2*v + X*v^2*(3*C x+X*v)) := by ring
      _ = _ := by rw [hv', sub_add_cancel, mul_one]

end MiMC.Envelope.IncA
