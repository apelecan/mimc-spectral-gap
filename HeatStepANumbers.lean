import HeatStepABox
import TentACommon

/-! # Auxiliary roots of unity and integer parameters -/
open Finset Equiv Real
open scoped Classical
noncomputable section
namespace MiMC.Envelope.Heat
variable {E : Type} [Field E] {h q : ℕ} {r : ℝ}

theorem orientations {ζ : E} (hz : ζ^2 = -1-ζ) (hn : ζ ≠ 1) :
    (3:E) ≠ 0 ∧ ∃ ω : Fin 3 → E, (∀ i, ω i ^ 3 = 1) ∧ Function.Injective ω ∧
      ∀ i, ω i = 1 ∨ ω i = ζ ∨ ω i = ζ^2 := by
  have hc : ζ^3 = 1 := by
    calc
      _ = ζ^2*ζ := by ring
      _ = -ζ - ζ^2 := by rw [hz]; ring_nf; rw [hz]; ring
      _ = 1 := by rw [hz]; ring
  have he : ζ^2 ≠ 1 := by
    intro h
    rw [pow_succ,h,one_mul] at hc
    exact hn hc
  have hf : ζ^2 ≠ ζ := by
    intro h
    rw [pow_succ,h,←sq] at hc
    exact he hc
  have h3 : (3:E) ≠ 0 := by
    intro h
    apply hn
    apply sub_eq_zero.mp
    apply pow_eq_zero (n:=2)
    calc
      _ = ζ^2 - 3*ζ + ζ + 1 := by ring
      _ = 0 := by rw [hz,h]; ring
  let ω : Fin 3 → E := ![1,ζ,ζ^2]
  refine ⟨h3,ω,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact one_pow _
    · exact hc
    · change (ζ^2)^3 = 1
      rw [← pow_mul,mul_comm,pow_mul,hc,one_pow]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ω,hn,hn.symm,he,he.symm,hf,hf.symm]
  · intro i
    fin_cases i <;> simp [ω]

theorem round_aux (hh : 2 ≤ h) (hr : 0 < r) (hr1 : r ≤ 1/1000)
    (hhq : 1000*(h:ℝ) ≤ r*q) :
    ∃ s L : ℕ, 1 ≤ s ∧ s ≤ q ∧ 192*(h:ℝ) ≤ r*s ∧
      r*s ≤ 256*(h:ℝ) ∧ (s:ℝ) ≤ 256*h/r + 1 ∧
      64*((h*L:ℕ):ℝ) ≤ r*q ∧ r*q ≤ 128*(h:ℝ)*L := by
  let s := ⌈192*(h:ℝ)/r⌉₊
  let L := ⌊r*q/(64*(h:ℝ))⌋₊
  have hh' : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hp : (0:ℝ) < h := by linarith
  have hs : 192*(h:ℝ) ≤ r*s := by
    rw [mul_comm r]
    exact (div_le_iff₀ hr).mp (Nat.le_ceil _)
  have hsp : 1 ≤ s := Nat.pos_of_ne_zero fun h => by rw [h,Nat.cast_zero] at hs; nlinarith
  have hu : (s:ℝ)*r < 192*(h:ℝ)+r := by
    have ht : (s:ℝ) < 192*(h:ℝ)/r + 1 := Nat.ceil_lt_add_one (by positivity)
    simpa only [add_mul,div_mul_cancel₀ _ hr.ne',one_mul] using mul_lt_mul_of_pos_right ht hr
  have hsu : r*s ≤ 256*(h:ℝ) := by linarith
  have hsq : (s:ℝ) ≤ q := le_of_mul_le_mul_left (by linarith) hr
  refine ⟨s,L,hsp,by exact_mod_cast hsq,hs,hsu,?_,?_,?_⟩
  · exact le_add_of_le_of_nonneg ((le_div_iff₀ hr).mpr (by linarith)) zero_le_one
  · have hu' : (L:ℝ) * (64*(h:ℝ)) ≤ r*q :=
      (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
    rw [Nat.cast_mul]
    linarith
  · have hl : r*q < ((L:ℝ)+1)*(64*(h:ℝ)) :=
      (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
    linarith

end MiMC.Envelope.Heat
end
