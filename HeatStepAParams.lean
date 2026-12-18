import HeatStepANumbers
import TentA

/-! # The support of the auxiliary tent fits the interpolation box -/
open Finset Equiv Real
open scoped Classical
noncomputable section
namespace MiMC.Envelope.Heat
variable {α E : Type} [Field α] [Fintype α] [Field E] [Fintype E] [Algebra α E]
    {h s : ℕ} {r D : ℝ}

def cost (h : ℕ) (r D : ℝ) := 300000000*D/((h:ℝ)*r^2)

theorem choose_aux {ζ : E} (hz : ζ^2 = -1-ζ)
    (hh : 2 ≤ h) (hr : 0 < r) (hr1 : r ≤ 1/1000)
    (hs1 : 1 ≤ s) (hsq : s ≤ Fintype.card α)
    (hs' : r*s ≤ 256*(h:ℝ)) (hs'' : (s:ℝ) ≤ 256*h/r + 1)
    (hD : D = (h:ℝ)^4 ∨ ∃ V : AddSubgroup α, 256 * (h:ℝ)/r + 1 ≤ (Nat.card V:ℝ) ∧
      D = (h:ℝ) * (Nat.card V:ℝ)^2) :
    0 < D ∧ ∃ N : ℕ, HasTent α E ζ h s N ∧ (N:ℝ) ≤ (cost h r D)^h := by
  have hh1 : 1 ≤ h := by omega
  have hp : 0 < (h:ℝ) := by positivity
  rcases hD with rfl|⟨V,hV,rfl⟩
  · refine ⟨by positivity,_,general_tent hz hh1 hs1 hsq,?_⟩
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    unfold cost
    apply (le_div_iff₀ (by positivity)).mpr
    have hsq' := pow_le_pow_left₀ (by positivity) hs' 2
    calc
      _ = 4096 * (h:ℝ)^2 * (r*s)^2 := by ring
      _ ≤ 4096 * (h:ℝ)^2 * (256*h)^2 :=
        mul_le_mul_of_nonneg_left hsq' (by positivity)
      _ ≤ _ := by linarith [show 0 ≤ (h:ℝ)^4 by positivity]
  · have hVs : (s:ℝ) ≤ Fintype.card V := by
      rw [← Nat.card_eq_fintype_card]
      exact hs''.trans hV
    have hVp : (0:ℝ) < Nat.card V := lt_of_lt_of_le (by positivity) hV
    refine ⟨by positivity,_,subgroup_tent hz hh1 V (by exact_mod_cast hVs : s ≤ Fintype.card V),?_⟩
    rw [Nat.cast_pow,← Nat.card_eq_fintype_card,pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    unfold cost
    apply (le_div_iff₀ (by positivity)).mpr
    have h1 : r^2 ≤ 300000000 := by nlinarith
    calc
      _ = ((h:ℝ)*(Nat.card V:ℝ)^2) * r^2 := by ring
      _ ≤ ((h:ℝ)*(Nat.card V:ℝ)^2) * 300000000 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring

theorem box_size {q n m L N : ℕ} (hh : 2 ≤ h) (hq : 0 < q)
    (hr : 0 < r) (hdp : 0 < D) (hL : r*q ≤ 128*(h:ℝ)*L)
    (hsupp : (n:ℝ) < (r^3*q/(10^12*D))^h) (hN : m ≤ N)
    (hsize : (N:ℝ) ≤ (cost h r D)^h) :
    3^h*n*m < L^h := by
  have hh0 : 0 < h := by omega
  have hc : 0 < cost h r D := by unfold cost; positivity
  have hm := (Nat.cast_le.mpr hN).trans hsize
  have ha : 3*(r^3*q/(10^12*D)) * cost h r D ≤ L := by
    unfold cost
    calc
      _ = 900000000 * (r*q) / (10^12*(h:ℝ)) := by field_simp; ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by linarith [show 0 ≤ (h:ℝ)*L by positivity])
  have hn : (3:ℝ)^h*n*m < (L:ℝ)^h := by
    calc
      _ ≤ (3:ℝ)^h*n*(cost h r D)^h := mul_le_mul_of_nonneg_left hm (by positivity)
      _ < (3:ℝ)^h*(r^3*q/(10^12*D))^h*(cost h r D)^h :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsupp (by positivity)) (by positivity)
      _ ≤ _ := by
        rw [← mul_pow,← mul_pow]
        exact pow_le_pow_left₀ (by positivity) ha _
  exact_mod_cast hn

end MiMC.Envelope.Heat
end
