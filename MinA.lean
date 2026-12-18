import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # Choosing a strictly decreasing length

Minimize the regularized gap divided by a decreasing weight. Restricting
the search to positive weights produces the comparison at all lengths,
including those outside the search interval.
-/
open Finset
noncomputable section
namespace MiMC.Envelope

namespace EraseA

def w (T : ℝ) (j : ℕ) := 1 - (j:ℝ)/T + 1/(1+(j:ℝ)) - 1/(1+T)

private lemma sign_w {T : ℝ} (hT : 0 < T) (j : ℕ) : 0 < w T j ↔ (j:ℝ) < T := by
  unfold w
  constructor
  · intro hw
    by_contra! hj
    have hh := one_div_le_one_div_of_le (by positivity : 0 < 1+T) (add_le_add_left hj 1)
    linarith [(one_le_div hT).mpr hj]
  · intro hj
    have hh := one_div_le_one_div_of_le (by positivity : 0 < 1+(j:ℝ)) (add_le_add_left hj.le 1)
    linarith [(div_lt_one hT).mpr hj]

private lemma bound_w {T : ℝ} (hT : 0 < T) (j : ℕ) : w T j ≤ 2 := by
  have h1 : 1/(1+(j:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have h2 : 0 ≤ (j:ℝ)/T := by positivity
  have h3 : 0 ≤ 1/(1+T) := by positivity
  unfold w
  linarith only [h1,h2,h3]

private lemma decreasing_w {T : ℝ} (hT : 0 < T) : StrictAnti (w T) := by
  intro i j hij
  have h : (i:ℝ) < j := by exact_mod_cast hij
  have hh := one_div_le_one_div_of_le (by positivity : 0 < 1+(i:ℝ)) (add_le_add_left h.le 1)
  unfold w
  linarith only [hh,div_lt_div_of_pos_right h hT]

end EraseA
open EraseA

theorem min_A (g : ℕ → ℝ) (h0 : g 0 = 1) (hp : ∀ n, 0 ≤ g n) {T a : ℝ} {k : ℕ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hk : 1 ≤ k) (hT : 2*(k:ℝ) ≤ T) (hg : g k < a/16) :
    ∃ i : ℕ, 1 ≤ i ∧ (i:ℝ) < T ∧ g i < a ∧ g i < g (i-1) ∧
      ∀ j : ℕ, 0 < j → (g i+a/16)*w T j ≤ (g j+a/16)*w T i := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hkT : (k:ℝ) < T := by linarith
  have hTp : 0 < T := hk0.trans hkT
  let S := (range ⌈T⌉₊).filter (0 < ·)
  have hs (j : ℕ) : j ∈ S ↔ (j:ℝ) < T ∧ 0 < j := by
    rw [show S = (range ⌈T⌉₊).filter (0 < ·) from rfl,mem_filter,mem_range,Nat.lt_ceil]
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image (fun j => (g j+a/16)/w T j)
    ⟨k,(hs k).mpr ⟨hkT,hk⟩⟩
  obtain ⟨hiT,hip⟩ := (hs i).mp hi
  have hw := (sign_w hTp i).mpr hiT
  have hgi : 0 < g i + a/16 := add_pos_of_nonneg_of_pos (hp i) (by positivity)
  have hc (j : ℕ) (hj : 0 < j) : (g i+a/16)*w T j ≤ (g j+a/16)*w T i := by
    by_cases h : 0 < w T j
    · exact (div_le_div_iff₀ hw h).mp (hmin j ((hs j).mpr ⟨(sign_w hTp j).mp h,hj⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos hgi.le (le_of_not_gt h)).trans
        (mul_nonneg (add_nonneg (hp j) (by positivity)) hw.le)
  have hwk : 1/2 ≤ w T k := by
    have hh := one_div_le_one_div_of_le (by positivity : 0 < 1+(k:ℝ)) (add_le_add_left hkT.le 1)
    have h2 : (k:ℝ)/T ≤ 1/2 := (div_le_iff₀ hTp).mpr (by linarith)
    unfold w
    linarith
  have hia : g i < a := by
    have hh : (g i+a/16)*(1/2) ≤ (g k+a/16)*2 :=
      (mul_le_mul_of_nonneg_left hwk hgi.le).trans ((hc k hk).trans
        (mul_le_mul_of_nonneg_left (bound_w hTp i) (add_nonneg (hp k) (by positivity))))
    linarith
  refine ⟨i,hip,hiT,hia,?_,hc⟩
  by_cases hi1 : i = 1
  · rw [hi1,Nat.sub_self,h0]
    exact hi1 ▸ hia.trans_le ha1
  by_contra! h
  have hh := (hc (i-1) (by omega)).trans
    (mul_le_mul_of_nonneg_right (add_le_add h le_rfl) hw.le)
  exact (mul_lt_mul_of_pos_left (decreasing_w hTp (by omega : i-1 < i)) hgi).not_ge hh

end MiMC.Envelope
end
