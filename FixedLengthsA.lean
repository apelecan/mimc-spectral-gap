import SupA
import SampleFromHeatA
import GapOneA
import PredictAFixed

/-! # A uniform lower bound at each fixed length

A strict drop of the gap produces a first-occurrence eigenfunction. Its
pointwise bound and the fixed-size prediction test rule out a drop to
an arbitrarily small value. A single field-size threshold suffices to
supply all the bounded sample sizes required at this induction step.
-/

open Finset Equiv Real
noncomputable section
namespace MiMC.Envelope
variable {β ν : ℝ}

private lemma sample_weaken {α : Type} [Field α] [Fintype α] [DecidableEq α]
    {hq : Fintype.card α % 3 = 2} {C m : ℕ} {δ ε : ℝ}
    (hd : 0 ≤ δ) (hs : SampleA hq C δ ε m) : SampleA hq C 0 ε m := by
  obtain ⟨n,hn,h⟩ := hs
  refine ⟨n,hn,?_⟩
  intro M fm dm hm W t ht
  refine (h M hm W t ht).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have hl : 0 ≤ log (Fintype.card α) := log_nonneg
    (by exact_mod_cast (Fintype.card_pos (α:=α)))
  exact min_le_min le_rfl (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hl))

private lemma fixed_window (hb : 0 < β) (N : ℕ) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ m : ℕ, m ≤ N → (m:ℝ) ≤ 4*(q:ℝ)^β := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt (exp (N/β))
  refine ⟨Q,?_⟩
  intro q hq m hm
  have hq' := hQ.trans_le (Nat.cast_le.mpr hq)
  have hp := (exp_pos _).trans hq'
  have h : (N:ℝ)/β ≤ log q :=
    exp_le_exp.mp (by rw [exp_log hp]; exact hq'.le)
  rw [rpow_def_of_pos hp]
  linarith [(div_le_iff₀ hb).mp h,add_one_le_exp (log q*β),
    show (m:ℝ) ≤ N by exact_mod_cast hm, Nat.cast_nonneg (α:=ℝ) N]

theorem fixed_lengths (hb : 0 < β) (hb3 : β < 1/3) (hn : 0 < ν)
    (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ, ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α]
      (hq : Fintype.card α%3=2), RangeA α β ν → Q ≤ Fintype.card α →
        c ≤ g (cubicStep hq) k := by
  induction k with
  | zero =>
    refine ⟨1,zero_lt_one,0,?_⟩
    intro α F n d hq _ _
    rw [g_zero]
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      refine ⟨1,zero_lt_one,0,?_⟩
      intro α F n d hq _ _
      rw [gap_one hq]
    have hi : 2 ≤ k+1 := by omega
    obtain ⟨a,ha,A,hA⟩ := ih
    obtain ⟨ε,he,hp⟩ := PredictA.fixed_gap (k+1) hi
    obtain ⟨δ,hd,_,hsample⟩ := sample_from_heat hb hb3 hn
    obtain ⟨C,m₀,B,hB⟩ := hsample ε he
    obtain ⟨c,hc,Q,hQ⟩ := hp C m₀
    obtain ⟨D,hD⟩ := fixed_window hb Q
    refine ⟨min a (min (1/2) c),lt_min ha (lt_min (by norm_num) hc),A+B+Q+D+10*(k+1),?_⟩
    intro α F n d hq hr hsize
    by_cases hdrop : g (cubicStep hq) (k+1) < g (cubicStep hq) k
    · refine (min_le_right _ _).trans ?_
      by_cases hg : g (cubicStep hq) (k+1) ≤ 1/2
      · have hcard : Fintype.card (Fin (k+1-1) ⊕ Fin 1) = k+1 := by simp
        obtain ⟨f,hf⟩ := slow_exists hq (Fin (k+1-1) ⊕ Fin 1) (by
          rw [hcard,Nat.add_sub_cancel]; exact hdrop)
        have hf' := slow_sup hf (by rw [hcard]; exact hi)
          (by rw [hcard]; omega) (by rw [hcard]; exact hg)
        rw [hcard] at hf'
        refine (min_le_right _ _).trans (hQ α hq f hf hf' (by omega) ?_)
        intro m hm hu
        exact sample_weaken hd.le (hB α hq hr (by omega) m hm
          (hD _ (by omega) m hu))
      exact (min_le_left _ _).trans (le_of_not_ge hg)
    exact (min_le_left _ _).trans ((hA α hq hr (by omega)).trans (le_of_not_gt hdrop))

end MiMC.Envelope
end
