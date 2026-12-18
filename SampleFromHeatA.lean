import HeatIterA
import SlowA
import PosteriorA

/-! # Passing the pointwise estimate to conditional moments -/

open Real
noncomputable section
namespace MiMC.Envelope
namespace Posterior

def cap (δ ε m q : ℝ) : ℝ := min (exp (ε*m)) (exp ((1-δ)*log q))

lemma cap_power {δ ε q : ℝ} {K m : ℕ} (hd : 0 < δ)
    (he : 0 < ε) (hq : 1 ≤ q) (hK : 2 ≤ K) (hKd : 4 ≤ (K:ℝ)*δ) :
    (cap δ (ε/(4*K)) (K*m) q)^(K*m) ≤
      (cap (δ/2) (ε/2) m q)^(K*m-m) := by
  have hm : m ≤ K*m := by nlinarith
  have hh : 2*m ≤ K*m := Nat.mul_le_mul_right m hK
  have hh' : 2*(m:ℝ) ≤ (K:ℝ)*m := by exact_mod_cast hh
  have hKm : 4*(m:ℝ) ≤ (K:ℝ)*δ*m := mul_le_mul_of_nonneg_right hKd (by positivity)
  have hKpos : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hlog := log_nonneg hq
  unfold cap
  rw [min_def (exp (ε/2*m)) _]
  split
  · refine le_trans (pow_le_pow_left₀ (lt_min (exp_pos _) (exp_pos _)).le
      (min_le_left _ _) _) ?_
    rw [← exp_nat_mul, ← exp_nat_mul, exp_le_exp, Nat.cast_sub hm, Nat.cast_mul,
      show ε/(4*K)*((K:ℝ)*m) = ε*m/4 by field_simp]
    linarith only [mul_le_mul_of_nonneg_right hh' (show 0 ≤ ε * (m:ℝ) by positivity)]
  · refine le_trans (pow_le_pow_left₀ (lt_min (exp_pos _) (exp_pos _)).le
      (min_le_right _ _) _) ?_
    rw [← exp_nat_mul, ← exp_nat_mul, exp_le_exp, Nat.cast_sub hm, Nat.cast_mul,
      ← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hlog
    linarith only [hKm,mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) m),
      Nat.cast_nonneg (α:=ℝ) m]

lemma cap_parameters {δ β ε : ℝ} {K : ℕ} (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hb : β < 1/3) (he : 0 < ε) (hK : 2 ≤ K) :
    ∃ Q m₀ : ℕ, ∀ q m : ℕ, Q ≤ q → m₀ ≤ m → (m:ℝ) ≤ 4*(q:ℝ)^β →
      1 ≤ m ∧ 1 ≤ cap (δ/2) (ε/2) m q ∧
      2*((K*m:ℕ):ℝ) ≤ cap (δ/2) (ε/2) m q ∧
      8*cap (δ/2) (ε/2) m q ≤ cap (δ/4) ε m q := by
  have hK2 : 2 ≤ (K:ℝ) := by exact_mod_cast hK
  have hKpos : (0:ℝ) < K := by linarith
  obtain ⟨Q,hQ⟩ := exists_nat_gt (exp (8*(K:ℝ)/(δ/4)))
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt (2+32*(K:ℝ)/ε^2)
  refine ⟨Q,m₀,?_⟩
  intro q m hq hm hm'
  have hq' := hQ.le.trans (Nat.cast_le.mpr hq)
  have hq1 : 1 ≤ (q:ℝ) := (one_le_exp (by positivity)).trans hq'
  have hlog := log_nonneg hq1
  have hqt : 8*(K:ℝ) ≤ exp (δ/4*log q) := by
    have hx : 8*(K:ℝ)/(δ/4) ≤ log q :=
      exp_le_exp.mp (by rw [exp_log (by linarith)]; exact hq')
    linarith [(div_le_iff₀ (by positivity)).mp hx, add_one_le_exp (δ/4*log q)]
  have hm'' := hm₀.trans_le (Nat.cast_le.mpr hm)
  have hm2 : 2 ≤ (m:ℝ) := by linarith [show 0 ≤ 32*(K:ℝ)/ε^2 by positivity]
  have hmpos : 0 < (m:ℝ) := by linarith
  have hmt : 2*((K*m:ℕ):ℝ) ≤ exp (ε/2*m) := by
    have h1 : 32*(K:ℝ) ≤ m*ε^2 := (div_le_iff₀ (by positivity)).mp (by linarith)
    have h2 : ε*m/4 ≤ exp (ε*m/4) := by linarith [add_one_le_exp (ε*m/4)]
    refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) h2 2).trans_eq ?_)
    · rw [Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_right h1 hmpos.le]
    · rw [sq,← exp_add]
      congr 1
      ring
  have hm8 : 8 ≤ exp (ε/2*m) := by
    rw [Nat.cast_mul] at hmt
    nlinarith
  have hqmt : 2*((K*m:ℕ):ℝ) ≤ exp ((1-δ/2)*log q) := by
    rw [Nat.cast_mul]
    rw [rpow_def_of_pos (by linarith) β] at hm'
    calc
      _ ≤ 8*K*exp (log q*β) := by linarith only [mul_le_mul_of_nonneg_left hm' hKpos.le]
      _ ≤ exp (δ/4*log q)*exp (log q*β) :=
        mul_le_mul_of_nonneg_right hqt (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add,exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_right hb.le hlog, mul_le_mul_of_nonneg_right hd' hlog,hlog]
  refine ⟨Nat.cast_pos.mp hmpos,
    le_min (by linarith) (one_le_exp (mul_nonneg (by linarith) hlog)),
    le_min hmt hqmt, le_min ?_ ?_⟩
  · refine le_trans (mul_le_mul hm8 (min_le_left _ _) (le_min (exp_pos _).le (exp_pos _).le)
      (exp_pos _).le) ?_
    rw [← exp_add, show ε/2 * (m:ℝ) + ε/2*m = ε*m by ring]
  · refine le_trans (mul_le_mul (show 8 ≤ exp (δ/4*log q) by linarith)
      (min_le_right _ _) (le_min (exp_pos _).le (exp_pos _).le) (exp_pos _).le) ?_
    rw [← exp_add]
    apply le_of_eq
    congr 1
    ring

end Posterior

open Posterior in
theorem sample_from_heat_aux {β ν : ℝ} (hb3 : β < 1/3)
    (heat : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧
      ∀ η A : ℝ, 0 < η → 1 ≤ A → ∃ C Q m₀ : ℕ,
      ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α % 3 = 2),
      RangeA α β ν → Q ≤ Fintype.card α →
      ∀ h : ℕ, m₀ ≤ h → (h:ℝ) ≤ A*(Fintype.card α:ℝ)^β →
      ∃ n : ℕ, n ≤ C*h ∧ ∀ x y : Fin h ↪ α,
      kernelA hq n x y ≤ (cap δ η h (Fintype.card α) / Fintype.card α)^h) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ C m₀ Q : ℕ,
      ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α % 3 = 2),
      RangeA α β ν → Q ≤ Fintype.card α →
      ∀ m : ℕ, m₀ ≤ m → (m:ℝ) ≤ 4*(Fintype.card α:ℝ)^β → SampleA hq C δ ε m := by
  obtain ⟨δ,hd,hd4,heat'⟩ := heat
  obtain ⟨K,hK⟩ := exists_nat_gt (2 + 4/δ)
  have hK2 : 2 ≤ (K:ℝ) := by linarith [show 0 < 4/δ by positivity]
  have hK2n : 2 ≤ K := by exact_mod_cast hK2
  have hK0 : 0 < (K:ℝ) := by linarith
  have hKd : 4 ≤ (K:ℝ)*δ := (div_le_iff₀ hd).mp (by linarith)
  refine ⟨δ/4,by positivity,by linarith,?_⟩
  intro ε he
  obtain ⟨C,Q,m₀,hh⟩ := heat' (ε/(4*K)) (4*K) (by positivity) (by linarith)
  obtain ⟨Q',m₀',hp⟩ := cap_parameters hd hd4 hb3 he hK2n
  refine ⟨C*K, max m₀ m₀', max Q Q', ?_⟩
  intro α _ _ _ hq hr hQ m hm hbound
  have hq1 : 1 ≤ (Fintype.card α:ℝ) := by exact_mod_cast Fintype.card_pos (α:=α)
  obtain ⟨hm1,hL,hHL,hL8⟩ := hp _ m (le_of_max_le_right hQ) (le_of_max_le_right hm) hbound
  have hH : 2*m ≤ K*m := Nat.mul_le_mul_right m hK2n
  have hhH : (↑(K*m):ℝ) ≤ 4*K*(Fintype.card α:ℝ)^β := by
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left hbound hK0.le]
  obtain ⟨n,hn,hk⟩ := hh α hq hr (le_of_max_le_left hQ) (K*m)
    ((le_of_max_le_left hm).trans (by omega)) hhH
  refine ⟨n,by rw [mul_assoc]; exact hn,?_⟩
  intro M _ _ hM W t ht
  have hR : 1 ≤ cap δ (ε/(4*K)) (K*m) (Fintype.card α) :=
    le_min (one_le_exp (by positivity)) (one_le_exp (mul_nonneg (by linarith) (log_nonneg hq1)))
  simp only [Nat.cast_mul] at hk
  have hRL := cap_power (m:=m) hd he hq1 hK2n hKd
  refine (posteriorA hq hm1 hH hL hHL hR hRL hk M hM W t ht).trans ?_
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (zero_le_one.trans hL)) hL8 t


theorem sample_from_heat {β ν:ℝ} (hb : 0 < β) (hb3 : β < 1/3) (hn : 0 < ν) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ C m₀ Q : ℕ,
      ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α % 3 = 2),
      RangeA α β ν → Q ≤ Fintype.card α →
      ∀ m : ℕ, m₀ ≤ m → (m:ℝ) ≤ 4*(Fintype.card α:ℝ)^β → SampleA hq C δ ε m :=
  sample_from_heat_aux hb3 (heat_iter hb hb3 hn)

end MiMC.Envelope
