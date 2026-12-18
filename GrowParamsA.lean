import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! # Uniform parameters for the growing lengths

Set the number of exposed slots to the ceiling of i / (1000 log q).
This makes the factor q^(t-1) inexpensive in the row estimate while
retaining exponential decay in i in the column estimate.
-/
open Real
noncomputable section
namespace MiMC.Envelope

namespace GrowA

private lemma size {β δ : ℝ} {q i : ℕ} (hb3 : β < 1/3) (hd4 : δ ≤ 1/4)
    (hqp : 0 < (q:ℝ)) (hl : 1200 ≤ log (q:ℝ)) (hi : (i:ℝ) ≤ 2*(q:ℝ)^β) :
    100*i*i ≤ q ∧ 2*(i:ℝ) ≤ exp ((1-δ)*log q) := by
  let L := log (q:ℝ)
  have hl0 : 0 ≤ L := by unfold L; linarith
  have hi' : (i:ℝ) ≤ 2*exp (L/3) := by
    refine hi.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [Real.rpow_def_of_pos hqp,exp_le_exp]
    change L * β ≤ L / 3
    linarith only [mul_le_mul_of_nonneg_left hb3.le hl0]
  have h400 : 400 ≤ exp (L/3) := by
    unfold L
    linarith [add_one_le_exp (log (q:ℝ)/3)]
  have hh : 100*(i:ℝ)*i ≤ q := calc
    _ ≤ 100*(2*exp (L/3))*(2*exp (L/3)) := by gcongr
    _ = 400*exp (L/3)*exp (L/3) := by ring
    _ ≤ exp (L/3)*exp (L/3)*exp (L/3) := by gcongr
    _ = _ := by
      rw [← exp_add,← exp_add,show L/3+L/3+L/3=L by ring]
      exact exp_log hqp
  refine ⟨by exact_mod_cast hh,?_⟩
  calc
    _ ≤ 4*exp (L/3) := by linarith only [hi']
    _ ≤ exp (L/3)*exp (L/3) := by gcongr; linarith
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      change L/3+L/3 ≤ (1-δ)*L
      linarith [mul_le_mul_of_nonneg_right hd4 hl0]

private lemma cut {q i : ℕ} (hl : 1200 ≤ log (q:ℝ)) (hi : 4 ≤ i) :
    ∃ t : ℕ, 1 ≤ t ∧ 2*t ≤ i ∧
      (i:ℝ) ≤ t * (1000*log q) ∧ ((t-1:ℕ):ℝ)*log q ≤ (i:ℝ)/1000 := by
  have hp : 0 < log (q:ℝ) := by linarith
  have hi' : 4 ≤ (i:ℝ) := by exact_mod_cast hi
  let z := (i:ℝ) / (1000 * log q)
  let t := ⌈z⌉₊
  have hzp : 0 < z := by unfold z; positivity
  have hzt : z ≤ t := Nat.le_ceil z
  have ht : (t:ℝ) < z + 1 := Nat.ceil_lt_add_one hzp.le
  have ht1 : 1 ≤ t := by
    have h : 0 < (t:ℝ) := hzp.trans_le hzt
    exact_mod_cast h
  have hz : z ≤ (i:ℝ)/4 := by
    unfold z
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) i)]
  have hti : 2*(t:ℝ) ≤ i := by linarith
  refine ⟨t,ht1,by exact_mod_cast hti,(div_le_iff₀ (by positivity)).mp hzt,?_⟩
  rw [Nat.cast_sub ht1,Nat.cast_one]
  have hh := (le_div_iff₀ (by positivity : (0:ℝ) < 1000*log q)).mp
    (show (t:ℝ)-1 ≤ z by linarith)
  linarith

private lemma norm_scale {d i : ℝ} (hd : 0 < d) (hi : 0 ≤ i) (hm : 40000/(d/4)^4 ≤ i) :
    40000*i^3 ≤ exp (d*i) := by
  have hh := (div_le_iff₀ (by positivity)).mp hm
  calc
    _ ≤ (d/4*i)^4 := by
      linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ i^3)]
    _ ≤ exp (d/4*i)^4 := by
      exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (d/4*i)]) 4
    _ = _ := by rw [← exp_nat_mul]; push_cast; ring_nf

private lemma allowance {d l : ℝ} {i n C : ℕ} (hd : 0 < d) (hi : 0 < i)
    (hm : 40000/(d/4)^4 ≤ i) (hl : exp (-d/((C:ℝ)+1)) ≤ l)
    (hn : n ≤ C*(2*i)) :
    4*exp (-6*d*i) ≤ (l^n/(20000*(i:ℝ)^3))^2 := by
  have hni : (n:ℝ) ≤ (C:ℝ)*(2*i) := by exact_mod_cast hn
  have hnl : (n:ℝ) ≤ 2*i*((C:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hsurv : exp (-2*d*i) ≤ l^n := calc
    _ ≤ exp ((n:ℝ)*(-d/((C:ℝ)+1))) := by
      rw [exp_le_exp,← mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hnl hd.le]
    _ = exp (-d/((C:ℝ)+1))^n := exp_nat_mul ..
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hl n
  rw [show 4*exp (-6*d*i) = (2*exp (-3*d*i))^2 by
    rw [mul_pow,← exp_nat_mul]; push_cast; ring_nf]
  refine pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity)).mpr ?_) 2
  calc
    _ = exp (-3*d*i) * (40000*(i:ℝ)^3) := by ring
    _ ≤ exp (-3*d*i) * exp (d*i) :=
      mul_le_mul_of_nonneg_left (norm_scale hd (by positivity) hm) (by positivity)
    _ = exp (-2*d*i) := by rw [← exp_add]; ring_nf
    _ ≤ l^n := hsurv

private lemma row {δ : ℝ} {q b t i : ℕ} (hd4 : δ ≤ 1/4) (hqp : 0 < (q:ℝ))
    (hbi : i ≤ 2*b) (htq : ((t-1:ℕ):ℝ) * log q ≤ (i:ℝ)/1000) :
    4*(2/3:ℝ)^b*(q:ℝ)^(t-1)*exp ((1/1000:ℝ)*(2*b)) ≤ 4*exp (-6*(δ/100000)*i) := by
  have hbi' : (i:ℝ) ≤ 2*b := by exact_mod_cast hbi
  have hr : (2/3:ℝ)^b ≤ exp ((b:ℝ)*(-1/3)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-1/3)]) b
  have hq : (q:ℝ)^(t-1) ≤ exp ((i:ℝ)/1000) := by
    have h := Real.exp_le_exp.mpr htq
    rw [exp_nat_mul,exp_log hqp] at h
    exact h
  calc
    _ ≤ 4 * exp ((b:ℝ)*(-1/3)) * exp ((i:ℝ)/1000) * exp ((1/1000:ℝ)*(2*b)) := by
      gcongr
    _ = 4 * exp ((b:ℝ)*(-1/3)+(i:ℝ)/1000+(1/1000:ℝ)*(2*b)) := by
      rw [exp_add,exp_add]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
      linarith [mul_le_mul_of_nonneg_right hd4 (Nat.cast_nonneg (α:=ℝ) i),
        Nat.cast_nonneg (α:=ℝ) i]

private lemma col {δ : ℝ} {q i t : ℕ} (hd : 0 < δ) (hl : 16/δ ≤ log (q:ℝ))
    (hit : (i:ℝ) ≤ t * (1000*log q)) :
    4*(4*exp (-(δ*log q)/2))^t ≤ 4*exp (-6*(δ/100000)*i) := by
  have h4 : 4 ≤ exp (δ*log q/4) := by
    linarith [(div_le_iff₀ hd).mp hl,add_one_le_exp (δ*log q/4)]
  have hbase : 4*exp (-(δ*log q)/2) ≤ exp (-(δ*log q)/4) := calc
    _ ≤ exp (δ*log q/4)*exp (-(δ*log q)/2) := by gcongr
    _ = _ := by rw [← exp_add]; ring_nf
  refine mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) hbase t).trans ?_) (by norm_num)
  rw [← exp_nat_mul, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hit hd.le,
    mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) i)]

end GrowA

/-- A single split makes both prediction errors small, uniformly over all
possible lengths of the auxiliary walk. -/
theorem grow_params {β δ:ℝ} (_hb:0 < β) (hb3:β < 1/3) (hd:0 < δ) (hd4:δ ≤ 1/4) (C m0:ℕ) :
    ∃ a:ℝ, 0 < a ∧ a ≤ 1/2 ∧ ∃ i0 Q : ℕ, ∀ q i : ℕ, Q ≤ q → i0 ≤ i → (i:ℝ) ≤ 2*(q:ℝ)^β →
    ∃ b t : ℕ, ∃ c:ℝ, i=b+t ∧ 1 ≤ t ∧ t ≤ 2*b ∧ m0 ≤ 2*b ∧ 100*i*i ≤ q ∧ 0 < c ∧ c ≤ 1 ∧
    2*(i:ℝ) ≤ q*c^2 ∧ exp ((1-δ)*log q) ≤ q*c^2 ∧ ∀ (l:ℝ), 1-a ≤ l → ∀ n:ℕ, n ≤ C*(2*b) →
    4*(2/3:ℝ)^b * (q:ℝ)^(t-1) * exp ((1/1000:ℝ)*(2*b)) ≤ (l^n/(20000*(i:ℝ)^3))^2 ∧
    4*(4*c)^t ≤ (l^n/(20000*(i:ℝ)^3))^2 := by
  let d := δ/100000
  have hdp : 0 < d := by unfold d; positivity
  let a := min (1/2) (1-exp (-d/((C:ℝ)+1)))
  have ha : 0 < a := lt_min (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by linarith) (by positivity))))
  obtain ⟨m,hm⟩ := exists_nat_ge (40000/(d/4)^4)
  obtain ⟨Q,hQ⟩ := exists_nat_ge (exp (1200+16/δ))
  refine ⟨a,ha,min_le_left _ _,max 4 (max m0 m),Q,?_⟩
  intro q i hq hi hib
  have hqe := hQ.trans (Nat.cast_le.mpr hq)
  have hqp := lt_of_lt_of_le (exp_pos _) hqe
  have hlog := (le_log_iff_exp_le hqp).mpr hqe
  have hl : 1200 ≤ log (q:ℝ) := by linarith [show (0:ℝ) < 16/δ by positivity]
  have hm' := hm.trans (Nat.cast_le.mpr (show m ≤ i by omega))
  obtain ⟨hsize,hcap⟩ := GrowA.size hb3 hd4 hqp hl hib
  obtain ⟨t,ht,hti,hit,htq⟩ := GrowA.cut hl (show 4 ≤ i by omega)
  let b := i-t
  let c := exp (-(δ*log q)/2)
  have he : (q:ℝ)*c^2 = exp ((1-δ)*log q) := by
    unfold c
    rw [←exp_nat_mul,← exp_log hqp] -- replace only the factor outside the exponential
    simp only [log_exp,Nat.cast_ofNat,←exp_add]
    ring_nf
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hd.le (by linarith))) (by norm_num))
  refine ⟨b,t,c,by omega,ht,by omega,by omega,hsize,exp_pos _,hc1,hcap.trans_eq he.symm,he.ge,?_⟩
  intro l hl' n hn
  have hla : exp (-d/((C:ℝ)+1)) ≤ l := by
    have hh : a ≤ 1-exp (-d/((C:ℝ)+1)) := min_le_right _ _
    linarith
  have hfinal := GrowA.allowance hdp (show 0 < i by omega) hm' hla
    (hn.trans (Nat.mul_le_mul_left C (show 2*b ≤ 2*i by omega)))
  exact ⟨(GrowA.row hd4 hqp (show i ≤ 2*b by omega) htq).trans hfinal,
    (GrowA.col hd (by linarith) hit).trans hfinal⟩

end MiMC.Envelope
end
