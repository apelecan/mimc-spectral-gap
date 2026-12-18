import PredictAFixedGap

/-! # Choosing a bounded number of probes

At a fixed tuple length the pointwise bound fixes a separation probability
`d`. Use enough independent probes to make the expected proportion of
unseparated pairs less than one eighth of the reciprocal sample bound.
-/

open Real Finset
noncomputable section
namespace MiMC.Envelope.PredictA

private lemma probe_decay {d : ℝ} {l : ℕ} (hd : d ≤ 1) (hl : 16 ≤ d*l) :
    exp (d*l/2) * (1-d)^l ≤ 1/8 := by
  have h : 1-d ≤ exp (-d) := by linarith [add_one_le_exp (-d)]
  calc
    _ ≤ exp (d*l/2) * exp (-d)^l :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h l) (exp_pos _).le
    _ = exp (-(d*l/2)) := by rw [← exp_nat_mul,← exp_add]; congr 1; ring
    _ ≤ _ := by
      rw [exp_neg,← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [add_one_le_exp (d*l/2)]

private lemma probe_params {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) {b : ℕ} (hb : 0 < b)
    (m₀ : ℕ) :
    ∃ l : ℕ, 0 < l ∧ m₀ ≤ l*b ∧
      exp (d/(2*b)*((l*b:ℕ):ℝ)) * (1-d)^l ≤ 1/8 := by
  obtain ⟨l,hl⟩ := exists_nat_gt (16/d + m₀)
  have ht : (m₀:ℝ) < l := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hl
  have hml : m₀ < l := by exact_mod_cast ht
  have hl' : 16 ≤ d*l := by
    rw [mul_comm d]
    exact (div_le_iff₀ hd).mp (by linarith [Nat.cast_nonneg (α:=ℝ) m₀])
  refine ⟨l,by omega,hml.le.trans (Nat.le_mul_of_pos_right _ hb),?_⟩
  rw [Nat.cast_mul,show d/(2*(b:ℝ))*(l*b) = d*l/2 by field_simp]
  exact probe_decay hd1 hl'

open Fixed

theorem fixed_gap (i : ℕ) (hi : 2 ≤ i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C m₀ : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ,
    ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α % 3 = 2)
      (f : ((Fin (i-1) ⊕ Fin 1) → α) → ℝ), SlowA hq f →
      (∀ x, |f x| ≤ exp (50*(i:ℝ)^2)) → Q ≤ Fintype.card α →
      (∀ m, m₀ ≤ m → m ≤ Q → SampleA hq C 0 ε m) → c ≤ g (cubicStep hq) i := by
  let b := i-1
  let K := exp (50*(i:ℝ)^2)
  let d := 1/(4*K^2)
  let ε := d/(2*b)
  have hb : 0 < b := by unfold b; omega
  have hK1 : 1 ≤ K := one_le_exp (by positivity)
  have hK := zero_lt_one.trans_le hK1
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := by
    unfold d
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  refine ⟨ε,by unfold ε; positivity,?_⟩
  intro C m₀
  obtain ⟨l,hl,hm₀,hsmall⟩ := probe_params hd hd1 hb m₀
  let m := l*b
  let R := exp (ε*m)
  obtain ⟨Q,hQ⟩ := exists_nat_gt ((m:ℝ) + 8*R)
  have hr : 0 < R := exp_pos _
  have hm : (m:ℝ) ≤ Q := by linarith
  have hmq : m ≤ Q := by exact_mod_cast hm
  refine ⟨1/(16*l*((C*m:ℕ)+1:ℝ)),by positivity,Q,?_⟩
  intro α F nα dα hq f hf hsup hqQ hs
  obtain ⟨n,hn,hn'⟩ := hs m hm₀ hmq
  have hsize : Fintype.card (Fin l × Fin b) = m := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have hs' (W : Fin l × Fin b → α) : postMean (walkPerm hq n) W
      (fun a b => (agree (walkPerm hq n) a b:ℝ)) ≤ R := by
    have hpos : 1 ≤ m := Nat.mul_pos hl hb
    have hh := hn' (Fin l × Fin b) hsize W 1 hpos
    simp only [pow_one] at hh
    exact hh.trans (min_le_left _ _)
  have hR : 8*R ≤ (Fintype.card α:ℝ) :=
    le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) m] : 8*R ≤ (Q:ℝ)) (Nat.cast_le.mpr hqQ)
  have hout := score_gap (B:=Fin b) hf hK hsup (sub_nonneg.mpr hd1) n l hr.le hs' hR hsmall
  have hcard : Fintype.card (Tuple (Fin b)) = i := by
    simp only [Tuple,Fintype.card_sum,Fintype.card_fin]
    unfold b
    omega
  unfold gap at hout
  rw [hcard] at hout
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm (g _ _)]
  refine hout.trans (mul_le_mul_of_nonneg_right ?_ (g_nonneg _ _))
  exact mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)

end MiMC.Envelope.PredictA
end
