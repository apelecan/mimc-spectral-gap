import ParamA
open Real
noncomputable section
namespace MiMC.Envelope
namespace HeatParam

private lemma choose_delta {β ν : ℝ} (hn : 0 < ν) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/16 ∧ 8*δ ≤ ν ∧ (β < 1/4 → 4*β ≤ 1-8*δ) := by
  by_cases hb : β < 1/4
  · let δ := min (min (1/16) (ν/8)) ((1-4*β)/8)
    have hd : 0 < δ := lt_min (lt_min (by norm_num) (by positivity)) (by linarith)
    obtain ⟨h,hb'⟩ := le_min_iff.mp (le_refl δ)
    obtain ⟨h1,h2⟩ := le_min_iff.mp h
    exact ⟨δ,hd,h1,by linarith,fun _ => by linarith⟩
  let δ := min (1/16) (ν/8)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨h1,h2⟩ := le_min_iff.mp (le_refl δ)
  exact ⟨δ,hd,h1,by linarith,fun h => (hb h).elim⟩

private lemma thresholds {δ η A : ℝ} (hd : 0 < δ) (he : 0 < η) (_ha : 1 ≤ A) :
    ∃ Q m : ℕ, (∀ q : ℕ, Q ≤ q → 1 ≤ (q:ℝ) ∧ 10^24*A^4 ≤ exp (δ*log q)) ∧
      (∀ h : ℕ, m ≤ h → 1 ≤ (h:ℝ) ∧ 10^24*(h:ℝ)^4 ≤ exp (η*h/2)) := by
  obtain ⟨Q,hQ⟩ := exists_nat_ge (exp (10^24*A^4/δ))
  obtain ⟨m,hm⟩ := exists_nat_ge (1000000*(16/η)^2)
  refine ⟨max 1 Q,max 1 m,?_,?_⟩
  · intro q hq
    have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast (max_le_iff.mp hq).1
    have hp : 0 < (q:ℝ) := by linarith
    have hx := hQ.trans (Nat.cast_le.mpr (max_le_iff.mp hq).2)
    rw [← exp_log hp] at hx
    have hx' := (div_le_iff₀ hd).mp (exp_le_exp.mp hx)
    exact ⟨h1,by linarith only [hx',add_one_le_exp (δ*log q)]⟩
  intro h hh
  have h1 : 1 ≤ (h:ℝ) := by exact_mod_cast (max_le_iff.mp hh).1
  have hp : 0 < (h:ℝ) := by linarith
  have hx := hm.trans (Nat.cast_le.mpr (max_le_iff.mp hh).2)
  have ht : 1000000*(h:ℝ) ≤ (η*h/16)^2 := by
    field_simp at hx ⊢
    linarith only [hx]
  refine ⟨h1,?_⟩
  calc
    _ = (1000000*(h:ℝ))^4 := by ring
    _ ≤ ((η*h/16)^2)^4 := pow_le_pow_left₀ (by positivity) ht _
    _ = (η*h/16)^8 := by ring
    _ ≤ (exp (η*h/16))^8 := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (η*h/16)]) _
    _ = _ := by rw [← exp_nat_mul]; push_cast; ring_nf

private lemma shift_size {q β δ A u : ℝ} {h : ℕ}
    (hq : 1 ≤ q) (ha : 1 ≤ A) (hqa : 10^24*A^4 ≤ exp (δ*log q))
    (hb : (h:ℝ) ≤ A*q^β) (hu : u ≤ δ*log q) :
    1000000*(h:ℝ)*exp u ≤ exp ((β+2*δ)*log q) := by
  have hp : 0 < q := by linarith
  have h4 : A ≤ A^4 := by simpa using pow_le_pow_right₀ ha (show 1 ≤ 4 by decide)
  have hx : 1000000*A ≤ exp (δ*log q) := by linarith only [hqa,h4,ha]
  calc
    _ ≤ 1000000*(A*q^β)*exp u := by gcongr
    _ = (1000000*A)*exp (log q*β)*exp u := by rw [rpow_def_of_pos hp]; ring
    _ ≤ exp (δ*log q)*exp (log q*β)*exp (δ*log q) := by gcongr
    _ = _ := by rw [← exp_add,← exp_add]; ring_nf

private lemma cap {q δ η u A D : ℝ} {h : ℕ} (hq : 1 ≤ q) (hd : 0 < δ)
    (_hh : 1 ≤ (h:ℝ)) (hqa : 10^24*A^4 ≤ exp (δ*log q))
    (hha : 10^24*(h:ℝ)^4 ≤ exp (η*h/2)) (huq : u ≤ δ*log q) (huh : u ≤ η*h/8)
    (hdq : D ≤ A^4*exp ((1-8*δ)*log q)) (hdh : D ≤ (h:ℝ)^4) :
    10^12*D/(exp (-u)/1000)^4 ≤ min (exp (η*h)) (exp ((1-δ)*log q)) := by
  rw [show 10^12*D/(exp (-u)/1000)^4 = 10^24*D*exp (4*u) by
    rw [exp_neg,show exp (4*u) = exp u ^ 4 by simpa using exp_nat_mul u 4]
    field_simp; ring]
  apply le_min
  · calc
      _ ≤ exp (η*h/2)*exp (4*u) := mul_le_mul_of_nonneg_right (by linarith only [hdh,hha]) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add,exp_le_exp]; linarith only [huh]
  have h0 := mul_nonneg hd.le (log_nonneg hq)
  calc
    _ ≤ exp (δ*log q)*exp ((1-8*δ)*log q)*exp (4*u) := by
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      linarith only [hdq,mul_le_mul_of_nonneg_right hqa (exp_pos ((1-8*δ)*log q)).le]
    _ ≤ _ := by rw [← exp_add,← exp_add,exp_le_exp]; linarith only [h0,huq]

end HeatParam

open HeatParam

theorem heat_params {β ν : ℝ} (_hb : 0 < β) (hb3 : β < 1/3) (hn : 0 < ν) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧
    ∀ η A : ℝ, 0 < η → 1 ≤ A → ∃ γ : ℝ, 0 < γ ∧ ∃ Q m₀ : ℕ,
    ∀ (α : Type) [Field α] [Fintype α], RangeA α β ν → Q ≤ Fintype.card α →
    ∀ h : ℕ, m₀ ≤ h → (h:ℝ) ≤ A*(Fintype.card α:ℝ)^β →
    let q := (Fintype.card α:ℝ)
    let r := exp (-(γ * min (h:ℝ) (log q)))/1000
    ∃ D : ℝ, 0 < D ∧
      (D=(h:ℝ)^4 ∨ ∃ V : AddSubgroup α, 256*(h:ℝ)/r+1≤(Nat.card V:ℝ) ∧
        D=(h:ℝ)*(Nat.card V:ℝ)^2) ∧
      1000*(h:ℝ) ≤ r*q ∧
      (10:ℝ)^12*D/r^4 ≤ min (exp (η*h)) (exp ((1-δ)*log q)) := by
  obtain ⟨δ,hd,hd16,hdn,hdb⟩ := choose_delta (β:=β) hn
  refine ⟨δ,hd,by linarith,?_⟩
  intro η A he hA
  obtain ⟨Q,m,hq0,hm⟩ := thresholds hd he hA
  let γ := min δ (η/8)
  have hg : 0 < γ := lt_min hd (by positivity)
  refine ⟨γ,hg,Q,m,?_⟩
  intro α _ _ hrange hQ h hh hbound
  let q := (Fintype.card α : ℝ)
  let u := γ * min (h:ℝ) (log q)
  let r := exp (-u)/1000
  obtain ⟨hq1,hqA⟩ := hq0 _ hQ
  obtain ⟨hh1,hhA⟩ := hm _ hh
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hlog : 0 ≤ log q := log_nonneg hq1
  have hu : 0 ≤ u := mul_nonneg hg.le (le_min (by positivity) hlog)
  have huq : u ≤ δ * log q := mul_le_mul (min_le_left _ _) (min_le_right _ _)
    (le_min (by positivity) hlog) hd.le
  have huh : u ≤ η*h/8 := by
    rw [show η*h/8 = (η/8)*h by ring]
    exact mul_le_mul (min_le_right _ _) (min_le_left _ _)
      (le_min (by positivity) hlog) (by positivity)
  have hs := shift_size hq1 hA hqA hbound huq
  change 1000000*(h:ℝ)*exp u ≤ exp ((β+2*δ)*log q) at hs
  have hsq : 1000*(h:ℝ) ≤ r*q := by
    have hx : exp ((β+2*δ)*log q) ≤ q := by
      apply le_trans _ (exp_log hq).le
      exact exp_le_exp.mpr (mul_le_of_le_one_left hlog (by linarith))
    unfold r
    rw [exp_neg]
    field_simp
    linarith only [hs,hx]
  rcases hrange with hβ|⟨H,hH,hH'⟩
  · refine ⟨(h:ℝ)^4,by positivity,Or.inl rfl,hsq,cap hq1 hd hh1 hqA hhA huq huh ?_ le_rfl⟩
    refine (pow_le_pow_left₀ (by positivity) hbound 4).trans ?_
    rw [mul_pow,rpow_def_of_pos hq β,← exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (hdb hβ) hlog]
  · let H' := (Nat.card H:ℝ)
    have hHpos : 0 < H' := lt_of_lt_of_le (by positivity) hH
    have hstep : 256*h/r+1 ≤ H' := by
      refine le_trans ?_ hH
      rw [rpow_def_of_pos hq (β+ν)]
      have h1 : 1 ≤ (h:ℝ)*exp u := one_le_mul_of_one_le_of_one_le hh1 (one_le_exp hu)
      refine le_trans ?_ (show exp ((β+2*δ)*log q) ≤ exp (log q*(β+ν)) by
        rw [exp_le_exp]
        nlinarith only [mul_le_mul_of_nonneg_right
          (show β+2*δ ≤ β+ν by linarith) hlog])
      unfold r
      rw [exp_neg,div_div_eq_mul_div,mul_div_assoc,div_inv_eq_mul]
      linarith only [h1,hs]
    let D := min ((h:ℝ)^4) ((h:ℝ)*H'^2)
    have hdq : D ≤ A^4*exp ((1-8*δ)*log q) := by
      refine (min_le_right _ _).trans ?_
      calc
        _ ≤ (A*q^β)*H'^2 := mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
        _ ≤ A*q^(1-ν) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hH' (by positivity)
        _ ≤ _ := by
          rw [rpow_def_of_pos hq (1-ν)]
          refine mul_le_mul (by simpa using pow_le_pow_right₀ hA (show 1 ≤ 4 by decide))
            (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
          linarith only [mul_le_mul_of_nonneg_right hdn hlog]
    refine ⟨D,lt_min (by positivity) (by positivity),?_,hsq,cap hq1 hd hh1 hqA hhA huq huh hdq (min_le_left _ _)⟩
    rcases le_total ((h:ℝ)^4) ((h:ℝ)*H'^2) with h1|h1
    · exact Or.inl (min_eq_left h1)
    exact Or.inr ⟨H,hstep,min_eq_right h1⟩

end MiMC.Envelope
end
