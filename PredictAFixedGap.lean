import PredictAFixedCodes
/-! # A bound on the gap from a posterior first moment -/
open Finset Equiv Real
noncomputable section
namespace MiMC.Envelope.PredictA.Fixed

variable {B α : Type} [Field α] [Fintype B] [DecidableEq B] [Fintype α] [DecidableEq α]
  {hq : Fintype.card α % 3 = 2} {f : (Tuple B → α) → ℝ}

lemma score_low (hf : SlowA hq f) (n l : ℕ) :
    (Fintype.card α:ℝ) * (1 - 8 * (l:ℝ) * n * gap hq B) ≤
      av (fun P : Fin l → Probe B α => scored (walkPerm hq n) f P) := by
  have h := av_mono (fun P : Fin l → Probe B α => scored_lower (walkPerm hq n) f P)
  rw [av_sub,av_const,av_mul] at h
  linarith only [h,persist_all hf n l]

lemma score_high (hf : SlowA hq f) {K : ℝ} (hk : 0 < K) (hK : ∀ t, |f t| ≤ K)
    (hd : 0 ≤ 1 - 1/(4*K^2)) (n l : ℕ) {R : ℝ} (hr : 0 ≤ R)
    (hs : ∀ W : Fin l × B → α,
      postMean (walkPerm hq n) W (fun a b => (agree (walkPerm hq n) a b:ℝ)) ≤ R) :
    av (fun P : Fin l → Probe B α => scored (walkPerm hq n) f P)^2 ≤
      R * ((Fintype.card α:ℝ) + (Fintype.card α:ℝ)^2*(1 - 1/(4*K^2))^l) := by
  let σ := walkPerm hq n
  have h := cs_av (X := fun P : Fin l → Probe B α => scored σ f P)
    (Y := fun _ => R) (Z := fun P => ∑ x, ∑ y, codes f P x y)
    (fun _ => hr) (codes_mass_nn f)
    (fun P => (scored_upper σ f P).trans
      (mul_le_mul_of_nonneg_right (hs (pool P)) (codes_mass_nn f P)))
  rw [av_const] at h
  exact h.trans (mul_le_mul_of_nonneg_left (av_codes_mass hf hk hK l hd) hr)

lemma score_gap (hf : SlowA hq f) {K : ℝ} (hk : 0 < K) (hK : ∀ t, |f t| ≤ K)
    (hd : 0 ≤ 1 - 1/(4*K^2)) (n l : ℕ) {R : ℝ} (hr : 0 ≤ R)
    (hs : ∀ W : Fin l × B → α,
      postMean (walkPerm hq n) W (fun a b => (agree (walkPerm hq n) a b:ℝ)) ≤ R)
    (hqR : 8*R ≤ (Fintype.card α:ℝ)) (hRl : R*(1 - 1/(4*K^2))^l ≤ 1/8) :
    1 ≤ 16 * (l:ℝ) * n * gap hq B := by
  let q := (Fintype.card α:ℝ)
  have hqpos : 0 < q := by unfold q; positivity
  let H := av (fun P : Fin l → Probe B α => scored (walkPerm hq n) f P)
  have hhi : H^2 ≤ (q/2)^2 := by
    refine (score_high hf hk hK hd n l hr hs).trans ?_
    change R * (q + q^2 * _) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hqR hqpos.le,
      mul_le_mul_of_nonneg_left hRl (sq_nonneg q)]
  have hlo : q * (1 - 8 * (l:ℝ) * n * gap hq B) ≤ H := score_low hf n l
  have hhh : H ≤ q/2 := le_of_sq_le_sq hhi (by positivity)
  apply le_of_mul_le_mul_left _ hqpos
  linarith only [hlo,hhh]

end MiMC.Envelope.PredictA.Fixed
end
