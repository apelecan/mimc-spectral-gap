import PredictAFixedAv
/-! # A random probe separates every distinct pair with positive probability -/
open Finset Equiv
open MiMC.Envelope.EraseA
noncomputable section
namespace MiMC.Envelope.PredictA.Fixed

variable {B α : Type} [Field α] [Fintype B] [DecidableEq B] [Fintype α] [DecidableEq α]
  {hq : Fintype.card α % 3 = 2} {f : (Tuple B → α) → ℝ}

def pairAff (x y : α) (hxy : x ≠ y) : Perm (α × α) where
  toFun L := (affine L x, affine L y)
  invFun z := ((z.1-z.2)/(x-y),z.1-((z.1-z.2)/(x-y))*x)
  left_inv L := by
    have h := sub_ne_zero.mpr hxy
    ext <;> simp only [affine] <;> field_simp <;> ring
  right_inv z := by
    have h := sub_ne_zero.mpr hxy
    ext <;> simp only [affine] <;> field_simp <;> ring

omit [DecidableEq α] in
lemma avg_aff (f : (Tuple B → α) → ℝ) (x y : α) (L : α × α) :
    av (fun v => (probe f (v,L) x - probe f (v,L) y)^2) =
      av (fun v => (f (cat v (affine L x)) - f (cat v (affine L y)))^2) := by
  by_cases h : L.1 = 0
  · simp [probe,Function.comp_def,affine,h]
  have hp (v : B → α) (z : α) :
      affine L ∘ cat v z = cat (act B (affPerm L h) v) (affine L z) := by
    ext i
    cases i <;> rfl
  simp only [probe,hp]
  exact av_perm (fun v => (f (cat v (affine L x)) - f (cat v (affine L y)))^2)
    (act B (affPerm L h))

lemma variance (hf : SlowA hq f) (v : B → α) :
    av (fun z : α × α => (f (cat v z.1) - f (cat v z.2))^2) =
    2 * av (fun x => f (cat v x)^2) := by
  rw [av_prod]
  simp only [sub_sq,av_add,av_sub,av_const,av_mul,cancel hf v,mul_zero,sub_zero]
  ring

lemma avg_dist (hf : SlowA hq f) {x y : α} (hxy : x ≠ y) :
    av (fun p => (probe f p x - probe f p y)^2) = 2 := by
  rw [av_prod,av_swap]
  simp only [avg_aff]
  rw [av_swap]
  have h (v : B → α) :
      av (fun L => (f (cat v (affine L x)) - f (cat v (affine L y)))^2) =
        2 * av (fun z => f (cat v z)^2) :=
    (av_perm (fun z : α × α => (f (cat v z.1) - f (cat v z.2))^2)
      (pairAff x y hxy)).trans (variance hf v)
  simp only [h,av_mul]
  rw [av_cat (fun t => f t^2),norm hf,mul_one]

def close (f : (Tuple B → α) → ℝ) (p : Probe B α) (x y : α) : ℝ :=
  if (probe f p x - probe f p y)^2 ≤ 1 then 1 else 0

omit [Fintype B] [DecidableEq B] [Fintype α] [DecidableEq α] in
lemma close_dist {K : ℝ} (hK : ∀ t, |f t| ≤ K) (p : Probe B α) (x y : α) :
    (probe f p x - probe f p y)^2 ≤ 1 + 4*K^2*(1 - close f p x y) := by
  unfold close
  split_ifs with h
  · simpa using h
  have h1 : |probe f p x| ≤ K := hK _
  have h2 : |probe f p y| ≤ K := hK _
  have hh := (abs_sub _ _).trans (add_le_add h1 h2)
  have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hh'
  nlinarith

lemma avg_close (hf : SlowA hq f) {K : ℝ} (hk : 0 < K) (hK : ∀ t, |f t| ≤ K)
    {x y : α} (hxy : x ≠ y) :
    av (fun p => close f p x y) ≤ 1 - 1/(4*K^2) := by
  have h := av_mono (fun p => close_dist hK p x y)
  rw [avg_dist hf hxy,av_add,av_mul,av_sub,av_const] at h
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith

def codes {l : ℕ} (f : (Tuple B → α) → ℝ) (P : Fin l → Probe B α) (x y : α) :=
  ∏ j, close f (P j) x y

omit [Fintype B] [DecidableEq B] [Fintype α] [DecidableEq α] in
lemma codes_bool {l : ℕ} (f : (Tuple B → α) → ℝ) (P : Fin l → Probe B α) (x y : α) :
    codes f P x y = 1 ∨ codes f P x y = 0 := by
  by_cases h : ∀ j, (probe f (P j) x - probe f (P j) y)^2 ≤ 1
  · left
    exact prod_eq_one fun j _ => if_pos (h j)
  · push Not at h
    obtain ⟨j,hj⟩ := h
    right
    exact prod_eq_zero (mem_univ j) (if_neg hj.not_ge)

lemma av_codes (hf : SlowA hq f) {K : ℝ} (hk : 0 < K) (hK : ∀ t, |f t| ≤ K)
    {x y : α} (hxy : x ≠ y) (l : ℕ) :
    av (fun P : Fin l → Probe B α => codes f P x y) ≤ (1 - 1/(4*K^2))^l := by
  have h := av_pi (fun _ : Fin l => fun p => close f p x y)
  simp only [prod_const,card_univ,Fintype.card_fin] at h
  refine h.trans_le (pow_le_pow_left₀ (av_nonneg ?_) (avg_close hf hk hK hxy) l)
  intro p
  unfold close
  split <;> norm_num

lemma av_codes_mass (hf : SlowA hq f) {K : ℝ} (hk : 0 < K) (hK : ∀ t, |f t| ≤ K)
    (l : ℕ) (hd : 0 ≤ 1 - 1/(4*K^2)) :
    av (fun P : Fin l → Probe B α => ∑ x, ∑ y, codes f P x y) ≤
      (Fintype.card α:ℝ) + (Fintype.card α:ℝ)^2*(1 - 1/(4*K^2))^l := by
  simp only [av_sum]
  calc
    _ ≤ ∑ x : α, ∑ y : α, ((if x = y then (1:ℝ) else 0) + (1 - 1/(4*K^2))^l) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      by_cases h : x = y
      · rw [if_pos h]
        refine av_le _ fun P => ?_
        have h' : codes f P x y ≤ 1 := by rcases codes_bool f P x y with e|e <;> simp [e]
        exact h'.trans (le_add_of_nonneg_right (pow_nonneg hd l))
      · rw [if_neg h,zero_add]
        exact av_codes hf hk hK h l
    _ = _ := by simp [sum_add_distrib]; ring

end MiMC.Envelope.PredictA.Fixed
end
