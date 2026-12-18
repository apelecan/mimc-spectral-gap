import PredictAComplete
import PredictAFixedSep
import PredictAFixedPersist
/-! # Comparing two walks consistent with the same observation

Given two walks σa, σb agreeing on all base points, compare x and
(σa)⁻¹(σb x). Their probes agree after walking, so any failure of closeness
before walking costs squared drift. Conversely, the score is a Frobenius
pairing against the posterior permutation matrix, whose squared norm counts
posterior agreements.
-/
open Finset Equiv Matrix
open MiMC.Cubic.Column
noncomputable section
namespace MiMC.Envelope.PredictA.Fixed

variable {Ω α M : Type} [Fintype Ω] [Fintype α] [Fintype M] [DecidableEq α]
  (σ : Ω → Perm α) (W : M → α)

omit [Fintype α] in
lemma post_lower [Nonempty Ω] (F : Ω → Ω → ℝ) (G : Ω → ℝ) {c : ℝ}
    (h : ∀ a b, σ b ∘ W = σ a ∘ W → c - 2 * (G b + G a) ≤ F a b) :
    c - 4 * av G ≤ postMean σ W F := by
  have H (a : Ω) : c - 2 * (fmean (fiber σ W a) G + G a) ≤
      fmean (fiber σ W a) (F a) := by
    have hnpos : 0 < ((fiber σ W a).card:ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
    have hn := hnpos.ne'
    unfold fmean
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (sum_le_sum (s := fiber σ W a) fun b hb => h a b (mem_filter.mp hb).2) (by positivity))
    rw [sum_sub_distrib,← Finset.mul_sum,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul]
    apply le_of_eq
    field_simp
  have hh := av_mono H
  rw [av_sub,av_const,av_mul,av_add,resample] at hh
  refine le_trans ?_ hh
  linarith

omit [Fintype Ω] [Fintype M] in
lemma U_agree (a b : Ω) : hs (U (σ a)) (U (σ b)) = (agree σ a b:ℝ) := by
  rw [trace_pair,U_prod,Matrix.trace]
  simp only [diag_apply,U,of_apply,Perm.mul_apply]
  change (∑ x, if x = (σ a).symm (σ b x) then (1:ℝ) else 0) = _
  simp only [Equiv.eq_symm_apply]
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,agree]

def posterior (a : Ω) := matmean (fiber σ W a) (fun b => U (σ b))

lemma posterior_count :
    av (fun a => hs (posterior σ W a) (posterior σ W a)) =
    postMean σ W (fun a b => (agree σ a b:ℝ)) := by
  simp only [posterior,hs_mean]
  simp only [hs_mean_right,U_agree]
  exact pairing σ W (fun a b => (agree σ a b:ℝ))

variable {B : Type} [Field α] [Fintype B] [DecidableEq B] {l : ℕ}
  (f : (Tuple B → α) → ℝ) (P : Fin l → Probe B α)

def pool (P : Fin l → Probe B α) (i : Fin l × B) := (P i.1).1 i.2

def score (a b : Ω) := ∑ x, codes f P x ((σ a).symm (σ b x))

def scored := postMean σ (pool P) (score σ f P)

omit [Fintype B] [DecidableEq B] [Fintype Ω] [Fintype α] [DecidableEq α] in
lemma point_bound (a b : Ω) (hp : σ b ∘ pool P = σ a ∘ pool P)
    (x y : α) (hxy : σ b x = σ a y) :
    1 - 2 * ((∑ j, drift f (P j) (σ b) x) + ∑ j, drift f (P j) (σ a) y)
      ≤ codes f P x y := by
  have hnn (e : Perm α) (z : α) (j : Fin l) :
      0 ≤ drift f (P j) e z := sq_nonneg _
  by_cases h : ∀ j, (probe f (P j) x - probe f (P j) y)^2 ≤ 1
  · have he : codes f P x y = 1 := prod_eq_one fun j _ => if_pos (h j)
    rw [he]
    exact sub_le_self _ (mul_nonneg (by norm_num)
      (add_nonneg (sum_nonneg fun j _ => hnn _ _ j) (sum_nonneg fun j _ => hnn _ _ j)))
  push Not at h
  obtain ⟨j,hj⟩ := h
  have he : codes f P x y = 0 := prod_eq_zero (mem_univ j) (if_neg hj.not_ge)
  have hm : move (σ b) (P j) = move (σ a) (P j) := by
    refine Prod.ext ?_ rfl
    funext i
    exact congrFun hp (j,i)
  have hh : 1 ≤ 2 * (drift f (P j) (σ b) x + drift f (P j) (σ a) y) := by
    rw [drift,drift,hm,hxy]
    nlinarith [sq_nonneg (probe f (P j) x + probe f (P j) y -
      2 * probe f (move (σ a) (P j)) (σ a y))]
  rw [he,sub_nonpos]
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add
    (single_le_sum (fun k _ => hnn _ _ k) (mem_univ j))
    (single_le_sum (fun k _ => hnn _ _ k) (mem_univ j))) (by norm_num))

omit [Fintype B] [DecidableEq B] [Fintype Ω] [DecidableEq α] in
lemma score_bound (a b : Ω) (hp : σ b ∘ pool P = σ a ∘ pool P) :
    (Fintype.card α:ℝ) - 2 * (err f P (σ b) + err f P (σ a)) ≤ score σ f P a b := by
  let e := (σ a)⁻¹ * σ b
  have h := sum_le_sum (s := univ) fun x _ =>
    point_bound σ f P a b hp x (e x) ((σ a).apply_symm_apply _).symm
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← Finset.mul_sum,
    sum_add_distrib,Equiv.sum_comp e (fun y => ∑ j, drift f (P j) (σ a) y)] at h
  rw [sum_comm (f := fun y j => drift f (P j) (σ b) y)] at h
  rw [sum_comm (f := fun y j => drift f (P j) (σ a) y)] at h
  exact h

omit [DecidableEq B] in
lemma scored_lower [Nonempty Ω] :
    (Fintype.card α:ℝ) - 4 * av (fun a => err f P (σ a)) ≤ scored σ f P :=
  post_lower σ (pool P) (score σ f P) (fun a => err f P (σ a)) (score_bound σ f P)

def test (a : Ω) : Matrix α α ℝ := Matrix.of fun z x => codes f P x ((σ a).symm z)

omit [Fintype B] [DecidableEq B] [Fintype Ω] [DecidableEq α] in
lemma test_mass (a : Ω) :
    hs (test σ f P a) (test σ f P a) = ∑ x, ∑ y, codes f P x y := by
  rw [hs_squares]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (σ a).symm (codes f P x)]
  refine sum_congr rfl fun z _ => ?_
  simp only [test,of_apply]
  rcases codes_bool f P x ((σ a).symm z) with h|h <;> simp [h]

omit [Fintype B] [DecidableEq B] [Fintype Ω] in
lemma test_eval (a b : Ω) : hs (U (σ b)) (test σ f P a) = score σ f P a b := by
  simp [hs_sum,Fintype.sum_prod_type,U,test,ite_mul,score]

omit [Fintype B] [DecidableEq B] [DecidableEq α] in
lemma codes_mass_nn : 0 ≤ ∑ x, ∑ y, codes f P x y := by
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  rcases codes_bool f P x y with h|h <;> simp [h]

omit [DecidableEq B] in
lemma scored_upper [Nonempty Ω] :
    scored σ f P ^ 2 ≤ postMean σ (pool P) (fun a b => (agree σ a b:ℝ)) *
      (∑ x, ∑ y, codes f P x y) := by
  have he : scored σ f P = av (fun a => hs (posterior σ (pool P) a) (test σ f P a)) := by
    simp only [posterior,hs_mean,test_eval]
    rfl
  rw [he]
  have h := cs_av
    (Y := fun a => hs (posterior σ (pool P) a) (posterior σ (pool P) a))
    (Z := fun a => hs (test σ f P a) (test σ f P a))
    (X := fun a => hs (posterior σ (pool P) a) (test σ f P a))
    (fun _ => hs_nonneg _) (fun _ => hs_nonneg _) (fun _ => hs_cs _ _)
  simpa only [posterior_count,test_mass,av_const] using h

end MiMC.Envelope.PredictA.Fixed
end
