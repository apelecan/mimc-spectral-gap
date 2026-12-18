import PredictAFixedAv
/-! # Persistence of affine probes under the cubic walk

Every nonconstant affine conjugation can be absorbed into a bijective
change of the three keys of each step. The probe discrepancy therefore
has the same second moment as an ordinary walk on tuples.
-/
open Finset Equiv
open MiMC.Envelope.EraseA
noncomputable section
namespace MiMC.Envelope.PredictA.Fixed

variable {α B : Type} [Field α]

def drift (f : (Tuple B → α) → ℝ) (p : Probe B α) (e : Perm α) (x : α) :=
  (probe f p x - probe f (move e p) (e x))^2

def err [Fintype α] {l : ℕ} (f : (Tuple B → α) → ℝ) (P : Fin l → Probe B α) (e : Perm α) :=
  ∑ j, ∑ x, drift f (P j) e x

private def changeKeys (L : α × α) (hL : L.1 ≠ 0) : Perm (KeyA α) :=
  Equiv.prodCongr ((Equiv.mulLeft₀ L.1 hL).trans (Equiv.addRight (-L.2)))
    (Equiv.prodCongr (Equiv.mulLeft₀ (L.1^3) (pow_ne_zero _ hL)) (affPerm L hL))

variable [Fintype α] {hq : Fintype.card α % 3 = 2}

private lemma conj_step (hq : Fintype.card α % 3 = 2)
    (L : α × α) (hL : L.1 ≠ 0) (w : KeyA α) (x : α) :
    affine L (cubicStep hq w x) = cubicStep hq (changeKeys L hL w) (affine L x) := by
  let d := (2*Fintype.card α-1)/3
  have hc (u : α) : (u^d)^3 = u := (cubePerm hq).apply_symm_apply u
  have hd (u : α) : L.1 * u^d = (L.1^3*u)^d := by
    apply (cubePerm hq).injective
    change (L.1 * u^d)^3 = ((L.1^3*u)^d)^3
    rw [mul_pow,hc,hc]
  change L.1 * ((((x+w.1)^3 + w.2.1)^d) + w.2.2) + L.2 =
    ((L.1*x + L.2 + (L.1*w.1 + -L.2))^3 + L.1^3*w.2.1)^d + (L.1*w.2.2 + L.2)
  rw [mul_add,hd,show L.1*x+L.2+(L.1*w.1 + -L.2)=L.1*(x+w.1) by ring,
    mul_pow L.1 (x+w.1),← mul_add,add_assoc]

private lemma conj_walk (hq : Fintype.card α % 3 = 2)
    (L : α × α) (hL : L.1 ≠ 0) (n : ℕ) (w : Fin n → KeyA α) (x : α) :
    affine L (walkPerm hq n w x) =
      walkPerm hq n (changeKeys L hL ∘ w) (affine L x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [walkPerm,walkPerm,Perm.mul_apply,Perm.mul_apply,ih,conj_step hq L hL]
    rfl

variable [DecidableEq α] [Fintype B] [DecidableEq B] {f : (Tuple B → α) → ℝ}

abbrev gap (hq : Fintype.card α % 3 = 2) (B : Type) [Fintype B] :=
  g (cubicStep hq) (Fintype.card (Tuple B))

private lemma transported (hf : SlowA hq f) (n : ℕ) (L : α × α) (hL : L.1 ≠ 0)
    (z : Tuple B → α) :
    av (fun w => f (affine L ∘ walkPerm hq n w ∘ z)) =
      (1-gap hq B)^n * f (affine L ∘ z) := by
  let F (w : Fin n → KeyA α) := f (walkPerm hq n w ∘ (affine L ∘ z))
  refine Eq.trans ?_ (hf.eigen n (affine L ∘ z))
  refine Eq.trans ?_ (av_perm F (act (Fin n) (changeKeys L hL)))
  apply av_eq
  intro w
  apply congrArg f
  funext i
  exact conj_walk hq L hL n w (z i)

private lemma affine_moment (hf : SlowA hq f) (n : ℕ) (L : α × α) (hL : L.1 ≠ 0) :
    av (fun z : Tuple B → α => av (fun w =>
      (f (affine L ∘ z) - f (affine L ∘ walkPerm hq n w ∘ z))^2)) =
      2 - 2*(1-gap hq B)^n := by
  let F (z : Tuple B → α) := f (affine L ∘ z)
  let A (z : Tuple B → α) (w : Fin n → KeyA α) := F (walkPerm hq n w ∘ z)
  let r := (1-gap hq B)^n
  have hF : av (fun z => F z ^ 2) = 1 :=
    (av_perm (fun z => f z ^ 2) (act (Tuple B) (affPerm L hL))).trans (norm hf)
  have hA (w : Fin n → KeyA α) : av (fun z => A z w ^ 2) = 1 :=
    (av_perm (fun z => F z ^ 2) (act (Tuple B) (walkPerm hq n w))).trans hF
  have hA' : av (fun z => av (fun w => A z w ^ 2)) = 1 := by
    rw [av_swap (fun z w => A z w ^ 2)]
    simp only [hA,av_const]
  have hav (z : Tuple B → α) : av (A z) = r * F z := transported hf n L hL z
  have hex (z : Tuple B → α) :
      av (fun w => (F z - A z w)^2) =
        F z^2 + av (fun w => A z w^2) - 2*r*F z^2 := by
    have hr (w : Fin n → KeyA α) : (F z - A z w)^2 =
        F z^2 + A z w^2 - (2*F z)*A z w := by ring
    simp only [hr,av_sub,av_add,av_const,av_mul,hav]
    ring
  change av (fun z => av (fun w => (F z - A z w)^2)) = 2-2*r
  simp only [hex,av_sub,av_add,av_mul,hA',hF]
  ring

private lemma drift_mean (hf : SlowA hq f) (n : ℕ) (L : α × α) :
    av (fun v : B → α => av (fun x => av (fun w =>
      drift f (v,L) (walkPerm hq n w) x))) ≤ 2*n*gap hq B := by
  by_cases hL : L.1 = 0
  · have hz (v : B → α) (x : α) (w : Fin n → KeyA α) :
        drift f (v,L) (walkPerm hq n w) x = 0 := by
      simp [drift,probe,move,affine,Function.comp_def,hL]
    simp only [hz,av_const]
    exact mul_nonneg (by positivity) (g_nonneg _ _)
  have hcat (v : B → α) (x : α) (e : Perm α) :
      cat (e ∘ v) (e x) = e ∘ cat v x := by
    funext i
    cases i <;> rfl
  simp only [drift,probe,move,hcat]
  rw [av_cat (fun z => av (fun w =>
    (f (affine L ∘ z) - f (affine L ∘ walkPerm hq n w ∘ z))^2)),
    affine_moment hf n L hL]
  have hg : gap hq B ≤ 1 := g_le _ _
  have he := one_add_mul_le_pow (by linarith : -2 ≤ -(gap hq B)) n
  rw [sub_eq_add_neg (1:ℝ)]
  linarith

private lemma drift_sum (hf : SlowA hq f) (n : ℕ) :
    av (fun p : Probe B α => av (fun w => ∑ x, drift f p (walkPerm hq n w) x)) ≤
      (Fintype.card α:ℝ) * (2*n*gap hq B) := by
  let F (p : Probe B α) (x : α) (w : Fin n → KeyA α) := drift f p (walkPerm hq n w) x
  have hav (p : Probe B α) : av (fun w => ∑ x, F p x w) =
      (Fintype.card α:ℝ) * av (fun x => av (F p x)) := by
    rw [av_sum (fun w x => F p x w)]
    symm
    exact mul_div_cancel₀ _ (by positivity : (Fintype.card α:ℝ) ≠ 0)
  change av (fun p => av (fun w => ∑ x, F p x w)) ≤ _
  simp only [hav,av_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [av_prod (fun p : Probe B α => av (fun x => av (F p x))),
    av_swap (fun v L => av (fun x => av (F (v,L) x)))]
  exact av_le _ (drift_mean hf n)

/-- Independent probes cost at most twice the spectral gap per step,
per probe and per field element. -/
lemma persist_all (hf : SlowA hq f) (n l : ℕ) :
    av (fun P : Fin l → Probe B α => av (fun w => err f P (walkPerm hq n w))) ≤
      l * (Fintype.card α:ℝ) * (2 * n * gap hq B) := by
  let G (p : Probe B α) := av (fun w => ∑ x, drift f p (walkPerm hq n w) x)
  have he (P : Fin l → Probe B α) :
      av (fun w => err f P (walkPerm hq n w)) = ∑ j, G (P j) :=
    av_sum (fun w j => ∑ x, drift f (P j) (walkPerm hq n w) x)
  simp only [he,av_sum (fun (P : Fin l → Probe B α) j => G (P j)),av_eval G,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_assoc (l:ℝ)]
  exact mul_le_mul_of_nonneg_left (drift_sum hf n) (by positivity)

end MiMC.Envelope.PredictA.Fixed
end
