import PredictAAv
import SlowA
/-! # Independent probes for the bounded-length estimate

A probe consists of a tuple of base points and an affine map (including
constant maps). The affine map makes every pair of distinct arguments
uniform. The probes will be repeated independently.
-/
open Finset Equiv
open MiMC.Envelope.EraseA
noncomputable section
namespace MiMC.Envelope.PredictA.Fixed

variable {Ω Z : Type} [Fintype Ω] [Fintype Z]

lemma av_equiv (e : Ω ≃ Z) (F : Z → ℝ) : av (F ∘ e) = av F := by
  rw [av,av,Fintype.card_congr e,← e.sum_comp F]
  rfl

lemma av_prod (F : Ω × Z → ℝ) : av F = av (fun x => av (fun y => F (x,y))) := by
  simp only [av,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div,div_div]
  rw [mul_comm]

lemma av_add (F G : Ω → ℝ) : av (fun x => F x + G x) = av F + av G := by
  rw [av, av, av, sum_add_distrib,add_div]

lemma av_sub (F G : Ω → ℝ) : av (fun x => F x - G x) = av F - av G := by
  rw [av, av, av, sum_sub_distrib,sub_div]

lemma av_smul (c : ℝ) (F : Ω → ℝ) : av (fun x => F x * c) = av F * c := by
  simp only [av,← Finset.sum_mul,div_mul_eq_mul_div]

lemma av_le [Nonempty Ω] (F : Ω → ℝ) {c : ℝ} (h : ∀ x, F x ≤ c) : av F ≤ c :=
  (av_mono h).trans_eq (av_const c)

lemma av_pi [DecidableEq Z] (F : Z → Ω → ℝ) :
    av (fun p : Z → Ω => ∏ i, F i (p i)) = ∏ i, av (F i) := by
  simp only [av,Finset.prod_div_distrib,Fintype.prod_sum,Fintype.card_fun,Nat.cast_pow,
    prod_const,card_univ]

lemma av_eval [DecidableEq Z] [Nonempty Ω] (F : Ω → ℝ) (j : Z) :
    av (fun p : Z → Ω => F (p j)) = av F := by
  simpa [ite_apply,av_const,apply_ite av] using
    (av_pi (Ω := Ω) (Z := Z) (fun i => if i = j then F else fun _ => 1))

variable {B α : Type}

abbrev Tuple (B : Type) := B ⊕ Fin 1
abbrev Probe (B α : Type) := (B → α) × α × α

def cat (v : B → α) (x : α) : Tuple B → α := Sum.elim v fun _ => x

def stitch (B α : Type) : ((B → α) × α) ≃ (Tuple B → α) where
  toFun u := cat u.1 u.2
  invFun t := (t ∘ Sum.inl,t (.inr 0))
  left_inv _ := rfl
  right_inv t := by
    ext i
    cases i with
    | inl => rfl
    | inr j => rw [Subsingleton.elim j 0]; rfl

lemma av_cat [Fintype B] [DecidableEq B] [Fintype α] (F : (Tuple B → α) → ℝ) :
    av (fun v : B → α => av (fun x => F (cat v x))) = av F :=
  (av_prod (F ∘ stitch B α)).symm.trans (av_equiv (stitch B α) F)

lemma cancel [Fintype B] [DecidableEq B] [Field α] [Fintype α] [DecidableEq α]
    {hq : Fintype.card α % 3 = 2} {f : (Tuple B → α) → ℝ}
    (hf : SlowA hq f) (v : B → α) : av (fun x => f (cat v x)) = 0 := by
  have h (x : α) : Function.update (cat v 0) (Sum.inr (0:Fin 1)) x = cat v x := by
    ext i
    cases i with
    | inl => simp [cat]
    | inr j => rw [Subsingleton.elim j 0]; simp [cat]
  have h' := hf.cancel (cat v 0) (.inr 0)
  simp_rw [h] at h'
  rw [av,h',zero_div]

lemma norm [Fintype B] [DecidableEq B] [Field α] [Fintype α] [DecidableEq α]
    {hq : Fintype.card α % 3 = 2} {f : (Tuple B → α) → ℝ}
    (hf : SlowA hq f) : av (fun t => f t ^ 2) = 1 := by
  rw [av,hf.norm,Fintype.card_fun,Nat.cast_pow,div_self (by positivity)]

variable [Field α]

def affine (L : α × α) (x : α) := L.1*x + L.2

def affPerm (L : α × α) (h : L.1 ≠ 0) : Perm α :=
  (Equiv.mulLeft₀ L.1 h).trans (Equiv.addRight L.2)

def probe (f : (Tuple B → α) → ℝ) (p : Probe B α) (x : α) :=
  f (affine p.2 ∘ cat p.1 x)

def move (e : Perm α) (p : Probe B α) : Probe B α := (e ∘ p.1,p.2)

end MiMC.Envelope.PredictA.Fixed
end
