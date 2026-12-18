import HeatStepASum
import HeatStepAParams
import TentAExtension

/-! # Sparse weighted pairs from the incidence bound -/
open Finset Equiv Real MvPolynomial
open scoped Classical
noncomputable section
namespace MiMC.Envelope.Heat

variable {α E : Type} [Field α] [Fintype α] [Field E] [Fintype E]
    {h : ℕ} {r D : ℝ}

def IncSpec (hq : Fintype.card α % 3 = 2) (h : ℕ) :=
  ∀ (E : Type) [Field E] [Fintype E] (ι : α →+* E) (ω : Fin 3 → E),
  (3:E) ≠ 0 → (∀ i, ω i ^ 3 = 1) → Function.Injective ω →
  ∀ (d : ℕ) (F : MvPolynomial (Fin h) E), F ≠ 0 → F.totalDegree ≤ d →
  ∃ A : Gate α E h,
    (∀ u a W, (univ.filter fun z : α => A (shift u z) a (W - delta ι ω a z)).card ≤ 3*h) ∧
    ∀ v Y, (univ.filter fun p : α × Rots h =>
      let x := root hq (shift v p.1)
      eval (point ι ω x p.2 Y) F = 0 ∧ ¬A x p.2 Y).card ≤ 3^h*d

private lemma filter_change {I : Type} {U : Finset I} {P : I → Prop} {a b : DecidablePred P} :
    (@Finset.filter I P a U).card ≤ (@Finset.filter I P b U).card := by
  rw [Subsingleton.elim a b]

lemma support_sum (hq : Fintype.card α % 3 = 2) (hi : IncSpec hq h)
    (hh : 2 ≤ h) (hr : 0 < r) (hr1 : r ≤ 1/1000)
    (hhq : 1000 * (h:ℝ) ≤ r * Fintype.card α)
    (hD : D = (h:ℝ)^4 ∨ ∃ V : AddSubgroup α, 256 * (h:ℝ)/r + 1 ≤ (Nat.card V:ℝ) ∧
      D = (h:ℝ) * (Nat.card V:ℝ)^2)
    {b : ℝ} (hb : 0 ≤ b)
    (w f : Rows α h → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x)
    (htw : transInv w) (htf : transInv f)
    (hew : (∑ x, w x^2) ≤ b) (hef : (∑ x, f x^2) ≤ b)
    (hsupp : ((support w).card:ℝ) < (r^3*Fintype.card α/(10^12*D))^h) :
    (∑ x, w x * f (cube hq x)) ≤ √r/2 * b := by
  obtain ⟨E,e,fE,iE,ζ,hz,hn⟩ := exists_third_root α hq
  letI : Field E := e
  letI : Fintype E := fE
  letI : Algebra α E := iE
  obtain ⟨h3,ω,hω,hinj,hval⟩ := orientations hz hn
  let ι := algebraMap α E
  obtain ⟨s,L,hs1,hsq,hs,hs',hs'',hd,hL⟩ := round_aux hh hr hr1 hhq
  obtain ⟨hdp,N,⟨S,ψ,hS,_,hψ,ho,hN⟩,hsize⟩ :=
    choose_aux hz hh hr hr1 hs1 hsq hs' hs'' hD
  have hcard := box_size hh Fintype.card_pos hr hdp hL hsupp hN hsize
  obtain ⟨F,hne,hdeg,hzero⟩ := vanish ι ω w ψ htw hcard
  obtain ⟨A,ha,hc⟩ := hi E ι ω h3 hω hinj (h*L) F hne hdeg
  let B : Gate α E h := fun x a Y => eval (point ι ω x a Y) F = 0 ∧ ¬ A x a Y
  have hsbound := hs.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS) hr.le)
  refine sum_bound ι ω hq S w f ψ hr hb hw hf htw htf hew hef hψ
    (fun a => ho (fun j => ω (a j)) (fun j => hval _))
    (by omega) hsbound hd A B ha ?_ ?_
  · intro v Y
    refine le_trans ?_ (hc v Y)
    exact filter_change
  intro x a Y z hx hy
  exact or_iff_not_imp_left.mpr (fun h => ⟨hzero x a Y z hx hy,h⟩)

end MiMC.Envelope.Heat
end
