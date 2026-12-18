import HeatStepAWeight

/-! # The two weighted incidence counts give contraction -/
open Finset Equiv Real
open scoped Classical
noncomputable section
namespace MiMC.Envelope.Heat

variable {α E : Type} [Field α] [Fintype α] [Field E] [Fintype E]
    {h d : ℕ} {b r : ℝ}

private lemma point_bound (p q : Prop) {s u v : ℝ} (huv : u ≠ 0 → p ∨ q) :
    2*s*(u*v) ≤ mask p (u^2) + mask q (v^2) + s^2*(u^2 + v^2) := by
  unfold mask
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp,hq,if_true,if_false]
  · nlinarith [sq_nonneg (u-s*v),sq_nonneg (s*u),sq_nonneg v]
  · nlinarith [sq_nonneg (u-s*v),sq_nonneg (s*u)]
  · nlinarith [sq_nonneg (v-s*u),sq_nonneg (s*v)]
  · have hu : u = 0 := by_contra fun hu => hq ((huv hu).resolve_left hp)
    rw [hu]; simp; positivity

private lemma overlap (ι : α →+* E) (ω : Fin 3 → E) (S : Finset α)
    (w f : Rows α h → ℝ) (ψ : Offset E h → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x)
    (ho : ∀ a z, z ∈ S → (1/2:ℝ) ≤ ∑ Y, ψ (Y + delta ι ω a z) * ψ Y) :
    (S.card:ℝ)*3^h * ((1/2:ℝ) * ∑ x, w x * f x) ≤
      ∑ z ∈ S, ∑ x, ∑ a, ∑ Y, (w x * ψ (Y + delta ι ω a z)) * (f x * ψ Y) := by
  calc
    _ = ∑ _z ∈ S, ∑ x, ∑ _a : Rots h, (w x * f x)*(1/2:ℝ) := by
      simp only [sum_const,nsmul_eq_mul,card_univ,Rots,Fintype.card_fun,Fintype.card_fin,
        Nat.cast_pow,Nat.cast_ofNat,← mul_sum,← sum_mul]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun z hz => sum_le_sum fun x _ => sum_le_sum fun a _ => ?_
      refine (mul_le_mul_of_nonneg_left (ho a z hz) (mul_nonneg (hw x) (hf x))).trans_eq ?_
      rw [mul_sum]
      exact sum_congr rfl fun Y _ => by ring

private lemma unmasked (ι : α →+* E) (ω : Fin 3 → E) (S : Finset α)
    (w f : Rows α h → ℝ) (ψ : Offset E h → ℝ)
    (hew : (∑ x, w x^2) ≤ b) (hef : (∑ x, f x^2) ≤ b) (hψ : (∑ y, ψ y^2) = 1) :
    (∑ z ∈ S, ∑ x, ∑ a, ∑ Y, ((w x * ψ (Y + delta ι ω a z))^2 + (f x * ψ Y)^2)) ≤
      (S.card:ℝ)*3^h*b + (S.card:ℝ)*3^h*b := by
  have H (z : α) : (∑ x, ∑ a, ∑ Y, ((w x * ψ (Y + delta ι ω a z))^2 + (f x * ψ Y)^2)) ≤
      3^h*b + 3^h*b := by
    simp only [sum_add_distrib]
    have hw := constant_bound w ψ hew hψ zero_le_one
    have hf := constant_bound f ψ hef hψ zero_le_one
    simp only [one_mul] at hw hf
    refine add_le_add (le_trans ?_ hw) hf
    exact le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun a _ =>
      Equiv.sum_comp (Equiv.addRight (delta ι ω a z)) (fun Y => (w x*ψ Y)^2))
  exact (sum_le_sum fun z _ => H z).trans_eq (by rw [sum_const,nsmul_eq_mul]; ring)

theorem sum_bound (ι : α →+* E) (ω : Fin 3 → E)
    (hq : Fintype.card α % 3 = 2) (S : Finset α)
    (w f : Rows α h → ℝ) (ψ : Offset E h → ℝ)
    (hr : 0 < r) (hb : 0 ≤ b)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x)
    (htw : transInv w) (htf : transInv f)
    (hew : (∑ x, w x^2) ≤ b) (hef : (∑ x, f x^2) ≤ b)
    (hψ : (∑ y, ψ y^2) = 1)
    (ho : ∀ a z, z ∈ S → (1/2:ℝ) ≤ ∑ Y, ψ (Y + delta ι ω a z) * ψ Y)
    (hs : 0 < S.card) (hsb : 192*(h:ℝ) ≤ r*S.card) (hd : 64*(d:ℝ) ≤ r*Fintype.card α)
    (A B : Gate α E h)
    (ha : ∀ u a W, (univ.filter fun z : α =>
      A (shift u z) a (W - delta ι ω a z)).card ≤ 3*h)
    (hc : ∀ v Y, (univ.filter fun p : α × Rots h =>
      B (root hq (shift v p.1)) p.2 Y).card ≤ 3^h*d)
    (hcover : ∀ x a Y z, w x ≠ 0 → ψ (Y + delta ι ω a z) ≠ 0 → A x a Y ∨ B x a Y) :
    (∑ x, w x * f (cube hq x)) ≤ √r/2 * b := by
  let s := √r/8
  let M := (S.card:ℝ)*3^h*b
  let P := ∑ x, w x * f (cube hq x)
  let L := fun (z : α) x a Y => w x * ψ (Y + delta ι ω a z)
  let R := fun x Y => f (cube hq x) * ψ Y
  have hs0 : 0 < s := by unfold s; positivity
  have hA : (∑ z ∈ S, ∑ x, ∑ a, ∑ Y, mask (A x a Y) ((L z x a Y)^2)) ≤ r/64*M := by
    refine (left_bound ι ω S w ψ htw hew hψ A ha).trans ?_
    unfold M
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hsb (by positivity : 0 ≤ (3:ℝ)^h*b)]
  have hB : (∑ _z ∈ S, ∑ x, ∑ a, ∑ Y, mask (B x a Y) ((R x Y)^2)) ≤ r/64*M := by
    rw [sum_const,nsmul_eq_mul]
    have hh := right_bound hq f ψ htf hef hψ B hc
    apply le_of_mul_le_mul_left _ (by exact_mod_cast (Fintype.card_pos (α:=α)) :
      (0:ℝ) < Fintype.card α)
    unfold M R
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ S.card),
      mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ S.card * (3:ℝ)^h*b)]
  have hC : (∑ z ∈ S, ∑ x, ∑ a, ∑ Y, ((L z x a Y)^2 + (R x Y)^2)) ≤ M+M :=
    unmasked ι ω S w (fun x => f (cube hq x)) ψ hew
      ((cube_sum hq (fun y => f y ^ 2)).trans_le hef) hψ
  have hu : 2*s*((S.card:ℝ)*3^h * ((1/2:ℝ) * P)) ≤ r/64*M+r/64*M+s^2*(M+M) := by
    refine (mul_le_mul_of_nonneg_left
      (overlap ι ω S w (fun x => f (cube hq x)) ψ hw (fun _ => hf _) ho)
      (by positivity : 0 ≤ 2*s)).trans ?_
    refine le_trans ?_ (add_le_add (add_le_add hA hB) (mul_le_mul_of_nonneg_left hC (sq_nonneg s)))
    simp only [Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun z _ => sum_le_sum fun x _ => sum_le_sum fun a _ =>
      sum_le_sum fun Y _ => point_bound _ _ ?_
    intro hx
    exact hcover x a Y z (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx)
  have he : s^2 = r/64 := by unfold s; rw [div_pow,Real.sq_sqrt hr.le]; norm_num
  rw [he] at hu
  apply le_of_mul_le_mul_left _ (by positivity : 0 < s * (S.card:ℝ)*3^h)
  change s*S.card*3^h*P ≤ _
  refine (le_trans (le_of_eq ?_) hu).trans_eq ?_
  · ring
  · unfold M s
    rw [show r/64 = (√r)^2/64 by rw [Real.sq_sqrt hr.le]]
    ring

end MiMC.Envelope.Heat
end
