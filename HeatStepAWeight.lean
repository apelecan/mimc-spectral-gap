import HeatStepAWalk

/-! # Weighted incidence bounds on the two sides -/
open Finset Equiv Real
open scoped Classical
noncomputable section
namespace MiMC.Envelope.Heat

abbrev Gate (α E : Type) (h : ℕ) := Rows α h → Rots h → Offset E h → Prop

variable {α E : Type} [Field α] [Fintype α] [Field E] [Fintype E] {h : ℕ} {b : ℝ}

def mask (p : Prop) (u : ℝ) : ℝ := if p then u else 0

lemma sec_bound {I : Type} [Fintype I] (S : Finset I) (p : I → Prop) {n : ℕ}
    (hn : (univ.filter p).card ≤ n) (v : ℝ) (hv : 0 ≤ v) :
    (∑ i ∈ S, mask (p i) v) ≤ n * v := by
  unfold mask
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card (filter_subset_filter _ (subset_univ S))).trans hn)) hv

lemma sum_zlast {U V W T : Type} [Fintype U] [Fintype V] [Fintype W]
    (S : Finset T) (G : T → U → V → W → ℝ) :
    (∑ z ∈ S, ∑ x, ∑ a, ∑ Y, G z x a Y) = ∑ x, ∑ a, ∑ Y, ∑ z ∈ S, G z x a Y := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

omit [Field α] [Field E] in
lemma constant_bound (w : Rows α h → ℝ) (ψ : Offset E h → ℝ)
    (hew : (∑ x, w x ^ 2) ≤ b) (hψ : (∑ Y, ψ Y ^ 2) = 1) {u : ℝ} (hu : 0 ≤ u) :
    (∑ x, ∑ _a : Rots h, ∑ Y, u * (w x * ψ Y)^2) ≤ u * 3^h * b := by
  simp only [mul_pow,← mul_sum,hψ,mul_one,sum_const,nsmul_eq_mul,card_univ,
    Rots,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hew (by positivity)) hu

lemma left_change (ι : α →+* E) (ω : Fin 3 → E) (w : Rows α h → ℝ)
    (ψ : Offset E h → ℝ) (htw : transInv w) (A : Gate α E h) (z : α) :
    (∑ x, ∑ a, ∑ Y, mask (A x a Y) ((w x * ψ (Y + delta ι ω a z))^2)) =
      ∑ x, ∑ a, ∑ Y, mask (A (shift x z) a (Y - delta ι ω a z)) ((w x * ψ Y)^2) := by
  rw [← shift_sum (fun x => ∑ a, ∑ Y, mask (A x a Y) ((w x * ψ (Y + delta ι ω a z))^2)) z]
  refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  rw [htw]
  simpa only [Equiv.coe_addRight,add_sub_cancel_right] using
    Equiv.sum_comp (Equiv.addRight (delta ι ω a z))
      (fun Y => mask (A (shift x z) a (Y - delta ι ω a z)) ((w x * ψ Y)^2))

lemma left_bound (ι : α →+* E) (ω : Fin 3 → E) (S : Finset α)
    (w : Rows α h → ℝ) (ψ : Offset E h → ℝ)
    (htw : transInv w) (hew : (∑ x, w x^2) ≤ b) (hψ : (∑ y, ψ y^2) = 1)
    (A : Gate α E h) (ha : ∀ u a W, (univ.filter fun z : α =>
      A (shift u z) a (W - delta ι ω a z)).card ≤ 3*h) :
    (∑ z ∈ S, ∑ x, ∑ a, ∑ Y, mask (A x a Y) ((w x * ψ (Y + delta ι ω a z))^2)) ≤
      ((3*h:ℕ):ℝ) * 3^h * b := by
  simp_rw [left_change ι ω w ψ htw A]
  rw [sum_zlast]
  refine le_trans ?_ (constant_bound w ψ hew hψ (by positivity))
  exact sum_le_sum fun x _ => sum_le_sum fun a _ => sum_le_sum fun Y _ =>
    sec_bound S _ (ha x a Y) _ (sq_nonneg _)

omit [Field E] in
lemma right_change (hq : Fintype.card α % 3 = 2)
    (f : Rows α h → ℝ) (ψ : Offset E h → ℝ) (htf : transInv f) (B : Gate α E h) (t : α) :
    (∑ x, ∑ a, ∑ Y, mask (B x a Y) ((f (cube hq x) * ψ Y)^2)) =
      ∑ x, ∑ Y, ∑ a, mask (B (root hq (shift x t)) a Y) ((f x * ψ Y)^2) := by
  rw [← root_sum hq (fun x => ∑ a, ∑ Y, mask (B x a Y) ((f (cube hq x) * ψ Y)^2))]
  simp_rw [cube_root]
  rw [← shift_sum (fun x => ∑ a, ∑ Y, mask (B (root hq x) a Y) ((f x * ψ Y)^2)) t]
  refine sum_congr rfl fun x _ => ?_
  rw [htf,sum_comm]

omit [Field E] in
lemma right_bound (hq : Fintype.card α % 3 = 2)
    (f : Rows α h → ℝ) (ψ : Offset E h → ℝ)
    (htf : transInv f) (hef : (∑ x, f x^2) ≤ b) (hψ : (∑ y, ψ y^2) = 1)
    (B : Gate α E h) {d : ℕ} (hb : ∀ v Y, (univ.filter fun p : α × Rots h =>
      B (root hq (shift v p.1)) p.2 Y).card ≤ 3^h*d) :
    (Fintype.card α:ℝ) * (∑ x, ∑ a, ∑ Y, mask (B x a Y) ((f (cube hq x) * ψ Y)^2)) ≤
      (3:ℝ)^h * d * b := by
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  conv_lhs => enter [2,t]; rw [right_change hq f ψ htf B t]
  rw [sum_comm]
  calc
    _ ≤ ∑ x, ∑ Y, ((3^h*d:ℕ):ℝ) * (f x * ψ Y)^2 := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun Y _ => ?_
      have hu := sec_bound univ _ (hb x Y) ((f x*ψ Y)^2) (sq_nonneg _)
      rw [Fintype.sum_prod_type] at hu
      exact hu
    _ ≤ _ := by
      simp only [mul_pow,← mul_sum,hψ,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left hef (by positivity)

end MiMC.Envelope.Heat
end
