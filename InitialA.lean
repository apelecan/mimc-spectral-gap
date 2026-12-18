import InitialAPath
import InitialASecant

/-!
# Initial spreading of the walk

After 2h steps the price of a specified endpoint is q⁻ʰ times at most
exp(20h²). Exceptional paths are counted by following each possible dual
vector. Ordinary paths are counted by interpolation at regular solutions.
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace MiMC.Envelope
namespace Initial
variable {h : ℕ}

lemma exp_bound (hh : 2 ≤ h) :
    (2*(h:ℝ))^(2*h) + 16^(Fintype.card (Col (2*h) h)) ≤ exp (20*(h:ℝ)^2) := by
  have h2 : 2 ≤ (h:ℝ) := by exact_mod_cast hh
  have h16 : (16:ℝ) ≤ exp (7/2) := by
    have hu : (3:ℝ)/2 ≤ exp (1/2) := by linarith [add_one_le_exp (1/2)]
    refine le_trans (by norm_num : (16:ℝ) ≤ (3/2:ℝ)^7) ((pow_le_pow_left₀ (by norm_num) hu 7).trans ?_)
    rw [← exp_nat_mul]
    norm_num
  let A := exp (20*(h:ℝ)^2-1)
  have ha : (2*(h:ℝ))^(2*h) ≤ A := by
    have hu : 2*(h:ℝ) ≤ exp (2*h) := by linarith [add_one_le_exp (2*h)]
    refine (pow_le_pow_left₀ (by positivity) hu _).trans ?_
    unfold A
    rw [← exp_nat_mul,exp_le_exp]
    push_cast
    nlinarith
  have hb : (16:ℝ)^(Fintype.card (Col (2*h) h)) ≤ A := by
    refine (pow_le_pow_left₀ (by norm_num) h16 _).trans ?_
    unfold A
    rw [← exp_nat_mul,exp_le_exp]
    simp only [Col,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    push_cast
    nlinarith
  refine (add_le_add ha hb).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
    (exp_pos _).le).trans ?_
  rw [← exp_add]
  apply le_of_eq
  congr 1
  ring

lemma path_count {α : Type} [Field α] [Fintype α] [DecidableEq α]
    (hq : Fintype.card α % 3 = 2) (x y : Fin h ↪ α) :
    #(univ.filter fun w => x.trans (walkPerm hq (2*h) w).toEmbedding = y) ≤
      ((2*h)^(2*h) + 16^(Fintype.card (Col (2*h) h))) * Fintype.card α^(5*h) := by
  let T := univ.filter fun w => x.trans (walkPerm hq (2*h) w).toEmbedding = y
  let E := univ.filter fun w : Fin (2*h) → KeyA α => exceptional hq x w
  let R := T.filter fun w => ¬ exceptional hq x w
  have he : #E ≤ (2*h)^(2*h) * Fintype.card α^(5*h) := by
    refine (exceptional_count hq (2*h) x).trans ?_
    rw [mul_pow,← pow_mul,mul_left_comm,← pow_add,show h + 2*(2*h) = 5*h by ring]
  have hr : #R ≤ 16^(Fintype.card (Col (2*h) h)) * Fintype.card α^(5*h) := by
    rw [← card_image_of_injective R (record_injective hq x)]
    refine (secant_count x y _ ?_ ?_).trans ?_
    · intro v hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      exact record_valid hq x y w (mem_filter.mp (mem_filter.mp hw).1).2
    · intro v hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      exact no_relation hq x w (mem_filter.mp hw).2
    · have hcard : Fintype.card (Col (2*h) h) - Fintype.card (Row (2*h) h) = 5*h := by
        simp only [Col,Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
        apply Nat.sub_eq_of_eq_add
        ring
      rw [hcard]
  have hsub : T ⊆ E ∪ R := by
    intro w hw
    by_cases hw' : exceptional hq x w
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hw'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,hw'⟩)
  rw [add_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add he hr))

end Initial

open Initial in
theorem initialA {α : Type} [Field α] [Fintype α] [DecidableEq α] {h : ℕ}
    (hq : Fintype.card α % 3 = 2) (hh : 2 ≤ h)
    (_hu : 10*h ≤ Fintype.card α) (x y : Fin h ↪ α) :
    kernelA hq (2*h) x y ≤ Real.exp (20*(h:ℝ)^2)/(Fintype.card α:ℝ)^h := by
  have hq0 : 0 < (Fintype.card α:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : Fintype.card (Fin (2*h) → KeyA α) = Fintype.card α^(5*h+h) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    have hk : Fintype.card (KeyA α) = Fintype.card α ^ 3 := by
      simp only [KeyA,Fintype.card_prod]
      ring
    rw [hk,← pow_mul,show 3*(2*h)=5*h+h by ring]
  have he := Nat.cast_le (α:=ℝ) |>.mpr (path_count hq x y)
  push_cast at he
  rw [kernel_count,hcard,Nat.cast_pow,pow_add,← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  exact he.trans (mul_le_mul_of_nonneg_right (exp_bound hh) (by positivity))

end MiMC.Envelope
