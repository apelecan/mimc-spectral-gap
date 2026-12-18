import Mathlib.Algebra.BigOperators.Field
import ColCountA
import CoreA
import Mathlib.Tactic.Ring

/-! # Column correlation on the rectangular table -/
open Equiv Finset
noncomputable section
namespace MiMC.Envelope
open ColCount

variable {α : Type} [Fintype α] [DecidableEq α] {b t : ℕ}
    {f : (Fin b ⊕ Fin t → α) → ℝ} {c : ℝ}
local notation "q" => Fintype.card α

omit [Fintype α] in
private lemma labels_count (Y : Fin b → α) (X : Fin t → α) (π : Perm α)
    (hx : Function.Injective (Sum.elim Y X))
    (hy : Function.Injective (Sum.elim Y (π ∘ X))) :
    (labels π X).card ≤
      (univ.image (Sum.elim Y (π ∘ X)) \ univ.image (Sum.elim Y X)).card + t := by
  have hX := (Sum.elim_injective.mp hx).2.1
  unfold labels
  rw [← card_sdiff_add_card,card_image_of_injective _ hX,card_univ,Fintype.card_fin]
  apply Nat.add_le_add_right
  apply card_le_card
  intro z hz
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  refine mem_sdiff.mpr ⟨mem_image.mpr ⟨Sum.inr j,mem_univ _,rfl⟩,?_⟩
  intro hbad
  obtain ⟨i,hi,he⟩ := mem_image.mp hbad
  cases i with
  | inl i => exact (Sum.elim_injective.mp hy).2.2 i j he
  | inr i => exact hn (mem_image.mpr ⟨i,mem_univ _,he⟩)

private lemma col_point (hcoll : ∀ x, ¬Function.Injective x → f x = 0)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (hcor : ∀ x y, |relcor f x y| ≤ 2 * c ^ ((univ.image y \ univ.image x).card))
    (Y : Fin b → α) (X : Fin t → α) (π : Perm α) :
    relcor f (Sum.elim Y X) (Sum.elim Y (π ∘ X)) ≤ 2 * c⁻¹^t * weight c π X := by
  have hp : 0 ≤ 2 * c⁻¹^t * weight c π X := by unfold weight; split <;> positivity
  by_cases hx : Function.Injective (Sum.elim Y X)
  · by_cases hy : Function.Injective (Sum.elim Y (π ∘ X))
    · refine (le_abs_self _).trans ((hcor _ _).trans ?_)
      unfold weight
      rw [if_pos (Sum.elim_injective.mp hx).2.1]
      have h := pow_le_pow_of_le_one hc.le hc1 (labels_count Y X π hx hy)
      rw [pow_add] at h
      rw [inv_pow,mul_assoc,inv_mul_eq_div]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr h) (by norm_num)
    have hz (γ : Perm α) := hcoll (γ ∘ Sum.elim Y (π ∘ X)) (fun h => hy h.of_comp)
    simpa only [relcor,hz,mul_zero,sum_const_zero,zero_div] using hp
  have hz (γ : Perm α) := hcoll (γ ∘ Sum.elim Y X) (fun h => hx h.of_comp)
  simpa only [relcor,hz,zero_mul,sum_const_zero,zero_div] using hp

private lemma col_eq (W : Fin b × Bool → α) (π : Perm α) :
    PredictA.colMatch (EraseA.poolTable b t f) W π =
      ∑ X : Fin t → α, ∑ I : Fin b → Bool,
        relcor f (Sum.elim (fun a => W (a,I a)) X)
          (Sum.elim (fun a => W (a,I a)) (π ∘ X)) := by
  unfold PredictA.colMatch relcor
  simp only [← Finset.sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun X _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun I _ => sum_congr rfl fun γ _ => ?_
  have he (Z : Fin t → α) :
      EraseA.poolTable b t f (γ ∘ W) I (γ ∘ Z) =
      f (γ ∘ Sum.elim (fun a => W (a,I a)) Z) := by
    unfold EraseA.poolTable
    rw [Matrix.of_apply]
    congr 1
    funext j
    cases j <;> rfl
  rw [he,he]

theorem col_comb (hcoll : ∀ x, ¬Function.Injective x → f x = 0)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (hcor : ∀ x y, |relcor f x y| ≤ 2 * c ^ ((univ.image y \ univ.image x).card))
    (W : Fin b × Bool → α) (π : Perm α) :
    PredictA.colMatch (EraseA.poolTable b t f) W π ≤
      2 * (2:ℝ)^b * (c⁻¹ * (((univ.filter fun x => π x = x).card:ℝ)+2*t+q*c^2))^t := by
  rw [col_eq]
  refine (sum_le_sum fun X _ => sum_le_sum fun I _ =>
    col_point hcoll hc hc1 hcor (fun a => W (a,I a)) X π).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (weight_sum hc hc1 π t)
    (by positivity)) (by positivity)).trans_eq ?_
  unfold fixed
  rw [mul_pow]
  ring

end MiMC.Envelope
end
