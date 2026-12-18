import TentACommon
open Finset Real
open scoped Classical
noncomputable section
namespace MiMC.Envelope.Tent
variable {A B : Type} [Fintype A] [Fintype B]
def supp (f : A → ℝ) := univ.filter (fun x => f x ≠ 0)
def energy (f : A → ℝ) := ∑ x, f x ^ 2

lemma mem_supp {f : A → ℝ} {x : A} : x ∈ supp f ↔ f x ≠ 0 := by simp [supp]

def push (proj : A → B) (f : A → ℝ) (y : B) :=
  √(∑ x ∈ univ.filter (fun x => proj x = y), f x ^ 2)

theorem push_energy (proj : A → B) (f : A → ℝ) : energy (push proj f) = energy f := by
  unfold energy push
  simp_rw [sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  exact sum_fiberwise _ _ _

theorem push_card (proj : A → B) (f : A → ℝ) :
    (supp (push proj f)).card ≤ (supp f).card := by
  refine le_trans (card_le_card ?_) (show ((supp f).image proj).card ≤ _ from card_image_le)
  intro y hy
  by_contra ht
  apply mem_supp.mp hy
  unfold push
  have h : (∑ x ∈ univ.filter (fun x => proj x = y), f x ^ 2) = 0 := by
    apply sum_eq_zero
    intro x hx
    have hf : f x = 0 := by
      by_contra hh
      exact ht (mem_image.mpr ⟨x,mem_supp.mpr hh,(mem_filter.mp hx).2⟩)
    simp [hf]
  rw [h,sqrt_zero]

theorem push_corr (proj : A → B) (f : A → ℝ) (u : Equiv.Perm A) (v : Equiv.Perm B)
    (hp : ∀ x, proj (u x) = v (proj x)) :
    (∑ x, f (u x) * f x) ≤ ∑ y, push proj f (v y) * push proj f y := by
  rw [← sum_fiberwise univ proj (fun x => f (u x) * f x)]
  refine sum_le_sum fun y _ => ?_
  let T := fun y => univ.filter (fun x => proj x = y)
  have he : (∑ x ∈ T (v y), f x ^ 2) = ∑ x ∈ T y, f (u x) ^ 2 := by
    unfold T
    rw [sum_filter,sum_filter,← Equiv.sum_comp u (fun x => if proj x = v y then f x ^ 2 else 0)]
    simp only [hp,v.apply_eq_iff_eq]
  change _ ≤ √(∑ x ∈ T (v y), f x ^ 2) * √(∑ x ∈ T y, f x ^ 2)
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  exact sum_mul_sq_le_sq_mul_sq _ (fun x => f (u x)) f

end MiMC.Envelope.Tent
end
