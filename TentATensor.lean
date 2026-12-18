import TentAPush
import Mathlib.Algebra.BigOperators.Field
open Finset
open scoped Classical
noncomputable section
namespace MiMC.Envelope.Tent
variable {A : Type} [Fintype A] [AddCommGroup A] {h : ℕ}

def corr (f : A → ℝ) (z : A) := ∑ x, f (x+z)*f x
def delta (f : A → ℝ) (z : A) := ∑ x, (f (x+z)-f x)^2

lemma delta_eq (f : A → ℝ) (z : A) : delta f z = 2*energy f - 2*corr f z := by
  have h : (∑ x, f (x+z)^2) = energy f := Equiv.sum_comp (Equiv.addRight z) (fun x => f x^2)
  simp only [delta,corr,energy,sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,h]
  ring

lemma corr_neg (f : A → ℝ) (z : A) : corr f (-z) = corr f z := by
  unfold corr
  rw [← Equiv.sum_comp (Equiv.addRight z) (fun x => f (x + -z) * f x)]
  simp [mul_comm]

def level (h : ℕ) := (1:ℝ)-1/(4*h)

lemma level_pos (hh : 1 ≤ h) : 0 ≤ level h := by
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  unfold level
  exact sub_nonneg.mpr (div_le_self zero_le_one (by linarith))

lemma level_pow (hh : 1 ≤ h) : (1/2:ℝ) ≤ (level h ^ 2) ^ h := by
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have h0 : 0 < (h:ℝ) := by linarith
  have hz : -2 ≤ -(1/(4*(h:ℝ))) := by have := level_pos hh; unfold level at this; linarith
  unfold level
  rw [← pow_mul,sub_eq_add_neg]
  refine le_trans (le_of_eq ?_) (one_add_mul_le_pow hz (2*h))
  push_cast
  field_simp
  ring

def Nice (h : ℕ) (S : Finset A) (f : A → ℝ) :=
  (∀ x, 0 ≤ f x) ∧ energy f = 1 ∧ ∀ z ∈ S, level h ≤ corr f z

lemma normalize {S : Finset A} (hh : 1 ≤ h) (f : A → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hp : 0 < energy f) (hd : ∀ z ∈ S, 2*h*delta f z ≤ energy f) :
    ∃ g : A → ℝ, Nice h S g ∧ (supp g).card ≤ (supp f).card := by
  let g := fun x => f x / Real.sqrt (energy f)
  refine ⟨g,⟨fun x => div_nonneg (hf x) (Real.sqrt_nonneg _),?_,?_⟩,?_⟩
  · simp only [g,energy,div_pow,← sum_div]
    change energy f / Real.sqrt (energy f) ^ 2 = 1
    rw [Real.sq_sqrt hp.le,div_self hp.ne']
  · intro z hz
    have he : corr g z = corr f z / energy f := by
      simp only [corr,g,div_mul_div_comm,← sq,Real.sq_sqrt hp.le,← sum_div]
    rw [he,level]
    have H := hd z hz
    rw [delta_eq] at H
    have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
    field_simp
    linarith
  apply card_le_card
  intro x hx
  rw [mem_supp] at *
  intro h0
  exact hx (by simp [g,h0])

def pair (f : A → ℝ) (x : A × A) := f x.1 * f x.2

omit [AddCommGroup A] in
lemma pair_card (f : A → ℝ) : (supp (pair f)).card ≤ (supp f).card ^ 2 := by
  rw [sq,← card_product]
  apply card_le_card
  intro x hx
  simp only [mem_supp,mem_product,pair,mul_ne_zero_iff] at *
  exact hx

omit [AddCommGroup A] in
lemma pair_energy (f : A → ℝ) : energy (pair f) = energy f ^ 2 := by
  unfold energy
  rw [Fintype.sum_prod_type,sq (∑ x, f x ^ 2),sum_mul]
  simp only [pair,mul_pow,mul_sum]

lemma pair_corr (f : A → ℝ) (x y : A) : corr (pair f) (x,y) = corr f x * corr f y := by
  unfold corr
  rw [Fintype.sum_prod_type,sum_mul]
  simp only [pair,Prod.fst_add,Prod.snd_add,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {α E : Type} [Field α] [Fintype α] [Field E] [Fintype E] [Algebra α E]
    {ζ : E} {s N : ℕ}
def proj (α : Type) [Field α] [Algebra α E] (ζ : E) (x : α × α) :=
  algebraMap α E x.1 + ζ * algebraMap α E x.2

theorem orient (hz : ζ ^ 2 = -1-ζ) (hh : 1 ≤ h) {S : Finset α}
    {f : α → ℝ} (hf : Nice h S f) (z : α) (hs : z ∈ S)
    (a : E) (ha : a = 1 ∨ a = ζ ∨ a = ζ ^ 2) :
    level h ^ 2 ≤ corr (push (proj α ζ) (pair f)) (a * algebraMap α E z) := by
  have h0 : level h ≤ corr f 0 := by
    have he : corr f 0 = energy f := by simp [corr,energy,sq]
    rw [he,hf.2.1,level]
    exact sub_le_self _ (by positivity)
  have hp : level h ≤ corr f z := hf.2.2 _ hs
  have hneg : level h ≤ corr f (-z) := by rw [corr_neg]; exact hp
  obtain ⟨x,y,hx,hy,hxy⟩ : ∃ x y : α, level h ≤ corr f x ∧ level h ≤ corr f y ∧
      proj α ζ (x,y) = a * algebraMap α E z := by
    rcases ha with rfl|rfl|rfl
    · exact ⟨z,0,hp,h0,by simp [proj]⟩
    · exact ⟨0,z,h0,hp,by simp [proj]⟩
    exact ⟨-z,-z,hneg,hneg,by simp [proj,hz]; ring⟩
  rw [sq]
  refine (mul_le_mul hx hy (level_pos hh) ((level_pos hh).trans hx)).trans ?_
  rw [← pair_corr,← hxy]
  apply push_corr (proj α ζ) (pair f) (Equiv.addRight (x,y)) (Equiv.addRight (proj α ζ (x,y)))
  intro t
  simp [proj]
  ring

theorem tensor (hz : ζ ^ 2 = -1-ζ) (hh : 1 ≤ h) {S : Finset α} (hs : s ≤ S.card)
    {f : α → ℝ} (hf : Nice h S f) (hN : (supp f).card ^ 2 ≤ N) :
    HasTent α E ζ h s (N ^ h) := by
  let g := push (proj α ζ) (pair f)
  let ψ := fun y : Fin h → E => ∏ i, g (y i)
  have hg : energy g = 1 := by
    unfold g
    rw [push_energy,pair_energy,hf.2.1,one_pow]
  have hp : ∀ y, 0 ≤ g y := fun _ => Real.sqrt_nonneg _
  refine ⟨S,ψ,hs,fun y => prod_nonneg (fun _ _ => hp _),?_,?_,?_⟩
  · unfold ψ
    simp_rw [← prod_pow]
    rw [← Fintype.sum_pow (fun x => g x ^ 2)]
    exact (congrArg (· ^ h) hg).trans (one_pow _)
  · intro a ha z hS
    refine (level_pow hh).trans ?_
    unfold ψ
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => g (x+a i * algebraMap α E z) * g x)]
    have hc : (level h ^ 2) ^ h = ∏ _ : Fin h, level h ^ 2 := by simp
    rw [hc]
    exact prod_le_prod (fun _ _ => sq_nonneg _) fun i _ => orient hz hh hf z hS _ (ha i)
  · have hc : (supp g).card ≤ N := (push_card _ _).trans ((pair_card f).trans hN)
    change (supp ψ).card ≤ _
    refine le_trans (card_le_card ?_) (show (Fintype.piFinset (fun _ : Fin h => supp g)).card ≤ _
      from by rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]; exact Nat.pow_le_pow_left hc h)
    intro x hx
    refine Fintype.mem_piFinset.mpr (fun i => mem_supp.mpr (fun he => ?_))
    exact mem_supp.mp hx (prod_eq_zero (mem_univ i) he)

end MiMC.Envelope.Tent
end
