import IncLocalA

/-!
# Multiplicities from the lowest perturbation coefficient

Swapping the two variables of the norm polynomial lets us extract one
ordinary polynomial in the curve parameter. At each center its root
multiplicity counts the branches captured there.
-/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace MiMC.Envelope.IncA
variable {S : Type} [CommRing S]

def transposeP : (S[X])[X] →+* (S[X])[X] :=
  eval₂RingHom (mapRingHom (C : S →+* S[X])) (C X)

lemma coeff_swap (J : (S[X])[X]) (i j : ℕ) :
    ((transposeP J).coeff i).coeff j = (J.coeff j).coeff i := by
  induction J using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial n u =>
    rw [← C_mul_X_pow_eq_monomial, map_mul,map_pow]
    have hc : transposeP (C u) = u.map C := by simp [transposeP]
    have hx : transposeP (X : (S[X])[X]) = C X := by simp [transposeP]
    rw [hc,hx,← map_pow,coeff_mul_C, coeff_map, coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp

lemma trans_degree (J : (S[X])[X]) :
    (transposeP J).trailingCoeff.natDegree ≤ J.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [trailingCoeff,coeff_swap,coeff_eq_zero_of_natDegree_lt hn,coeff_zero]

def atCenter (a : S) : S[X] →+* PowerSeries S :=
  eval₂RingHom PowerSeries.C (PowerSeries.X + PowerSeries.C a)

lemma atCenter_eq (a : S) (P : S[X]) :
    atCenter a P = ((P.comp (X + C a) : S[X]) : PowerSeries S) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_comp, Polynomial.coe_add,hp,hq]
  | monomial n u =>
    rw [← C_mul_X_pow_eq_monomial, map_mul,map_pow]
    simp [atCenter]

lemma atCenter_ne (a : S) {P : S[X]} (hp : P ≠ 0) : atCenter a P ≠ 0 := by
  rw [atCenter_eq]
  intro h
  have he : P.comp (X + C a) = 0 := coe_injective S (by simpa using h)
  have h1 := congrArg (fun q : S[X] => q.comp (X - C a)) he
  simp [comp_assoc] at h1
  exact hp h1

lemma multiplicity_lb (a : S) {P : S[X]} (hp : P ≠ 0) {n : ℕ}
    (hd : PowerSeries.X^n ∣ atCenter a P) : n ≤ P.rootMultiplicity a := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  by_contra! he
  have hb := PowerSeries.X_pow_dvd_iff.mp hd _ he
  rw [atCenter_eq,coeff_coe] at hb
  have hz := trailingCoeff_eq_zero.mp (show (P.comp (X + C a)).trailingCoeff = 0 from hb)
  exact atCenter_ne a hp (by rw [atCenter_eq,hz];simp)

lemma map_transpose (a : S) (J : (S[X])[X]) :
    (transposeP J).map (atCenter a) =
    eval₂ (mapRingHom PowerSeries.C) (C (PowerSeries.X + PowerSeries.C a)) J := by
  have he : (mapRingHom (atCenter a)).comp transposeP =
      eval₂RingHom (mapRingHom PowerSeries.C) (C (PowerSeries.X + PowerSeries.C a)) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [transposeP,Polynomial.map_map]
      congr 1
      ext x : 1; simp [atCenter]
    simp [transposeP,atCenter]
  exact DFunLike.congr_fun he J

variable [IsDomain S]

lemma trail_prod {A : Type} (F : A → S[X]) (s : Finset A) :
    (∏ i ∈ s, F i).trailingCoeff = ∏ i ∈ s, (F i).trailingCoeff := by
  induction s using Finset.induction_on with
  | empty => simp [trailingCoeff,natTrailingDegree]
  | @insert a s ha ih => rw [prod_insert ha,prod_insert ha,trailingCoeff_mul,ih]

lemma count_trailing {A : Type} [Fintype A] (J : (S[X])[X]) (a : S)
    (F : A → (PowerSeries S)[X]) (bad : A → Prop) [DecidablePred bad]
    (hn : ∀ i, F i ≠ 0) (hp : (transposeP J).map (atCenter a) = ∏ i, F i)
    (hb : ∀ i, bad i → PowerSeries.X ∣ (F i).trailingCoeff) :
    #(univ.filter bad) ≤ (transposeP J).trailingCoeff.rootMultiplicity a := by
  have hne : (transposeP J).trailingCoeff ≠ 0 := by
    intro he
    rw [trailingCoeff_eq_zero.mp he,Polynomial.map_zero] at hp
    exact (prod_ne_zero_iff.mpr fun i _ => hn i) hp.symm
  apply multiplicity_lb a hne
  rw [← trail_map _ _ (atCenter_ne a hne),hp,trail_prod]
  rw [← Finset.prod_const]
  refine dvd_trans (prod_dvd_prod_of_dvd _ (fun i => (F i).trailingCoeff) ?_)
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
  exact fun i hi => hb i (mem_filter.mp hi).2

lemma sum_mult_le {A : Type} [Fintype A] (f : A → S) (hf : Function.Injective f) (P : S[X]) :
    ∑ a, P.rootMultiplicity (f a) ≤ P.natDegree := by
  let t := univ.image f
  have hs := Multiset.sum_count_eq_card
    (s := t ∪ P.roots.toFinset) (m := P.roots) (by
      intro x hx; exact mem_union.mpr (Or.inr (Multiset.mem_toFinset.mpr hx)))
  have he : ∑ a, P.rootMultiplicity (f a) = ∑ x ∈ t, Multiset.count x P.roots := by
    rw [show t = _ from rfl,Finset.sum_image hf.injOn]
    simp only [count_roots]
  rw [he]
  exact (Finset.sum_le_sum_of_subset (subset_union_left (s₁ := t)
    (s₂ := P.roots.toFinset))).trans (hs.le.trans (card_roots' P))

end MiMC.Envelope.IncA
end
