import KernelA
import PredictAPosterior
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset

/-!
# Posterior moments from a heat bound

Group the first samples by their answers on the distinct revealed locations.
Each group pays at most one copy of the unconditional joint bound. A count
of subsets of fresh agreements then gives a factorial moment, which controls
all lower ordinary moments.
-/

open Finset Equiv
noncomputable section
namespace MiMC.Envelope
open PredictA
namespace Posterior

variable {Ω α M : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype M]

def known (W : M → α) := univ.image W
def fresh (σ : Ω → Perm α) (W : M → α) (a b : Ω) :=
  (known W)ᶜ.filter (fun x => σ a x = σ b x)

omit [Fintype Ω] in
lemma agree_le (σ : Ω → Perm α) (W : M → α) (a b : Ω) :
    agree σ a b ≤ (known W).card + (fresh σ W a b).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  by_cases h : x ∈ known W
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr h, (mem_filter.mp hx).2⟩)

lemma reveal (σ : Ω → Perm α) (W : M → α) (F : Ω → Ω → ℝ) {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ a, (∑ b ∈ fiber σ W a, F a b) / Fintype.card Ω ≤ B) :
    postMean σ W F ≤ (Fintype.card α:ℝ) ^ (known W).card * B := by
  let g : Ω → (↥(known W) → α) := fun a x => σ a x
  have hf (a : Ω) : fiber σ W a = univ.filter (fun b => g b = g a) := by
    ext b
    simp only [fiber, mem_filter, mem_univ, true_and]
    constructor
    · intro he
      funext x
      obtain ⟨x,hx⟩ := x
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact congrFun he i
    · intro he
      funext i
      exact congrFun he ⟨W i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  unfold postMean
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ a, B / (fiber σ W a).card := by
      apply sum_le_sum
      intro a _
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right (h a) (Nat.cast_nonneg _)
    _ ≤ ∑ _ : (↥(known W) → α), B := by
      rw [← Finset.sum_fiberwise univ g]
      apply sum_le_sum
      intro y _
      let s := univ.filter (fun a => g a = y)
      calc
        _ = ∑ _a ∈ s, B / s.card := by
          refine sum_congr rfl fun a ha => ?_
          rw [hf, (mem_filter.mp ha).2]
        _ ≤ B := by
          rw [sum_const, nsmul_eq_mul]
          by_cases hs : (s.card:ℝ) = 0
          · simpa [hs] using hB
          · rw [mul_div_cancel₀ _ hs]
    _ = _ := by simp

omit [Fintype α] in
lemma fiber_pos (σ : Ω → Perm α) (W : M → α) (a : Ω) :
    0 < ((fiber σ W a).card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

omit [Fintype Ω] in
private lemma affine_mean {s : Finset Ω} (hs : 0 < (s.card:ℝ)) {F G : Ω → ℝ}
    {A B : ℝ} (h : ∀ a, F a ≤ A + B * G a) :
    (∑ a ∈ s, F a) / s.card ≤ A + B * ((∑ a ∈ s, G a) / s.card) := by
  refine (div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) hs.le).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum, add_div,
    mul_div_cancel_left₀ _ hs.ne', mul_div_assoc]

omit [Fintype α] in
lemma affine [Nonempty Ω] (σ : Ω → Perm α) (W : M → α) {F G : Ω → Ω → ℝ}
    {A B : ℝ} (h : ∀ a b, F a b ≤ A + B * G a b) :
    postMean σ W F ≤ A + B * postMean σ W G := by
  unfold postMean
  rw [← Finset.card_univ]
  apply affine_mean (by simp [Fintype.card_pos])
  intro a
  exact affine_mean (fiber_pos σ W a) (h a)

variable {H l : ℕ} {B : ℝ} (σ : Ω → Perm α)
  (hs : ∀ x y : Fin H ↪ α,
    ((univ.filter fun b => x.trans (σ b).toEmbedding = y).card:ℝ) /
      Fintype.card Ω ≤ B)

include hs in
lemma joint (W : M → α) (hl : (known W).card + l = H) (a : Ω)
    (S : Finset α) (hS : S ∈ ((known W)ᶜ).powersetCard l) :
    (((fiber σ W a).filter fun b => S ⊆ fresh σ W a b).card:ℝ) /
      Fintype.card Ω ≤ B := by
  obtain ⟨hS1,hS2⟩ := mem_powersetCard.mp hS
  have hdis : Disjoint (known W) S :=
    disjoint_left.mpr fun _ hx hxs => (mem_compl.mp (hS1 hxs)) hx
  let T := known W ∪ S
  have hT : Fintype.card (↥T) = H := by
    rw [Fintype.card_coe, card_union_of_disjoint hdis, hS2, hl]
  let x : Fin H ↪ α := (Fintype.equivFinOfCardEq hT).symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ T))
  refine le_trans ?_ (hs x (x.trans (σ a).toEmbedding))
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b hb
  obtain ⟨hb,hsb⟩ := mem_filter.mp hb
  apply mem_filter.mpr
  refine ⟨mem_univ _, Function.Embedding.ext fun i => ?_⟩
  change σ b (x i) = σ a (x i)
  have hi : x i ∈ T := ((Fintype.equivFinOfCardEq hT).symm i).property
  rcases mem_union.mp hi with h | h
  · obtain ⟨j, _, hj⟩ := mem_image.mp h
    rw [← hj]
    exact congrFun (mem_filter.mp hb).2 j
  · exact (mem_filter.mp (hsb h)).2.symm

omit [Fintype Ω] in
lemma count_subsets (W : M → α) (a b : Ω) (l : ℕ) :
    ((fresh σ W a b).card.choose l : ℝ) =
      ∑ S ∈ ((known W)ᶜ).powersetCard l, if S ⊆ fresh σ W a b then (1:ℝ) else 0 := by
  rw [← sum_filter]
  have hf : (((known W)ᶜ).powersetCard l).filter (· ⊆ fresh σ W a b) =
      (fresh σ W a b).powersetCard l := by
    ext S
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,
      fun h => ⟨⟨h.1.trans (filter_subset _ _), h.2⟩, h.1⟩⟩
  rw [hf, sum_const, nsmul_eq_mul, card_powersetCard, mul_one]

include hs in
lemma descending (W : M → α) (hl : (known W).card + l = H) (hB : 0 ≤ B) :
    postMean σ W (fun a b => ((fresh σ W a b).card.descFactorial l : ℝ)) ≤
      (Fintype.card α:ℝ)^H * B := by
  let D := ((known W)ᶜ : Finset α).card
  have hj (a : Ω) : (∑ b ∈ fiber σ W a, ((fresh σ W a b).card.choose l : ℝ)) /
      Fintype.card Ω ≤ (D.choose l:ℝ) * B := by
    simp_rw [count_subsets]
    rw [sum_comm, Finset.sum_div]
    refine le_trans (b := ∑ _S ∈ ((known W)ᶜ).powersetCard l, B) ?_ ?_
    · apply sum_le_sum
      intro S hS
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact joint σ hs W hl a S hS
    · rw [sum_const, nsmul_eq_mul, card_powersetCard]
  have hdesc (a : Ω) :
      (∑ b ∈ fiber σ W a, ((fresh σ W a b).card.descFactorial l : ℝ)) /
        Fintype.card Ω ≤ (Fintype.card α:ℝ)^l * B := by
    have hfac : (l.factorial:ℝ) * (D.choose l:ℝ) ≤ (Fintype.card α:ℝ)^l := by
      exact_mod_cast (show l.factorial * D.choose l ≤ (Fintype.card α)^l by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (card_le_univ _) _))
    simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      ← Finset.mul_sum, mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left (hj a) (Nat.cast_nonneg l.factorial)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hfac hB
  refine (reveal σ W _ (by positivity) hdesc).trans ?_
  rw [← mul_assoc, ← pow_add, hl]

lemma power {d A t : ℕ} {L : ℝ} (hL : 0 < L) (hA : (A:ℝ) + l ≤ L) (ht : t ≤ l) :
    ((A:ℝ) + d)^t ≤ (4*L)^t + ((4*L)^t / L^l) * (d.descFactorial l:ℝ) := by
  by_cases hd : (d:ℝ) ≤ 3*L
  · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity)
      (by linarith [Nat.cast_nonneg (α:=ℝ) l]) t) (by positivity)
  let r : ℝ := ((d+1-l:ℕ):ℝ)
  have e : (d:ℝ) ≤ r + l := by unfold r; exact_mod_cast (by omega : d ≤ d+1-l+l)
  have hr : L ≤ r := by linarith [Nat.cast_nonneg (α:=ℝ) A]
  have hx : (A:ℝ)+d ≤ 4*r := by linarith
  have hl : r^l ≤ (d.descFactorial l:ℝ) := by
    unfold r
    exact_mod_cast Nat.pow_sub_le_descFactorial d l
  apply le_add_of_nonneg_of_le (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (4*r)^t * L^l :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx _) (by positivity)
    _ = (4*L)^t * (r^t * L^(l-t)) := by
      rw [show L^l = L^t * L^(l-t) by rw [← pow_add, Nat.add_sub_of_le ht],
        ← mul_assoc, ← mul_pow, show 4*r*L = 4*L*r by ring, mul_pow (4*L), mul_assoc]
    _ ≤ (4*L)^t * (r^t * r^(l-t)) := by
      have hr' := hL.trans_le hr
      gcongr
    _ ≤ _ := by
      rw [← pow_add, Nat.add_sub_of_le ht]
      exact mul_le_mul_of_nonneg_left hl (by positivity)

end Posterior

theorem posteriorA {α : Type} [Field α] [Fintype α] [DecidableEq α]
    (hq : Fintype.card α % 3 = 2) {m H n : ℕ} {R L : ℝ}
    (_hm : 1 ≤ m) (hH : 2*m ≤ H) (hL : 1 ≤ L) (hHL : 2*(H:ℝ) ≤ L)
    (hR : 1 ≤ R) (hRL : R^H ≤ L^(H-m))
    (hk : ∀ x y : Fin H ↪ α, kernelA hq n x y ≤ (R/Fintype.card α)^H)
    (M : Type) [Fintype M] [DecidableEq M] (hM : Fintype.card M = m)
    (W : M → α) (t : ℕ) (ht : t ≤ m) :
    postMean (walkPerm hq n) W (fun a b => (agree (walkPerm hq n) a b : ℝ)^t) ≤
      (8*L)^t := by
  let σ := walkPerm hq n
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hA : (Posterior.known W).card ≤ m := card_image_le.trans (by rw [card_univ, hM])
  let l := H - (Posterior.known W).card
  have hl : (Posterior.known W).card + l = H := by unfold l; omega
  have htl : t ≤ l := by omega
  have hAL : ((Posterior.known W).card:ℝ) + l ≤ L := by
    rw [← Nat.cast_add, hl]
    linarith [Nat.cast_nonneg (α:=ℝ) H]
  have hs (x y : Fin H ↪ α) :
      ((univ.filter fun b => x.trans (σ b).toEmbedding = y).card:ℝ) /
        Fintype.card (Fin n → KeyA α) ≤ (R/Fintype.card α)^H := by
    rw [← kernel_count hq n]
    exact hk x y
  let F := fun a b => ((Posterior.fresh σ W a b).card.descFactorial l : ℝ)
  have hf : postMean σ W F ≤ L^l := by
    refine (Posterior.descending σ hs W hl (by positivity)).trans ?_
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero H (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]
    exact hRL.trans (pow_le_pow_right₀ hL (by omega))
  by_cases ht0 : t = 0
  · subst t
    simp only [pow_zero]
    simpa using (Posterior.affine σ W (F := fun _ _ => 1) (G := F)
      (A := 1) (B := 0) (by simp))
  refine (Posterior.affine σ W (G := F) (A := (4*L)^t) (B := (4*L)^t/L^l) ?_).trans ?_
  · intro a b
    refine le_trans ?_ (Posterior.power (d := (Posterior.fresh σ W a b).card) hL0 hAL htl)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Posterior.agree_le σ W a b
  · have hu := mul_le_mul_of_nonneg_left hf (show 0 ≤ (4*L)^t/L^l by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hu
    have h2 : (2:ℝ) ≤ 2^t := by
      simpa using pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) (show 1 ≤ t by omega)
    calc
      _ ≤ (4*L)^t + (4*L)^t := add_le_add_left hu _
      _ = 2 * (4*L)^t := by ring
      _ ≤ 2^t * (4*L)^t := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (8*L)^t := by rw [← mul_pow, show (2:ℝ)*(4*L) = 8*L by ring]

end MiMC.Envelope
