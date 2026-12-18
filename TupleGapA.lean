import GapA
import RelCorA

/-!
# Passing from the Dirichlet gap to two rounds on ordered tuples
The symmetrized step is the two-round operator composed with its adjoint.
Lifting a tuple function to permutations preserves the Rayleigh quotient.
Cauchy–Schwarz then gives the desired bound for the original operator.
-/
open Finset Equiv
noncomputable section
namespace MiMC.Envelope
variable {α : Type} [Field α] [Fintype α] {k : ℕ}

theorem twoRounds_symmetrized (hq : Fintype.card α % 3 = 2) (F : Perm α → ℝ) :
    (∑ u : α × α, ∑ v : α × α, F ((twoRounds hq v)⁻¹ * twoRounds hq u)) =
    (Fintype.card α:ℝ) * ∑ w, F (cubicStep hq w) := by
  have hkey (a b c d : α) : (twoRounds hq (c,d))⁻¹ * twoRounds hq (a,b) =
      cubicStep hq (a,b-d,-c) := by
    have h (z : α) : (Equiv.addRight z)⁻¹ = Equiv.addRight (-z) := by ext; rfl
    have ht : (Equiv.addRight (-d) * Equiv.addRight b) = Equiv.addRight (b-d) := by
      ext x; change x + b + -d = x + (b-d); rw [add_assoc,sub_eq_add_neg]
    simp only [twoRounds,cubicRound,cubicStep,mul_inv_rev,h,mul_assoc,inv_mul_cancel_left]
    rw [← mul_assoc (Equiv.addRight (-d)) (Equiv.addRight b),ht]
  simp only [Fintype.sum_prod_type,hkey]
  have he (a b : α) : (∑ c : α, ∑ d : α, F (cubicStep hq (a,b-d,-c))) =
      ∑ c : α, ∑ d : α, F (cubicStep hq (a,c,d)) := by
    rw [sum_comm]
    refine Fintype.sum_equiv (Equiv.subLeft b) _ _ ?_
    intro d
    exact Equiv.sum_comp (Equiv.neg α) (fun c => F (cubicStep hq (a,b-d,c)))
  simp only [he,sum_const,card_univ,nsmul_eq_mul,← mul_sum]

namespace TupleGap
variable [DecidableEq α]

omit [Field α] in
private lemma slots (i : Fin k ↪ α) (F : (Fin k ↪ α) → ℝ) :
    (Fintype.card (Fin k ↪ α):ℝ) * (∑ σ : Perm α, F (post (Fin k) σ i)) =
      (Fintype.card (Perm α) : ℝ) * ∑ x, F x := by
  have hu (j : Fin k ↪ α) :
      (∑ σ : Perm α, F (post (Fin k) σ i)) = ∑ σ : Perm α, F (post (Fin k) σ j) := by
    obtain ⟨p,hp⟩ := perm_transitiveA i j
    have h : j = post (Fin k) p i := Function.Embedding.ext (fun x => congrFun hp.symm x)
    rw [h]
    exact (Equiv.sum_comp (Equiv.mulRight p) (fun σ : Perm α => F (post (Fin k) σ i))).symm
  calc
    _ = ∑ _j : Fin k ↪ α, ∑ σ : Perm α, F (post (Fin k) σ i) := by
      rw [sum_const,card_univ,nsmul_eq_mul]
    _ = ∑ j : Fin k ↪ α, ∑ σ : Perm α, F (post (Fin k) σ j) := sum_congr rfl fun j _ => hu j
    _ = _ := by
      rw [sum_comm]
      simp only [Equiv.sum_comp,sum_const,card_univ,nsmul_eq_mul]

omit [Field α] in
private lemma dir_formula {W : Type} [Fintype W] [Nonempty W] (P : W → Perm α) (f : Perm α → ℝ) :
    dir P f = sqmass f - (∑ w, ∑ σ, f (P w * σ) * f σ)/Fintype.card W := by
  have he (w : W) : (∑ σ, f (P w * σ) ^ 2) = ∑ σ, f σ ^ 2 :=
    Equiv.sum_comp (Equiv.mulLeft (P w)) (fun σ => f σ ^ 2)
  simp only [dir,sqmass,sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,he,
    sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

private lemma pairing (hq : Fintype.card α % 3 = 2) (hk : k ≤ Fintype.card α)
    (F : (Fin k ↪ α) → ℝ) (hc : (∑ x, F x) = 0) :
    (∑ x, step hq F x * F x) ≤ (1-g (cubicStep hq) k) * ∑ x, F x^2 := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := α)
    (by simpa using hk)
  letI : Nonempty (Fin k ↪ α) := ⟨i⟩
  let f := fun p : Perm α => F (post (Fin k) p i)
  let P := cubicStep hq
  let T := (Fintype.card (Fin k ↪ α) : ℝ)
  let G := (Fintype.card (Perm α) : ℝ)
  have hf : Depends (univ.map i) f := by
    intro x y he
    apply congrArg F
    exact Function.Embedding.ext (fun j => he (i j) (mem_map_of_mem _ (mem_univ _)))
  have ht : 0 < T := by unfold T; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin k ↪ α))
  have hg : 0 < G := by positivity
  have hz : (∑ p, f p) = 0 := by
    apply mul_left_cancel₀ ht.ne'
    rw [mul_zero]
    exact (slots i F).trans (by rw [hc,mul_zero])
  have hmain := g_good P k _ (by simp) f hf hz
  rw [dir_formula] at hmain
  have hmul : T * sqmass f = G * ∑ x, F x^2 := slots i (fun x => F x ^ 2)
  have hstep : T * ((∑ w, ∑ p, f (P w*p) * f p) / Fintype.card (KeyA α)) =
      G * ∑ x, step hq F x * F x := by
    simp only [step,div_mul_eq_mul_div,Finset.sum_mul,← sum_div,← mul_div_assoc]
    rw [sum_comm (f := fun x w => F (x.trans (cubicStep hq w).toEmbedding) * F x)]
    rw [mul_sum,mul_sum]
    congr 1
    exact sum_congr rfl (fun w _ => slots i (fun x => F (post (Fin k) (P w) x) * F x))
  apply le_of_mul_le_mul_left _ hg
  rw [mul_left_comm G,← hmul,← hstep]
  exact le_trans (mul_le_mul_of_nonneg_left (show
    (∑ w, ∑ p, f (P w*p) * f p) / Fintype.card (KeyA α) ≤
      (1-g P k) * sqmass f by linarith only [hmain]) ht.le) (le_of_eq (mul_left_comm _ _ _))

variable (hq : Fintype.card α % 3 = 2)
private def direct (F : (Fin k ↪ α) → ℝ) (x : Fin k ↪ α) :=
  (∑ u, F (post (Fin k) (twoRounds hq u) x))/Fintype.card (α × α)

private def backward (F : (Fin k ↪ α) → ℝ) (x : Fin k ↪ α) :=
  (∑ u, F (post (Fin k) (twoRounds hq u)⁻¹ x))/Fintype.card (α × α)

omit [DecidableEq α] in
private lemma direct_zero (F : (Fin k ↪ α) → ℝ) (hc : (∑ x, F x) = 0) :
    (∑ x, direct hq F x) = 0 := by
  unfold direct
  rw [← sum_div,sum_comm]
  simp only [Equiv.sum_comp,hc,sum_const_zero,zero_div]

omit [DecidableEq α] in
private lemma adjoint (F G : (Fin k ↪ α) → ℝ) :
    (∑ x, direct hq F x * G x) = ∑ x, F x * backward hq G x := by
  simp only [direct,backward,div_mul_eq_mul_div,← mul_div_assoc,Finset.sum_mul,mul_sum,← sum_div]
  rw [sum_comm,sum_comm (f := fun x u => F x * G (post (Fin k) (twoRounds hq u)⁻¹ x))]
  congr 1
  refine sum_congr rfl (fun u _ => Fintype.sum_equiv (post (Fin k) (twoRounds hq u)) _ _ (fun x => ?_))
  have he : post (Fin k) (twoRounds hq u)⁻¹ (post (Fin k) (twoRounds hq u) x) = x :=
    (post (Fin k) (twoRounds hq u)).symm_apply_apply x
  rw [he]

omit [DecidableEq α] in
private lemma compose (G : (Fin k ↪ α) → ℝ) :
    direct hq (backward hq G) = step hq G := by
  funext x
  unfold direct backward step
  rw [← sum_div,div_div]
  have he : (∑ u, ∑ v, G (post (Fin k) (twoRounds hq v)⁻¹ (post (Fin k) (twoRounds hq u) x))) =
      (Fintype.card α:ℝ) * ∑ w, G (x.trans (cubicStep hq w).toEmbedding) :=
    twoRounds_symmetrized hq (fun p => G (post (Fin k) p x))
  rw [he]
  simp only [KeyA,Fintype.card_prod,Nat.cast_mul]
  field_simp

end TupleGap

open TupleGap in
theorem tuple_gap [DecidableEq α] (hq : Fintype.card α % 3 = 2) (hk : k ≤ Fintype.card α)
    (F : (Fin k ↪ α) → ℝ) (hc : (∑ x, F x) = 0) :
    (∑ x : Fin k ↪ α, ((∑ u, F (x.trans (twoRounds hq u).toEmbedding))/Fintype.card (α × α))^2) ≤
      (1-g (cubicStep hq) k) * ∑ x, F x^2 := by
  let G := direct hq F
  let H := backward hq G
  have h1 : (∑ x, G x^2) = ∑ x, F x * H x := by
    simp only [sq]
    exact adjoint hq F G
  have h2 : (∑ x, H x^2) = ∑ x, step hq G x * G x := by
    simp only [sq]
    rw [← compose]
    exact (adjoint hq H G).symm
  have h3 := pairing hq hk G (direct_zero hq F hc)
  have hf : 0 ≤ ∑ x, F x^2 := sum_nonneg fun _ _ => sq_nonneg _
  change (∑ x, G x^2) ≤ _
  rcases (sum_nonneg (s := univ) (f := fun x => G x^2) (fun _ _ => sq_nonneg _)).eq_or_lt with h|h
  · rw [← h]
    exact mul_nonneg (sub_nonneg.mpr (g_le _ _)) hf
  apply le_of_mul_le_mul_right _ h
  rw [← sq]
  calc
    _ = (∑ x, F x * H x)^2 := congrArg (· ^ 2) h1
    _ ≤ _ := (sum_mul_sq_le_sq_mul_sq univ F H).trans
      ((mul_le_mul_of_nonneg_left (h2.le.trans h3) hf).trans_eq (by ring))

end MiMC.Envelope
end
