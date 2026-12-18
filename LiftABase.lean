import SlowA
import RelCorA

/-! # Lifting permutation functions to ordered slots and zeroing collisions -/
open Equiv Finset
open scoped Classical
noncomputable section
namespace MiMC.Envelope.Lift
variable {α I : Type} [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]

omit [DecidableEq I] [DecidableEq α] [Fintype α] in
lemma slots {S : Finset α} (hs : S.card = Fintype.card I) :
    ∃ j : I ↪ α, ∀ a : α, a ∈ S ↔ ∃ i, j i = a := by
  let e : I ≃ S := Fintype.equivOfCardEq (by simp [hs])
  let j : I ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨j,fun a => ⟨fun ha => ⟨e.symm ⟨a,ha⟩,?_⟩,?_⟩⟩
  · exact congrArg Subtype.val (e.apply_symm_apply ⟨a,ha⟩)
  rintro ⟨i,rfl⟩
  exact (e i).property

omit [DecidableEq I] [DecidableEq α] in
lemma extend {S : Finset α} (j : I ↪ α) (hj : ∀ a, a ∈ S ↔ ∃ i, j i = a)
    {f : Perm α → ℝ} (hf : Depends S f) :
    ∃ F : (I → α) → ℝ, (∀ x, ¬ Function.Injective x → F x = 0) ∧
      ∀ σ : Perm α, F (σ ∘ j) = f σ := by
  let choose (x : I → α) (h : Function.Injective x) :=
    Classical.choose (perm_transitiveA j ⟨x,h⟩)
  let F := fun x : I → α => if h : Function.Injective x then f (choose x h) else 0
  refine ⟨F,fun x h => dif_neg h,?_⟩
  intro σ
  have hx : Function.Injective (σ ∘ j) := σ.injective.comp j.injective
  unfold F
  rw [dif_pos hx]
  apply hf
  intro a ha
  obtain ⟨i,rfl⟩ := (hj _).mp ha
  exact congrFun (Classical.choose_spec (perm_transitiveA j ⟨σ ∘ j,hx⟩)) i

private def tests (x y : I → α) (i : I) : ℝ := if ∀ t, t ≠ i → y t = x t then 1 else 0

private lemma test_sum (F : (I → α) → ℝ) (x : I → α) (i : I) :
    (∑ a, F (Function.update x i a)) = ∑ y, F y * tests x y i := by
  let p := fun a => Function.update x i a
  have hp : Function.Injective p := fun a b he => by simpa [p] using congrFun he i
  refine Fintype.sum_of_injective p hp _ _ ?_ ?_
  · intro y hy
    have he : ¬ ∀ t, t ≠ i → y t = x t := by
      intro h
      apply hy
      refine ⟨y i,?_⟩
      funext t
      by_cases ht : t = i
      · subst t; simp [p]
      rw [show p (y i) = Function.update x i (y i) from rfl,Function.update_of_ne ht,h t ht]
    simp [tests,he]
  intro a
  have he : ∀ t, t ≠ i → p a t = x t := fun t ht => Function.update_of_ne ht _ _
  simp only [tests,if_pos he,mul_one,p]

lemma cancel_coord {S : Finset α} (j : I ↪ α) (hj : ∀ a, a ∈ S ↔ ∃ i, j i = a)
    {f : Perm α → ℝ} {F : (I → α) → ℝ} (hcoll : ∀ x, ¬ Function.Injective x → F x = 0)
    (he : ∀ σ : Perm α, F (σ ∘ j) = f σ)
    (horth : ∀ {T : Finset α}, T.card ≤ S.card - 1 → ∀ v, Depends T v →
      ∑ σ, f σ * v σ = 0) (x : I → α) (i : I) :
    ∑ a, F (Function.update x i a) = 0 := by
  let v := fun σ : Perm α => tests x (σ ∘ j) i
  have hv : Depends (S.erase (j i)) v := by
    intro σ τ h
    have ht (t : I) (h' : t ≠ i) : σ (j t) = τ (j t) :=
      h (j t) (mem_erase.mpr ⟨j.injective.ne h',(hj _).mpr ⟨t,rfl⟩⟩)
    unfold v tests
    simp only [show (∀ t, t ≠ i → (σ ∘ j) t = x t) ↔ (∀ t, t ≠ i → (τ ∘ j) t = x t) by
      simp only [Function.comp_apply]; exact forall_congr' (fun t => forall_congr' (fun h' => by rw [ht t h']))]
  have ht : (S.erase (j i)).card ≤ S.card-1 := (card_erase_of_mem ((hj _).mpr ⟨i,rfl⟩)).le
  have h := horth ht v hv
  rw [test_sum]
  apply mul_left_cancel₀ (by positivity : (Fintype.card (Perm α):ℝ) ≠ 0)
  rw [mul_zero,← average_slots j (fun y => F y * tests x y i) (fun y hy => by simp [hcoll y hy])]
  simp only [he]
  rw [show (∑ σ : Perm α, f σ * tests x (σ ∘ j) i) = 0 from h,mul_zero]

variable [Field α] (hq : Fintype.card α % 3 = 2)
omit [DecidableEq α] [DecidableEq I] in
lemma iter_eigen {f : Perm α → ℝ} {a : ℝ}
    (he : ∀ σ, (∑ w, f (cubicStep hq w * σ)) / Fintype.card (KeyA α) = a * f σ)
    (n : ℕ) (σ : Perm α) :
    (∑ w, f (walkPerm hq n w * σ)) / Fintype.card (Fin n → KeyA α) = a^n * f σ := by
  induction n generalizing σ with
  | zero => simp [walkPerm]
  | succ n ih =>
    rw [walk_succ hq n (fun p => f (p * σ))]
    simp only [mul_assoc,ih,← mul_sum,mul_div_assoc,he,pow_succ]

omit [DecidableEq α] [DecidableEq I] in
lemma slot_eigen (j : I ↪ α) {f : Perm α → ℝ} {F : (I → α) → ℝ} {a : ℝ}
    (hcoll : ∀ x, ¬ Function.Injective x → F x = 0) (he : ∀ σ : Perm α, F (σ ∘ j) = f σ)
    (heig : ∀ σ, (∑ w, f (cubicStep hq w * σ)) / Fintype.card (KeyA α) = a * f σ)
    (n : ℕ) (x : I → α) :
    (∑ w, F (walkPerm hq n w ∘ x)) / Fintype.card (Fin n → KeyA α) = a^n * F x := by
  by_cases hx : Function.Injective x
  · obtain ⟨σ,hσ⟩ := perm_transitiveA j ⟨x,hx⟩
    change σ ∘ j = x at hσ
    rw [← hσ,he,← iter_eigen hq heig n σ]
    congr 1
    exact sum_congr rfl (fun w _ => he (walkPerm hq n w * σ))
  have hu (w : Fin n → KeyA α) : F (walkPerm hq n w ∘ x) = 0 :=
    hcoll _ (fun h => hx h.of_comp)
  simp only [hu,hcoll x hx,sum_const_zero,zero_div,mul_zero]

lemma normalize (j : I ↪ α) {f : Perm α → ℝ} {F : (I → α) → ℝ}
    (hcoll : ∀ x, ¬ Function.Injective x → F x = 0) (he : ∀ σ : Perm α, F (σ ∘ j) = f σ)
    (hn : sqmass f = 1) (hcancel : ∀ x i, (∑ y, F (Function.update x i y)) = 0)
    (heig : ∀ σ, (∑ w, f (cubicStep hq w * σ)) / Fintype.card (KeyA α) =
      (1 - g (cubicStep hq) (Fintype.card I)) * f σ) :
    ∃ G : (I → α) → ℝ, SlowA hq G := by
  let d := ∑ x, F x ^ 2
  have hp : 0 < d := by
    have h1 : 0 ≤ d := sum_nonneg (fun _ _ => sq_nonneg _)
    by_contra! h0
    have hd := le_antisymm h0 h1
    have hF : ∀ x, F x = 0 := fun x => sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (f := fun y => F y ^ 2) (s := univ)
        (fun _ _ => sq_nonneg _)).mp hd x (mem_univ _))
    have hf : ∀ σ, f σ = 0 := fun σ => (he σ).symm.trans (hF _)
    simp [sqmass,hf] at hn
  let c := Real.sqrt ((Fintype.card α:ℝ)^Fintype.card I/d)
  have hc : c^2 = (Fintype.card α:ℝ)^Fintype.card I/d := Real.sq_sqrt (by positivity)
  refine ⟨fun x => c*F x,?_,fun x h => by rw [hcoll x h,mul_zero],?_,?_⟩
  · simp only [mul_pow,← mul_sum,hc]
    exact div_mul_cancel₀ _ hp.ne'
  · intro x i
    rw [← mul_sum,hcancel,mul_zero]
  intro n x
  rw [← mul_sum,mul_div_assoc,slot_eigen hq j hcoll he heig,mul_left_comm]

end MiMC.Envelope.Lift
end
