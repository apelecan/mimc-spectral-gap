import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import MiMCLongLists

/-! # Interpolation by a box of monomials -/
open Finset Equiv MvPolynomial
open scoped Classical
noncomputable section
namespace MiMC.Envelope.Heat
variable {E : Type} [Field E] {h L : ℕ}

private def monoExp (a : Fin h → Fin L) : Fin h →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i).val)

private lemma monoExp_inj : Function.Injective (monoExp (h := h) (L := L)) := by
  intro a b e
  funext i
  apply Fin.ext
  simpa [monoExp] using congrArg (fun p : Fin h →₀ ℕ => p i) e

private def evaluations (T : Finset (Fin h → E)) :
    ((Fin h → Fin L) → E) →ₗ[E] (↥T → E) where
  toFun f y := ∑ a, f a * (monoExp a).prod (fun i e => y.val i ^ e)
  map_add' f g := by funext y; simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' r f := by
    funext y
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply, mul_assoc, Finset.mul_sum]

theorem box_zero (T : Finset (Fin h → E)) (ht : T.card < L^h) :
    ∃ F : MvPolynomial (Fin h) E, F ≠ 0 ∧ F.totalDegree ≤ h*L ∧
      ∀ y ∈ T, eval y F = 0 := by
  have hk : LinearMap.ker (evaluations (L := L) T) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa only [Module.finrank_pi,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using ht
  obtain ⟨f,hf,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨∑ a, monomial (monoExp a) (f a), ?_, ?_, ?_⟩
  · intro he
    apply hn
    funext i
    have hc := congrArg (coeff (monoExp i)) he
    simp only [coeff_sum,coeff_monomial,monoExp_inj.eq_iff,coeff_zero] at hc
    simpa using hc
  · apply totalDegree_finsetSum_le
    intro a _
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (sum_le_sum (g := fun _ => L) (fun i _ => (a i).isLt.le)).trans_eq
      (by simp)
  · intro y hy
    simp only [eval_sum,eval_monomial]
    exact congrFun (LinearMap.mem_ker.mp hf) ⟨y,hy⟩

variable {α : Type} [Field α] [Fintype α]
variable [Fintype E]
abbrev Rows (α : Type) (h : ℕ) := Fin h ↪ α
abbrev Rots (h : ℕ) := Fin h → Fin 3
abbrev Offset (E : Type) (h : ℕ) := Fin h → E
def shift (u : Rows α h) (z : α) : Rows α h := u.trans (Equiv.addRight z).toEmbedding
def cube (hq : Fintype.card α % 3 = 2) (x : Rows α h) : Rows α h :=
  x.trans (cubePerm hq).toEmbedding
def root (hq : Fintype.card α % 3 = 2) (x : Rows α h) : Rows α h :=
  x.trans (cubePerm hq)⁻¹.toEmbedding
def delta (ι : α →+* E) (ω : Fin 3 → E) (a : Rots h) (z : α) : Offset E h :=
  fun j => ω (a j) * ι z
def point (ι : α →+* E) (ω : Fin 3 → E) (x : Rows α h) (a : Rots h) (Y : Offset E h) :
    Offset E h := fun j => ω (a j) * ι (x j) + Y j
def support {T : Type} [Fintype T] (f : T → ℝ) := univ.filter (fun y => f y ≠ 0)
def transInv (f : Rows α h → ℝ) := ∀ x z, f (shift x z) = f x

theorem vanish (ι : α →+* E) (ω : Fin 3 → E) (w : Rows α h → ℝ) (ψ : Offset E h → ℝ)
    (ht : transInv w) (hs : 3^h * (support w).card * (support ψ).card < L^h) :
    ∃ F : MvPolynomial (Fin h) E, F ≠ 0 ∧ F.totalDegree ≤ h*L ∧
      ∀ (x : Rows α h) (a : Rots h) (Y : Offset E h) (z : α),
      w x ≠ 0 → ψ (Y + delta ι ω a z) ≠ 0 → eval (point ι ω x a Y) F = 0 := by
  let T := ((univ (α := Rots h) ×ˢ support w) ×ˢ support ψ).image
    (fun p => point ι ω p.1.2 p.1.1 p.2)
  have hT : T.card < L^h := card_image_le.trans_lt (by
    simpa only [card_product,card_univ,Rots,Fintype.card_fun,Fintype.card_fin] using hs)
  obtain ⟨F,hne,hd,hf⟩ := box_zero T hT
  refine ⟨F,hne,hd,?_⟩
  intro x a Y z hx hy
  apply hf
  refine mem_image.mpr ⟨((a,shift x (-z)),Y + delta ι ω a z),
    mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,
      mem_filter.mpr ⟨mem_univ _,hy⟩⟩,?_⟩
  · rw [ht]
    exact hx
  funext j
  change ω (a j) * ι (x j + -z) + (Y j + ω (a j) * ι z) =
    ω (a j) * ι (x j) + Y j
  rw [map_add,map_neg]; ring

end MiMC.Envelope.Heat
end
