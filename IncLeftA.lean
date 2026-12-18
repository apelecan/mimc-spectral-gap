import IncBasicA

/-! # Bound exceptional shifts by a polynomial with double poles -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace MiMC.Envelope.IncA
variable {h : ℕ} {E α : Type} [Field E] [Field α] [Fintype α] [DecidableEq α]

def obstruction (x : Fin h ↪ E) (c : Fin h → E) : E[X] :=
  ∑ i, C (c i) * ∏ j ∈ univ.erase i, (X + C (x j))^2

lemma obstruction_degree (x : Fin h ↪ E) (c : Fin h → E) :
    (obstruction x c).natDegree ≤ 2*h := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (sum_le_sum (fun j _ => natDegree_pow_le.trans
    (by simp : 2*(X + C (x j)).natDegree ≤ 2))).trans ?_
  simp [card_erase_of_mem, Nat.mul_comm 2]

lemma obstruction_eval (x : Fin h ↪ E) (c : Fin h → E) (a : E) :
    (obstruction x c).eval a = ∑ i, c i * ∏ j ∈ univ.erase i, (x j + a)^2 := by
  simp [obstruction,eval_finset_sum,eval_prod,add_comm a]

lemma obstruction_ne (x : Fin h ↪ E) (c : Fin h → E) (hc : c ≠ 0) :
    obstruction x c ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
  have hn : (obstruction x c).eval (-x i) ≠ 0 := by
    rw [obstruction_eval,sum_eq_single_of_mem i (mem_univ _)]
    · refine mul_ne_zero hi (prod_ne_zero_iff.mpr ?_)
      intro j hj
      rw [← sub_eq_add_neg]
      exact pow_ne_zero _ (sub_ne_zero.mpr (x.injective.ne (mem_erase.mp hj).1))
    · intro j _ hji
      have h0 : (x i + -x i)^2 = 0 := by simp
      rw [prod_eq_zero (mem_erase.mpr ⟨hji.symm,mem_univ i⟩) h0,mul_zero]
  exact fun ht => hn (by rw [ht,eval_zero])

theorem annihilator {W : Submodule E (Fin h → E)} (hw : W ≠ ⊤) :
    ∃ c : Fin h → E, c ≠ 0 ∧ ∀ v ∈ W, ∑ i, c i * v i = 0 := by
  obtain ⟨f,hf,ha⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hw)
  let c (i : Fin h) := f (Pi.single i 1)
  have he (v : Fin h → E) : ∑ i, c i * v i = f v := by
    have hh : (∑ i, v i • (Pi.single i (1:E) : Fin h → E)) = v := by
      funext l
      simp [Finset.sum_apply,Pi.single_apply]
    conv => rhs; rw [← hh,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  refine ⟨c,?_,fun v hv => (he v).trans (ha hv)⟩
  intro hz
  apply hf
  apply LinearMap.ext
  intro v
  rw [← he,hz]
  simp

variable (ι : α →+* E) (ω : Fin 3 → E)

def point (x : Fin h ↪ α) (a : Fin h → Fin 3) (Y : Fin h → E) (j : Fin h) :=
  ω (a j) * ι (x j) + Y j

def slope (x : Fin h ↪ α) (a : Fin h → Fin 3) (j : Fin h) :=
  ω (a j) / (3 * ι (x j)^2)

def leftEvent (F : FPol h E) (x : Fin h ↪ α) (a : Fin h → Fin 3) (Y : Fin h → E) :=
  (∃ i, x i = 0) ∨ (MvPolynomial.eval (point ι ω x a Y) F = 0 ∧
    slope ι ω x a ∈ tangents (form F (point ι ω x a Y)))

theorem left_bound (h3 : (3:E) ≠ 0) (hω : ∀ i, ω i ^ 3 = 1)
    {F : FPol h E} (hF : F ≠ 0) (u : Fin h ↪ α) (a : Fin h → Fin 3) (W : Fin h → E) :
    #(univ.filter fun z : α => leftEvent ι ω F (u.trans (Equiv.addRight z).toEmbedding)
      a (fun j => W j - ω (a j) * ι z)) ≤ 3*h := by
  let p := point ι ω u a W
  have he (z : α) : point ι ω (u.trans (Equiv.addRight z).toEmbedding)
      a (fun j => W j - ω (a j) * ι z) = p := by
    funext j
    change ω (a j) * ι (u j + z) + _ = ω (a j) * ι (u j) + W j
    rw [map_add]; ring
  let T := univ.image fun i => -(u i)
  have hT : #T ≤ h := card_image_le.trans (by simp)
  by_cases hz : MvPolynomial.eval p F = 0
  · obtain ⟨c,hc,ha⟩ := annihilator (proper hF p hz)
    let x := u.trans (⟨ι,ι.injective⟩ : α ↪ E)
    let b : Fin h → E := fun i => c i * ω (a i)
    have hb : b ≠ 0 := by
      intro hb
      apply hc
      funext i
      have hw : ω (a i) ≠ 0 := fun he =>
        zero_ne_one (α:=E) (by simpa only [he,zero_pow (by decide : 3≠0)] using hω (a i))
      exact (mul_eq_zero.mp (congrFun hb i)).resolve_right hw
    let P := obstruction x b
    let S := univ.filter fun z : α => P.eval (ι z) = 0
    have hS : #S ≤ 2*h := by
      have hm : S.image ι ⊆ P.roots.toFinset := by
        intro y hy
        obtain ⟨z,hz',rfl⟩ := mem_image.mp hy
        rw [Multiset.mem_toFinset, mem_roots (obstruction_ne x b hb)]
        exact (mem_filter.mp hz').2
      rw [← card_image_of_injective S ι.injective]
      exact (card_le_card hm).trans ((Multiset.toFinset_card_le _).trans
        (P.card_roots'.trans (obstruction_degree x b)))
    refine le_trans (card_le_card (t := T ∪ S) ?_) ((card_union_le _ _).trans (by omega))
    intro z hevt
    have hval := (mem_filter.mp hevt).2
    unfold leftEvent at hval
    rw [he] at hval
    by_cases ht : ∃ i, u i + z = 0
    · obtain ⟨i,hi⟩ := ht
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ i,(eq_neg_of_add_eq_zero_right hi).symm⟩)
    push_neg at ht
    have hv := ha _ (hval.resolve_left (by rintro ⟨i,hi⟩; exact ht i hi)).2
    let V := slope ι ω (u.trans (Equiv.addRight z).toEmbedding) a
    let q (i : Fin h) := (x i + ι z)^2
    have hV (i : Fin h) : 3 * q i * V i = ω (a i) := by
      change 3 * (ι (u i) + ι z)^2 * (ω (a i) / (3 * ι (u i + z)^2)) = ω (a i)
      rw [← map_add, mul_div_cancel₀ _ (mul_ne_zero h3 (pow_ne_zero _
        ((map_ne_zero_iff ι ι.injective).mpr (ht i))))]
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ z,?_⟩)
    unfold P
    rw [obstruction_eval]
    calc
      _ = (3*∏ j, q j) * ∑ i, c i * V i := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← prod_erase_mul _ _ (mem_univ i)]
        change c i * ω (a i) * (∏ j ∈ univ.erase i, q j) = _
        rw [← hV i]; ring
      _ = 0 := by rw [show (∑ i, c i * V i) = 0 from hv,mul_zero]
  · refine le_trans (card_le_card (t := T) ?_) (by omega)
    intro z hevt
    have hval := (mem_filter.mp hevt).2
    unfold leftEvent at hval
    rw [he] at hval
    obtain ⟨i,hi⟩ := hval.resolve_right (fun hh => hz hh.1)
    exact mem_image.mpr ⟨i,mem_univ i,(eq_neg_of_add_eq_zero_right hi).symm⟩
end MiMC.Envelope.IncA
end
