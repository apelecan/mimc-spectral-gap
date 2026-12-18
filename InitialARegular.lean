import MiMCLongLists
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Nat.Choose.Sum

/-! # Counting regular paths by determinant interpolation

Choose independent columns of the Jacobian at a solution and freeze all
other coordinates. On this slice the determinant of the divided-difference
matrix vanishes at all other solutions. These separating polynomials are
linearly independent and their monomials have degree at most twice the
number of variables.
-/
open Finset Matrix MvPolynomial
noncomputable section
namespace MiMC.Envelope.Initial

variable {η ρ K : Type} [Field K] [Fintype η] [Fintype ρ]
  [DecidableEq η] [DecidableEq ρ]

private lemma monomial_count (u : Finset (η →₀ ℕ)) (d : ℕ)
    (hu : ∀ m ∈ u, (m.sum fun _ e => e) ≤ d) :
    u.card ≤ 2^(Fintype.card η + d) := by
  let pad (m : ↥u) : Multiset (Option η) :=
    let z := Finsupp.toMultiset m.val
    z.map some + Multiset.replicate (d - z.card) none
  have hc (m : ↥u) : (pad m).card = d := by
    have h : (Finsupp.toMultiset m.val).card ≤ d := by
      rw [Finsupp.card_toMultiset]
      exact hu m.val m.property
    simp only [pad,Multiset.card_add,Multiset.card_map,Multiset.card_replicate]
    omega
  let f (m : ↥u) := Sym.mk (pad m) (hc m)
  have hm (m : ↥u) (i : η) : (pad m).count (some i) = m.val i := by
    simp only [pad,Multiset.count_add,Multiset.count_replicate,Multiset.count_map]
    rw [← Finsupp.count_toMultiset m.val i, Multiset.count_eq_card_filter_eq]
    simp
  have hi : Function.Injective f := by
    intro a b he
    have hab : pad a = pad b := congrArg (fun z : Sym (Option η) d => z.val) he
    apply Subtype.ext
    ext i
    rw [← hm,← hm,hab]
  have hh := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Sym.card_sym_eq_choose,Fintype.card_option,
    show Fintype.card η + 1 + d - 1 = Fintype.card η + d by omega] at hh
  exact hh.trans (Nat.choose_le_two_pow ..)

private lemma interpolation (s : Finset (η → K)) (d : ℕ) (P : ↥s → MvPolynomial η K)
    (hd : ∀ w, (P w).totalDegree ≤ d) (hn : ∀ w, eval w.val (P w) ≠ 0)
    (hz : ∀ w x : ↥s, w ≠ x → eval x.val (P w) = 0) :
    s.card ≤ 2^(Fintype.card η + d) := by
  classical
  let U := univ.biUnion fun w => (P w).support
  have hU (m : η →₀ ℕ) (hm : m ∈ U) : (m.sum fun _ e => e) ≤ d := by
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp hm
    exact (le_totalDegree hw).trans (hd w)
  let v (w : ↥s) (m : ↥U) := coeff m.val (P w)
  have hv : LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc x
    have he : (∑ w, c w • P w) = 0 := by
      apply MvPolynomial.ext
      intro m
      rw [coeff_sum, coeff_zero]
      by_cases hm : m ∈ U
      · simpa only [Finset.sum_apply,Pi.smul_apply,v,coeff_smul,Pi.zero_apply] using
          congrFun hc ⟨m,hm⟩
      · refine sum_eq_zero fun w _ => ?_
        have hh : m ∉ (P w).support := fun hh => hm (mem_biUnion.mpr ⟨w,mem_univ _,hh⟩)
        rw [coeff_smul,notMem_support_iff.mp hh,smul_zero]
    have he' := congrArg (eval x.val) he
    simp only [smul_eq_C_mul,eval_sum,map_mul,eval_C,map_zero] at he'
    rw [sum_eq_single_of_mem x (mem_univ _) (fun w _ h => by rw [hz w x h,mul_zero])] at he'
    exact (mul_eq_zero.mp he').resolve_right (hn x)
  have hh := hv.fintype_card_le_finrank
  rw [Fintype.card_coe,Module.finrank_pi,Fintype.card_coe] at hh
  exact hh.trans (monomial_count U d hU)

omit [DecidableEq η] in
private lemma minor_exists (A : Matrix ρ η K)
    (hi : ∀ c : ρ → K, (∀ j, ∑ i, c i * A i j = 0) → c = 0) :
    ∃ e : ρ ↪ η, (Matrix.of fun i j => A i (e j)).det ≠ 0 := by
  have hr : LinearIndependent K A.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have h : c = 0 := hi c fun j => by
      simpa only [Finset.sum_apply,Pi.smul_apply,Matrix.row_apply,smul_eq_mul,Pi.zero_apply]
        using congrFun hc j
    exact congrFun h i
  obtain ⟨κ,a,ha,hspan,hli⟩ := exists_linearIndependent' K A.col
  letI := Fintype.ofInjective a ha
  have hcard : Fintype.card ρ = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hr,linearIndependent_iff_card_eq_finrank_span.mp hli]
    unfold Set.finrank
    rw [hspan,← A.rank_eq_finrank_span_row,← A.rank_eq_finrank_span_cols]
  let d := Fintype.equivOfCardEq hcard
  let e : ρ ↪ η := d.toEmbedding.trans ⟨a,ha⟩
  refine ⟨e,?_⟩
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_cols_iff_isUnit]
  exact hli.comp d d.injective

omit [Fintype η] [DecidableEq η] in
private lemma minor_degree (M : Matrix ρ ρ (MvPolynomial η K))
    (hd : ∀ i j, (M i j).totalDegree ≤ 2) :
    M.det.totalDegree ≤ 2*Fintype.card ρ := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  have hh := (totalDegree_finset_prod univ (fun i => M (σ i) i)).trans
    (sum_le_sum (fun i _ => hd (σ i) i))
  rw [sum_const,card_univ,smul_eq_mul,mul_comm] at hh
  rw [Units.smul_def]
  exact (totalDegree_smul_le _ _).trans hh

private lemma slice_bound (s : Finset (η → K)) (B : (η → K) → ρ → η → MvPolynomial η K)
    (hd : ∀ w ∈ s, ∀ i j, (B w i j).totalDegree ≤ 2)
    (he : ∀ w ∈ s, ∀ x ∈ s, ∀ i, ∑ j, eval x (B w i j) * (x j - w j) = 0)
    (S : Finset η) (hf : ∀ w ∈ s, ∀ x ∈ s, ∀ j ∉ S, x j = w j)
    (hS : ∀ w ∈ s, ∃ e : ρ ↪ η, univ.map e = S ∧
      (Matrix.of fun i j => eval w (B w i (e j))).det ≠ 0) :
    s.card ≤ 2^(Fintype.card η + 2*Fintype.card ρ) := by
  classical
  choose e hmap hdet using fun w : ↥s => hS w.val w.property
  let M (w : ↥s) := Matrix.of fun i j => B w.val i (e w j)
  refine interpolation s _ (fun w => (M w).det)
    (fun w => minor_degree _ (fun i j => hd _ w.property i (e w j))) ?_ ?_
  · intro w
    rw [RingHom.map_det]
    exact hdet w
  intro w x hne
  rw [RingHom.map_det]
  by_contra hdet'
  have heq : ((eval x.val).mapMatrix (M w)) *ᵥ (fun j => x.val (e w j) - w.val (e w j)) = 0 := by
    funext i
    let g (j : η) := eval x.val (B w.val i j) * (x.val j - w.val j)
    calc
      _ = ∑ j ∈ univ.map (e w), g j := by rw [sum_map]; rfl
      _ = ∑ j, g j := by
        rw [hmap]
        refine sum_subset (subset_univ _) ?_
        intro j _ hj
        unfold g
        rw [hf w.val w.property x.val x.property j hj,sub_self,mul_zero]
      _ = 0 := he _ w.property _ x.property i
  have hzero := Matrix.eq_zero_of_mulVec_eq_zero hdet' heq
  apply hne
  apply Subtype.ext
  funext j
  by_cases hj : j ∈ S
  · rw [← hmap w] at hj
    obtain ⟨k,_,rfl⟩ := mem_map.mp hj
    exact (sub_eq_zero.mp (congrFun hzero k)).symm
  · exact (hf _ w.property _ x.property j hj).symm

/-- Count solutions at which the divided-difference matrix has full row rank.
Only its values on the solutions and its entrywise degree bound are needed. -/
theorem regular_count [Fintype K] [DecidableEq K] (s : Finset (η → K))
    (B : (η → K) → ρ → η → MvPolynomial η K)
    (hd : ∀ w ∈ s, ∀ i j, (B w i j).totalDegree ≤ 2)
    (he : ∀ w ∈ s, ∀ x ∈ s, ∀ i, ∑ j, MvPolynomial.eval x (B w i j) * (x j - w j) = 0)
    (hi : ∀ w ∈ s, ∀ c : ρ → K, (∀ j, ∑ i, c i * MvPolynomial.eval w (B w i j) = 0) → c = 0) :
    s.card ≤ 16^(Fintype.card η) * (Fintype.card K)^(Fintype.card η - Fintype.card ρ) := by
  classical
  by_cases h : s.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _
  have hminor (w : η → K) (hw : w ∈ s) : ∃ e : ρ ↪ η,
      (Matrix.of fun i j => eval w (B w i (e j))).det ≠ 0 :=
    minor_exists (Matrix.of fun i j => eval w (B w i j)) (hi w hw)
  have hle : Fintype.card ρ ≤ Fintype.card η := by
    obtain ⟨w,hw⟩ := h
    obtain ⟨e,_⟩ := hminor w hw
    exact Fintype.card_le_of_injective e e.injective
  let Sets := {S : Finset η // S.card = Fintype.card ρ}
  let Keys := Σ S : Sets, {j : η // j ∉ S.val} → K
  let family (a : Keys) := s.filter fun w =>
    (∀ j : {j : η // j ∉ a.1.val}, w j.val = a.2 j) ∧
    ∃ e : ρ ↪ η, univ.map e = a.1.val ∧ (Matrix.of fun i j => eval w (B w i (e j))).det ≠ 0
  have hsub : s ⊆ univ.biUnion family := by
    intro w hw
    obtain ⟨e,he⟩ := hminor w hw
    let S : Sets := ⟨univ.map e,by simp⟩
    let a : Keys := ⟨S,fun j => w j.val⟩
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hw,fun _ => rfl,e,rfl,he⟩⟩
  have hb (a : Keys) (_ : a ∈ univ) :
      (family a).card ≤ 2^(Fintype.card η + 2*Fintype.card ρ) := by
    refine slice_bound _ B (fun w hw => hd w (mem_filter.mp hw).1)
      (fun w hw x hx => he w (mem_filter.mp hw).1 x (mem_filter.mp hx).1) a.1.val ?_ ?_
    · intro w hw x hx j hj
      exact ((mem_filter.mp hx).2.1 ⟨j,hj⟩).trans ((mem_filter.mp hw).2.1 ⟨j,hj⟩).symm
    · exact fun _ hw => (mem_filter.mp hw).2.2
  have hk : Fintype.card Keys ≤
      2^(Fintype.card η) * (Fintype.card K)^(Fintype.card η - Fintype.card ρ) := by
    have hs : Fintype.card Sets ≤ 2^(Fintype.card η) := by
      rw [← Fintype.card_finset]
      exact Fintype.card_subtype_le _
    have hsize (S : Sets) : Fintype.card ({j : η // j ∉ S.val} → K) =
        (Fintype.card K)^(Fintype.card η - Fintype.card ρ) := by
      rw [Fintype.card_fun,Fintype.card_subtype_compl (· ∈ S.val),Fintype.card_coe,S.property]
    unfold Keys
    rw [Fintype.card_sigma]
    simp only [hsize,sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hs
  have htot := (card_le_card hsub).trans (card_biUnion_le_card_mul univ family _ hb)
  rw [card_univ] at htot
  refine htot.trans ?_
  calc
    _ ≤ (2^(Fintype.card η) * (Fintype.card K)^(Fintype.card η - Fintype.card ρ)) *
         2^(3*Fintype.card η) := Nat.mul_le_mul hk (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [mul_right_comm,←pow_add,show Fintype.card η + 3*Fintype.card η =
        4*Fintype.card η by omega,pow_mul]; norm_num

end MiMC.Envelope.Initial
end
