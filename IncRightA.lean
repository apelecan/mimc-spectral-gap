import IncLeftA
import IncSwapA
import IncLiftA
import IncNormA

/-! # Counting the remaining incidences by the perturbed norm -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace MiMC.Envelope.IncA

variable {h : ℕ} {E α : Type} [Field E] [Field α]
local notation "B" => (varB : Fin h → R h E)
local notation "K" => (MvPolynomial.C : E →+* R h E)
local notation "sC" => (PowerSeries.C : R h E →+* PowerSeries (R h E))
local notation "sX" => (PowerSeries.X : PowerSeries (R h E))

def perturb (Y : Fin h → E) : FPol h E →+* MvPolynomial (Fin h) ((R h E)[X]) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (C.comp K))
    (fun i => MvPolynomial.X i + MvPolynomial.C (C (K (Y i)) + X * C (B i)))

lemma degree_perturb (Y : Fin h → E) (F : FPol h E) :
    (perturb Y F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  rw [perturb,MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply,
    Finsupp.prod_fintype _ _ (by simp)]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C,zero_add]
  have hm' := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp)] at hm'
  refine (MvPolynomial.totalDegree_finset_prod _ _).trans ((sum_le_sum ?_).trans hm')
  intro i _
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  refine (Nat.mul_le_mul_left _ (MvPolynomial.totalDegree_add _ _)).trans ?_
  rw [MvPolynomial.totalDegree_X,MvPolynomial.totalDegree_C]; simp

lemma lift_into (x : E) (hx : x ≠ 0) (h3 : (3:E) ≠ 0) :
    ∃ W : PowerSeries (R h E), PowerSeries.constantCoeff W = K (1/(3*x^2)) ∧
      (sC (K x) + sX * W)^3 = sC (K (x^3)) + sX := by
  obtain ⟨v,hv,hc⟩ := lift_cube x hx h3
  refine ⟨PowerSeries.map K v,?_,?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,hv]
  simpa only [map_pow,map_mul,map_add,PowerSeries.map_X,PowerSeries.map_C] using
    congrArg (PowerSeries.map K) hc

variable (ι : α →+* E) (ω : Fin 3 → E)

def dir (a : Fin h → Fin 3) (W : Fin h → PowerSeries (R h E)) (j : Fin h) :
    PowerSeries (R h E) := sC (K (ω (a j))) * W j

lemma dir_coeff (x : Fin h ↪ α) (a : Fin h → Fin 3) (W : Fin h → PowerSeries (R h E))
    (hw : ∀ i, PowerSeries.constantCoeff (W i) = K (1/(3*ι (x i)^2))) (i : Fin h) :
    PowerSeries.constantCoeff (dir ω a W i) = K (slope ι ω x a i) := by
  rw [dir,map_mul,hw,PowerSeries.constantCoeff_C,← map_mul,mul_one_div,slope]

lemma eval_perturb (F : FPol h E) (x : Fin h ↪ α) (a : Fin h → Fin 3) (Y : Fin h → E)
    (W : Fin h → PowerSeries (R h E)) :
    MvPolynomial.eval₂ (mapRingHom sC) (fun i =>
      mapRingHom sC (C (K (ω (a i)))) * C (sC (K (ι (x i))) + sX * W i)) (perturb Y F) =
      branch (point ι ω x a Y) (dir ω a W) F := by
  suffices (MvPolynomial.eval₂Hom (mapRingHom sC) (fun i =>
      mapRingHom sC (C (K (ω (a i)))) * C (sC (K (ι (x i))) + sX * W i))).comp (perturb Y) =
      branch (point ι ω x a Y) (dir ω a W) from DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro r; simp [perturb,branch]
  intro i
  simp [perturb,branch,point,dir]
  ring

variable [Fintype α]

def rootAt (hq : Fintype.card α % 3 = 2) (v : Fin h ↪ α) (c : α) : Fin h ↪ α :=
  (v.trans (Equiv.addRight c).toEmbedding).trans (cubePerm hq)⁻¹.toEmbedding

lemma rootAt_cube (hq : Fintype.card α % 3 = 2) (v : Fin h ↪ α) (c : α) (i : Fin h) :
    rootAt hq v c i ^ 3 = v i + c :=
  (cubePerm hq).apply_symm_apply (v i + c)

lemma right_bound (hq : Fintype.card α % 3 = 2)
    (h3 : (3:E) ≠ 0) (hω : ∀ i, ω i ^ 3 = 1) (hinj : Function.Injective ω)
    {F : FPol h E} (hF : F ≠ 0) (v : Fin h ↪ α) (Y : Fin h → E) :
    #(univ.filter fun p : α × (Fin h → Fin 3) =>
      let x := rootAt hq v p.1
      MvPolynomial.eval (point ι ω x p.2 Y) F = 0 ∧ ¬ leftEvent ι ω F x p.2 Y)
      ≤ 3^h*F.totalDegree := by
  let w : Fin 3 → (R h E)[X] := fun i => C (K (ω i))
  have hw : ∀ i, w i ^ 3 = 1 := by
    intro i
    unfold w
    rw [← map_pow,← map_pow,hω,map_one,map_one]
  have hi : Function.Injective w := C_injective.comp ((MvPolynomial.C_injective _ _).comp hinj)
  obtain ⟨J,hJ,he⟩ := norm_incidence w hw hi (perturb Y F) (fun i => C (K (ι (v i))))
  let bad (c : α) (a : Fin h → Fin 3) := MvPolynomial.eval (point ι ω (rootAt hq v c) a Y) F = 0 ∧
    ¬ leftEvent ι ω F (rootAt hq v c) a Y
  have count (c : α) : #(univ.filter (bad c)) ≤
      (transposeP J).trailingCoeff.rootMultiplicity (K (ι c)) := by
    let x := rootAt hq v c
    by_cases hz : ∃ i, x i = 0
    · have hem : univ.filter (bad c) = ∅ := filter_eq_empty_iff.mpr
        fun _ _ ha => ha.2 (Or.inl hz)
      rw [hem,card_empty]
      exact Nat.zero_le _
    push_neg at hz
    choose W hW hW' using fun i => lift_into (h:=h) (ι (x i))
      ((map_ne_zero_iff ι ι.injective).mpr (hz i)) h3
    let D (a : Fin h → Fin 3) := branch (point ι ω x a Y) (dir ω a W) F
    refine count_trailing J (K (ι c)) D (bad c) (fun a => branch_nonzero hF _ _) ?_ ?_
    · rw [map_transpose]
      let z (i : Fin h) := C (sC (K (ι (x i))) + sX * W i)
      have hz' (i : Fin h) : z i ^ 3 = mapRingHom sC (C (K (ι (v i)))) +
          C (sX + sC (K (ι c))) := by
        unfold z
        rw [← map_pow,hW',← map_pow,show x i ^ 3 = _ from rootAt_cube hq v c i]
        simp
        ring
      rw [he (mapRingHom sC) _ z hz']
      exact prod_congr rfl (fun a _ => eval_perturb ι ω F x a Y W)
    intro a ha
    exact branch_capture F (point ι ω x a Y) (dir ω a W) (slope ι ω x a)
      (dir_coeff ι ω x a W hW) (fun ht => ha.2 (Or.inr ⟨ha.1,ht⟩))
  refine le_trans (b := ∑ c, #(univ.filter (bad c))) ?_ ?_
  · simp only [Finset.card_filter,Fintype.sum_prod_type,bad]
    exact le_rfl
  refine (sum_le_sum (fun c _ => count c)).trans ?_
  exact (sum_mult_le (fun c => K (ι c)) ((MvPolynomial.C_injective _ _).comp ι.injective)
    _).trans ((trans_degree J).trans (hJ.trans (Nat.mul_le_mul_left _ (degree_perturb Y F))))
end MiMC.Envelope.IncA
end
