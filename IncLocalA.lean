import IncBasicA
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# The lowest perturbation coefficient on a branch

If this coefficient survives at the center, its value is the initial
form. Rescaling the curve parameter then proves invariance of that
form in the tangent direction.
-/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace MiMC.Envelope.IncA

section
variable {S T : Type} [CommRing S] [CommRing T]

lemma trail_degree_map (φ : S →+* T) (P : S[X])
    (h : φ P.trailingCoeff ≠ 0) : (P.map φ).natTrailingDegree = P.natTrailingDegree := by
  have he : (P.map φ).coeff P.natTrailingDegree ≠ 0 := by rw [coeff_map]; exact h
  apply le_antisymm
  · exact le_of_not_gt fun hn => he (coeff_eq_zero_of_lt_natTrailingDegree hn)
  by_contra! hn
  have hz : (P.map φ).trailingCoeff = 0 := by
    rw [trailingCoeff,coeff_map,coeff_eq_zero_of_lt_natTrailingDegree hn,map_zero]
  exact he (by rw [trailingCoeff_eq_zero.mp hz,coeff_zero])

lemma trail_map (φ : S →+* T) (P : S[X])
    (h : φ P.trailingCoeff ≠ 0) : (P.map φ).trailingCoeff = φ P.trailingCoeff := by
  unfold trailingCoeff
  rw [trail_degree_map φ P h,coeff_map]

lemma c_eval (φ : S →+* PowerSeries T) (P : S[X]) :
    PowerSeries.constantCoeff (eval₂RingHom φ PowerSeries.X P) =
      PowerSeries.constantCoeff (φ (P.coeff 0)) := by
  have hh : (PowerSeries.constantCoeff.comp (eval₂RingHom φ PowerSeries.X)) =
      (PowerSeries.constantCoeff.comp φ).comp (evalRingHom 0) := by
    apply Polynomial.ringHom_ext <;> simp
  rw [coeff_zero_eq_eval_zero]
  exact DFunLike.congr_fun hh P

lemma rescale_c (a : S) (p : PowerSeries S) :
    PowerSeries.constantCoeff (PowerSeries.rescale a p) = PowerSeries.constantCoeff p := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_rescale,
    pow_zero,one_mul,PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma rescale_C (a r : S) :
    PowerSeries.rescale a (PowerSeries.C r) = PowerSeries.C r := by
  ext n
  rw [PowerSeries.coeff_rescale,PowerSeries.coeff_C]
  split_ifs with h
  · simp [h]
  rw [mul_zero]

lemma compare_shift [IsDomain S] (P : (PowerSeries S)[X])
    (φ : S →+* PowerSeries S) (a : S)
    (hh : eval₂RingHom (PowerSeries.rescale a) PowerSeries.X P =
      eval₂RingHom φ PowerSeries.X (P.map PowerSeries.constantCoeff)) :
    PowerSeries.constantCoeff (φ (PowerSeries.constantCoeff P.trailingCoeff)) =
      PowerSeries.constantCoeff P.trailingCoeff := by
  let m := P.natTrailingDegree
  have hd : X^m ∣ P := X_pow_dvd_iff.mpr fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h
  obtain ⟨U,hu⟩ := hd
  have ht : P.trailingCoeff = U.coeff 0 := by
    change P.coeff m = _
    rw [hu,mul_comm]
    simpa only [zero_add] using coeff_mul_X_pow U m 0
  rw [hu,Polynomial.map_mul,Polynomial.map_pow,map_X,map_mul,map_pow,map_mul,map_pow] at hh
  have hq := mul_left_cancel₀ (pow_ne_zero m (PowerSeries.X_ne_zero (R:=S))) (show
      PowerSeries.X^m * eval₂RingHom (PowerSeries.rescale a) PowerSeries.X U =
      PowerSeries.X^m * eval₂RingHom φ PowerSeries.X (U.map PowerSeries.constantCoeff)
    by simpa using hh)
  have hv := congrArg PowerSeries.constantCoeff hq
  rw [c_eval,c_eval,coeff_map,rescale_c] at hv
  rw [ht]
  exact hv.symm

end
section
variable {h : ℕ} {E : Type} [Field E]
local notation "B" => (varB : Fin h → R h E)
local notation "K" => (MvPolynomial.C : E →+* R h E)
local notation "T" => (MvPolynomial.X none : R h E)
local notation "sC" => (PowerSeries.C : R h E →+* PowerSeries (R h E))
local notation "sX" => (PowerSeries.X : PowerSeries (R h E))

def branch (p : Fin h → E) (V : Fin h → PowerSeries (R h E)) :
    FPol h E →+* (PowerSeries (R h E))[X] :=
  MvPolynomial.eval₂Hom (C.comp ((sC).comp K))
    (fun i => C (sC (K (p i)) + sX * V i) + X * C (sC (B i)))

lemma branch_center (F : FPol h E) (p : Fin h → E) (V : Fin h → PowerSeries (R h E)) :
    (branch p V F).map PowerSeries.constantCoeff = expandAt p F := by
  have he : (mapRingHom PowerSeries.constantCoeff).comp (branch p V) = expandAt p := by
    apply MvPolynomial.ringHom_ext <;> simp [branch,expandAt]
  exact DFunLike.congr_fun he F

lemma branch_nonzero {F : FPol h E} (hf : F ≠ 0) (p : Fin h → E)
    (V : Fin h → PowerSeries (R h E)) : branch p V F ≠ 0 := by
  intro he
  exact expand_ne hf p (by rw [← branch_center F p V,he,Polynomial.map_zero])

def gen (V : Fin h → PowerSeries (R h E)) : R h E →+* PowerSeries (R h E) :=
  MvPolynomial.eval₂Hom ((sC).comp K)
    (fun i => Option.elim i (sC T) (fun j => sC (B j) + sC T * PowerSeries.rescale T (V j)))

@[simp] lemma gen_B (V : Fin h → PowerSeries (R h E)) (i : Fin h) :
    gen V (B i) = sC (B i) + sC T * PowerSeries.rescale T (V i) := by
  simp [gen,varB]
@[simp] lemma gen_K (V : Fin h → PowerSeries (R h E)) (a : E) :
    gen V (K a) = sC (K a) := by simp [gen]

lemma branch_shift (F : FPol h E) (p : Fin h → E) (V : Fin h → PowerSeries (R h E)) :
    eval₂RingHom (PowerSeries.rescale T) sX (branch p V F) =
    eval₂RingHom (gen V) sX ((branch p V F).map PowerSeries.constantCoeff) := by
  rw [branch_center]
  have he : (eval₂RingHom (PowerSeries.rescale T) sX).comp (branch p V) =
      (eval₂RingHom (gen V) sX).comp (expandAt p) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [branch,expandAt,rescale_C]
    intro i
    simp [branch,expandAt,PowerSeries.rescale_X,rescale_C]
    ring
  exact DFunLike.congr_fun he F

lemma branch_capture (F : FPol h E) (p : Fin h → E) (V : Fin h → PowerSeries (R h E))
    (v : Fin h → E) (hv : ∀ i, PowerSeries.constantCoeff (V i) = K (v i))
    (hn : v ∉ tangents (form F p)) :
    PowerSeries.X ∣ (branch p V F).trailingCoeff := by
  rw [PowerSeries.X_dvd_iff]
  by_contra hh
  apply hn
  apply tangent_intro
  have hg : PowerSeries.constantCoeff.comp (gen V) =
      mapB (fun i => B i + T * K (v i)) T := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    intro i
    cases i with
    | none => simp [gen]
    | some i =>
      change PowerSeries.constantCoeff (gen V (B i)) = mapB _ _ (B i)
      simp [rescale_c,hv]
  have h1 : form F p = PowerSeries.constantCoeff (branch p V F).trailingCoeff := by
    rw [form,← branch_center F p V,trail_map _ _ hh]
  rw [← hg,h1]
  exact compare_shift _ _ _ (branch_shift F p V)
end
end MiMC.Envelope.IncA
end
