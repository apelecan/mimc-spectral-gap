import MiMCLongLists
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.PowerSeries.Order

/-!
# A universal perturbation at singular and regular zeros

A formal perturbation variable and a separate indeterminate in
each coordinate define the tangent form at every zero.
-/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace MiMC.Envelope.IncA
variable {h : ℕ} {E : Type} [Field E]
abbrev R (h : ℕ) (E : Type) [Field E] := MvPolynomial (Option (Fin h)) E
abbrev FPol (h : ℕ) (E : Type) [Field E] := MvPolynomial (Fin h) E

def varB (i : Fin h) : R h E := MvPolynomial.X (some i)
def mapB (v : Fin h → R h E) (t : R h E) : R h E →+* R h E :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => Option.elim i t v)

local notation "B" => (varB : Fin h → R h E)
local notation "K" => (MvPolynomial.C : E →+* R h E)
local notation "T" => (MvPolynomial.X none : R h E)

@[simp] lemma mapB_var (v : Fin h → R h E) (t : R h E) (i : Fin h) :
    mapB v t (varB i) = v i := by simp [mapB,varB]
@[simp] lemma mapB_C (v : Fin h → R h E) (t : R h E) (x : E) :
    mapB v t (K x) = K x := by simp [mapB]
@[simp] lemma mapB_None (v : Fin h → R h E) (t : R h E) :
    mapB v t T = t := by simp [mapB]

lemma mapB_comp (u v : Fin h → R h E) (t s : R h E) :
    (mapB u t).comp (mapB v s) =
      mapB (fun i => mapB u t (v i)) (mapB u t s) := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp
  intro i
  cases i with
  | none => simp
  | some j => exact (congrArg (mapB u t) (mapB_var v s j)).trans (mapB_var (fun i => mapB u t (v i)) (mapB u t s) j).symm

def expandAt (p : Fin h → E) : FPol h E →+* (R h E)[X] :=
  MvPolynomial.eval₂Hom (C.comp K) (fun i => C (K (p i)) + X * C (B i))

lemma expand_ne {F : FPol h E} (hf : F ≠ 0) (p : Fin h → E) : expandAt p F ≠ 0 := by
  let undo : R h E →+* FPol h E := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => Option.elim i 0 (fun j => MvPolynomial.X j - MvPolynomial.C (p j)))
  have he : (undo.comp (evalRingHom 1)).comp (expandAt p) = RingHom.id (FPol h E) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [expandAt,undo]
    intro i
    simp [expandAt,undo,varB]
  intro hz
  have he' := DFunLike.congr_fun he F
  simp only [RingHom.comp_apply, RingHom.id_apply, hz, map_zero] at he'
  exact hf he'.symm

def form (F : FPol h E) (p : Fin h → E) := (expandAt p F).trailingCoeff

lemma form_fixed (F : FPol h E) (p : Fin h → E) (s : R h E) :
    mapB B s (form F p) = form F p := by
  have he : (mapRingHom (mapB B s)).comp (expandAt p) = expandAt p := by
    apply MvPolynomial.ringHom_ext <;> simp [expandAt]
  have he' : (expandAt p F).map (mapB B s) = expandAt p F := DFunLike.congr_fun he F
  rw [form, trailingCoeff, ← coeff_map, he']

lemma form_sub (F : FPol h E) (p : Fin h → E) (u : Fin h → R h E) (s : R h E) :
    mapB u s (form F p) = mapB u 0 (form F p) := by
  have he := congrArg (mapB u s) (form_fixed F p 0)
  rw [← RingHom.comp_apply,mapB_comp] at he
  simpa using he.symm

lemma form_zero {F : FPol h E} {p : Fin h → E} (hz : MvPolynomial.eval p F = 0) (s : R h E) :
    mapB 0 s (form F p) = 0 := by
  have he : (mapRingHom (mapB (0 : Fin h → R h E) s)).comp (expandAt p) =
      (C.comp K).comp (MvPolynomial.eval p) := by
    apply MvPolynomial.ringHom_ext <;> simp [expandAt]
  have he' : (expandAt p F).map (mapB 0 s) = C (K (MvPolynomial.eval p F)) :=
    DFunLike.congr_fun he F
  rw [form, trailingCoeff, ← coeff_map, he', hz, map_zero, map_zero, coeff_zero]

def tangents (U : R h E) : Submodule E (Fin h → E) where
  carrier := {v | ∀ (u : Fin h → R h E) (s : R h E),
    mapB (fun i => u i + s * K (v i)) 0 U = mapB u 0 U}
  zero_mem' := by
    intro u s
    simp
  add_mem' := by
    intro v w hv hw u s
    simp only [Pi.add_apply,map_add,mul_add,← add_assoc]
    exact (hw _ s).trans (hv u s)
  smul_mem' := by
    intro a v hv u s
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,← mul_assoc]
    exact hv u (s * K a)

lemma tangent_intro {F : FPol h E} {p v : Fin h → E}
    (he : mapB (fun i => B i + T * K (v i)) T (form F p) = form F p) :
    v ∈ tangents (form F p) := by
  intro u s
  have hs := congrArg (mapB u s) he
  rw [← RingHom.comp_apply,mapB_comp] at hs
  simpa only [map_add,map_mul,mapB_var,mapB_None,mapB_C,form_sub] using hs

lemma proper {F : FPol h E} (hF : F ≠ 0) (p : Fin h → E)
    (hz : MvPolynomial.eval p F = 0) : tangents (form F p) ≠ ⊤ := by
  intro ht
  have hstep (s : Finset (Fin h)) :
      mapB (fun i => if i ∈ s then 0 else B i) 0 (form F p) = form F p := by
    induction s using Finset.induction_on with
    | empty => simpa using form_fixed F p 0
    | @insert j s hj ih =>
      let u : Fin h → R h E := fun i => if i ∈ s then 0 else B i
      have hv : (Pi.single j (1:E) : Fin h → E) ∈ tangents (form F p) := by
        rw [ht]; exact Submodule.mem_top
      have h0 := hv u (-(B j))
      have hu : (fun i => u i + -(B j) * K ((Pi.single j (1:E) : Fin h → E) i)) =
          (fun i => if i ∈ insert j s then 0 else B i) := by
        funext i
        by_cases he : i = j
        · subst i; simp [u,hj]
        simp [u,he]
      rw [hu] at h0
      exact h0.trans ih
  have h0 : mapB 0 0 (form F p) = form F p := by simpa using hstep univ
  exact expand_ne hF p (trailingCoeff_eq_zero.mp (h0.symm.trans (form_zero hz 0)))
end MiMC.Envelope.IncA
end
