import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Tactic.Ring

open Polynomial
noncomputable section
namespace MiMC.Envelope

theorem exists_third_root (α : Type) [Field α] [Fintype α] (hq : Fintype.card α % 3 = 2) :
    ∃ E : Type, ∃ (_ : Field E) (_ : Fintype E) (_ : Algebra α E) (ζ : E),
      ζ^2 = -1-ζ ∧ ζ ≠ 1 := by
  let f : α[X] := X^2 + (X + C 1)
  have hf : f.natDegree ≠ 0 := by
    unfold f
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_add_C,natDegree_X_pow]; decide),
      natDegree_X_pow]
    decide
  let E := f.SplittingField
  letI : Finite E := Module.finite_of_finite α
  letI : Fintype E := Fintype.ofFinite E
  obtain ⟨z,hz⟩ := exists_root_of_splits (algebraMap α E) (SplittingField.splits f)
    (degree_ne_of_natDegree_ne hf)
  have hz' : z^2 + (z+1) = 0 := by simpa [f] using hz
  refine ⟨E, inferInstance, inferInstance, inferInstance,z,?_,?_⟩
  · rw [eq_neg_iff_add_eq_zero.mpr hz']
    ring
  intro h
  rw [h] at hz'
  have h3 : (3:E) = 0 := by convert hz' using 1; ring
  have h3' : (3:α) = 0 := by
    apply (algebraMap α E).injective
    rw [map_zero,map_ofNat]; exact h3
  letI : CharP α 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr (by simpa)
  obtain ⟨n,_,hn⟩ := FiniteField.card α 3
  have hh : 3 ∣ Fintype.card α := hn.symm ▸ dvd_pow_self _ (show (n:ℕ) ≠ 0 from n.ne_zero)
  exact absurd (Nat.mod_eq_zero_of_dvd hh) (by omega)

end MiMC.Envelope
end
