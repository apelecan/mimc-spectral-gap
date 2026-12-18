import IncRightA

/-!
# Polynomial incidences for the cubic walk

Every incidence can be charged to one of its endpoints. A translation
line is charged at most `3*h` times. A curve, counting all cube-root
branches, is charged at most `3^h*d` times. The extension field can be
any field containing three distinct cube roots of unity.
-/

open Finset
open scoped Classical
noncomputable section
namespace MiMC.Envelope

theorem incidenceA {α E : Type} [Field α] [Fintype α] [Field E]
    (hq : Fintype.card α % 3 = 2) (ι : α →+* E) (ω : Fin 3 → E)
    (h3 : (3:E) ≠ 0) (hω : ∀ i, ω i ^ 3 = 1) (hinj : Function.Injective ω)
    {h d : ℕ} (F : MvPolynomial (Fin h) E) (hF : F ≠ 0) (hd : F.totalDegree ≤ d) :
    ∃ left : (Fin h ↪ α) → (Fin h → Fin 3) → (Fin h → E) → Prop,
      (∀ u : Fin h ↪ α, ∀ a : Fin h → Fin 3, ∀ W : Fin h → E,
        #(univ.filter fun z : α => left (u.trans (Equiv.addRight z).toEmbedding) a
          (fun j => W j - ω (a j) * ι z)) ≤ 3*h) ∧
      ∀ v : Fin h ↪ α, ∀ Y : Fin h → E,
        #(univ.filter fun w : α × (Fin h → Fin 3) =>
          let x := (v.trans (Equiv.addRight w.1).toEmbedding).trans (cubePerm hq)⁻¹.toEmbedding
          MvPolynomial.eval (fun j => ω (w.2 j) * ι (x j) + Y j) F = 0 ∧ ¬left x w.2 Y)
          ≤ 3^h*d := by
  refine ⟨IncA.leftEvent ι ω F, IncA.left_bound ι ω h3 hω hF, ?_⟩
  intro v Y
  exact (IncA.right_bound ι ω hq h3 hω hinj hF v Y).trans (Nat.mul_le_mul_left _ hd)

end MiMC.Envelope
end
