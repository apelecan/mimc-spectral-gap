import ShortListsA
import FixedLengthsA
import SingularA

/-! # Theorem A. A constant two-round squared singular gap for cubic MiMC

For any fixed 0 < β < 1/4, all sufficiently large admissible fields have
a common positive gap at every list length from 1 to q^β. With an additive
subgroup in the specified window the same conclusion holds for β < 1/3.
Both constants are uniform in the prime, extension degree, and list length.

* `theorem_A` gives the two ranges together.
* `theorem_A_general` removes the subgroup parameter in the first range.
* `theorem_A_energy` states the estimate on every centered test function.

The state space `Fin k ↪ α` consists of lists with distinct entries.
Each pair of shifts is shared by the entire list. See `twoRounds_apply`
for the round formula and `squaredSingular` for the Rayleigh quotient.
-/
open Equiv Finset
noncomputable section
namespace MiMC.Envelope

theorem short_lists {β ν : ℝ} (hb : 0 < β) (hb3 : β < 1/3) (hn : 0 < ν) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ,
    ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α % 3 = 2),
      RangeA α β ν → Q ≤ Fintype.card α →
      ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (Fintype.card α:ℝ)^β → c ≤ g (cubicStep hq) k :=
  short_lists_of_fixed hb hb3 hn (fixed_lengths hb hb3 hn)

/-- Theorem A, including its additive subgroup extension. -/
theorem theorem_A {β ν : ℝ} (hb : 0 < β) (hb3 : β < 1/3) (hn : 0 < ν) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ,
    ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α % 3 = 2),
      (β < 1/4 ∨ ∃ H : AddSubgroup α, (Fintype.card α:ℝ)^(β+ν) ≤ (Nat.card H:ℝ) ∧
        (Fintype.card α:ℝ)^β * (Nat.card H:ℝ)^2 ≤ (Fintype.card α:ℝ)^(1-ν)) →
      Q ≤ Fintype.card α → ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (Fintype.card α:ℝ)^β →
      c ≤ 1 - squaredSingular hq k := by
  obtain ⟨c,hc,Q,H⟩ := short_lists hb hb3 hn
  refine ⟨c,hc,Q,?_⟩
  intro α _ _ _ hq hR hQ k hk hkb
  exact (H α hq hR hQ k hk hkb).trans (comparison_to_singular hq (short_le_card hb3 hkb))

/-- The unconditional field range. No choice of a subgroup is needed. -/
theorem theorem_A_general {β : ℝ} (hb : 0 < β) (hb4 : β < 1/4) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ,
    ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α % 3 = 2),
      Q ≤ Fintype.card α → ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (Fintype.card α:ℝ)^β →
      c ≤ 1 - squaredSingular hq k := by
  obtain ⟨c,hc,Q,H⟩ := theorem_A hb (by linarith) (show (0:ℝ) < 1 by norm_num)
  refine ⟨c,hc,Q,?_⟩
  intro α _ _ _ hq
  exact H α hq (Or.inl hb4)

/-- The same contraction in finite sums, with no optimization over functions. -/
theorem theorem_A_energy {β ν : ℝ} (hb : 0 < β) (hb3 : β < 1/3) (hn : 0 < ν) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ,
    ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α % 3 = 2),
      RangeA α β ν → Q ≤ Fintype.card α →
      ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (Fintype.card α:ℝ)^β →
      ∀ F : (Fin k ↪ α) → ℝ, (∑ x, F x) = 0 →
      (∑ x : Fin k ↪ α, ((∑ u, F (x.trans (twoRounds hq u).toEmbedding)) /
        Fintype.card (α × α))^2) ≤ (1-c) * ∑ x, F x^2 := by
  obtain ⟨c,hc,Q,H⟩ := short_lists hb hb3 hn
  refine ⟨c,hc,Q,?_⟩
  intro α _ _ _ hq hR hQ k hk hkb F hF
  refine (tuple_gap hq (short_le_card hb3 hkb) F hF).trans ?_
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left (H α hq hR hQ k hk hkb) _)
    (sum_nonneg fun _ _ => sq_nonneg _)

end MiMC.Envelope
end

#print axioms MiMC.Envelope.theorem_A
#print axioms MiMC.Envelope.theorem_A_general
#print axioms MiMC.Envelope.theorem_A_energy
