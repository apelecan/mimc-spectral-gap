import CoreA
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.EquivFin

/-! # Cubing and the symmetrization of two rounds -/
open Equiv Finset
noncomputable section
namespace MiMC.Envelope
variable {α : Type} [Field α] [Fintype α]

theorem cube_roundtrip (h : Fintype.card α % 3 = 2) (x : α) :
    (x^3)^((2 * Fintype.card α - 1) / 3) = x := by
  have hc : 2 ≤ Fintype.card α := by omega
  by_cases hx : x = 0
  · subst x
    rw [zero_pow (by decide : 3≠0),zero_pow (by omega)]
  rw [← pow_mul,show 3*((2*Fintype.card α-1)/3) = (Fintype.card α - 1)*2+1 by omega,
    pow_succ,pow_mul,FiniteField.pow_card_sub_one_eq_one x hx, one_pow,one_mul]

def cubePerm (h : Fintype.card α % 3 = 2) : Perm α where
  toFun x := x^3
  invFun x := x^((2*Fintype.card α-1)/3)
  left_inv := cube_roundtrip h
  right_inv x := by
    change (x^((2 * Fintype.card α - 1) / 3))^3 = x
    rw [← pow_mul,mul_comm,pow_mul,cube_roundtrip h]

def cubicRound (h : Fintype.card α % 3 = 2) (z : α) : Perm α :=
  cubePerm h * Equiv.addRight z

def twoRounds (h : Fintype.card α % 3 = 2) (u : α × α) : Perm α :=
  cubicRound h u.2 * cubicRound h u.1

def cubicStep (h : Fintype.card α % 3 = 2) (w : α × α × α) : Perm α :=
  Equiv.addRight w.2.2 * (cubePerm h)⁻¹ * Equiv.addRight w.2.1 * cubePerm h *
    Equiv.addRight w.1

theorem cubicRound_apply (h : Fintype.card α % 3 = 2) (z x : α) :
    cubicRound h z x = (x + z) ^ 3 := rfl

theorem twoRounds_apply (h : Fintype.card α % 3 = 2) (u : α × α) (x : α) :
    twoRounds h u x = ((x + u.1) ^ 3 + u.2) ^ 3 := rfl

theorem cubicStep_apply (h : Fintype.card α % 3 = 2) (w : α × α × α) (x : α) :
    cubicStep h w x = ((x + w.1) ^ 3 + w.2.1) ^ ((2 * Fintype.card α - 1) / 3)
      + w.2.2 := rfl

def post (I : Type) {A : Type} (σ : Perm A) : Perm (I ↪ A) where
  toFun i := i.trans σ.toEmbedding
  invFun i := i.trans σ.symm.toEmbedding
  left_inv i := Function.Embedding.ext fun j => σ.symm_apply_apply (i j)
  right_inv i := Function.Embedding.ext fun j => σ.apply_symm_apply (i j)
end MiMC.Envelope
end
