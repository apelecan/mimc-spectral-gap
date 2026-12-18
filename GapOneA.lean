import LiftA
import SlowA

/-! # One observation is exactly uniform after one step -/
open Equiv Finset
noncomputable section
namespace MiMC.Envelope
variable {α : Type} [Field α] [Fintype α] [DecidableEq α]
  {hq : Fintype.card α % 3 = 2} {f : (Fin 1 → α) → ℝ}

private lemma one_obs_zero (hf : SlowA hq f) (x : Fin 1 → α) :
    (∑ w, f (cubicStep hq w ∘ x)) = 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun b _ => ?_
  let y := cubicStep hq (a,b,0) (x 0)
  have he (c : α) : cubicStep hq (a,b,c) ∘ x = Function.update x 0 (y+c) := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    rw [hi,Function.update_self,Function.comp_apply,cubicStep_apply]
    unfold y
    rw [cubicStep_apply,add_zero]
  simp_rw [he]
  exact (Equiv.sum_comp (Equiv.addLeft y) (fun z => f (Function.update x 0 z))).trans
    (hf.cancel x 0)

private lemma one_obs_gap (hf : SlowA hq f) : g (cubicStep hq) 1 = 1 := by
  by_contra hg
  have hz (x : Fin 1 → α) : f x = 0 := by
    have hs := hf.eigen 1 x
    have huv (w : Fin 1 → KeyA α) : walkPerm hq 1 w = cubicStep hq (w 0) := by
      simp [walkPerm]
    simp only [huv,Fintype.card_fin,pow_one] at hs
    have he : (∑ w : Fin 1 → KeyA α, f (cubicStep hq (w 0) ∘ x)) = 0 := by
      let e : (Fin 1 → KeyA α) ≃ KeyA α :=
        ⟨fun w => w 0,fun z _ => z,fun w => by
          funext i; rw [show i = 0 from Subsingleton.elim _ _],fun _ => rfl⟩
      exact (Equiv.sum_comp e (fun w => f (cubicStep hq w ∘ x))).trans (one_obs_zero hf x)
    rw [he,zero_div] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left (sub_ne_zero.mpr (Ne.symm hg))
  have h := hf.norm
  simp only [hz,zero_pow (by decide : 2 ≠ 0),sum_const_zero,Fintype.card_fin,pow_one] at h
  exact (Nat.cast_pos.mpr (Fintype.card_pos (α:=α)) : (0:ℝ) < Fintype.card α).ne h

theorem gap_one
    (hq : Fintype.card α%3=2) : g (cubicStep hq) 1 = 1 := by
  rcases (g_le (cubicStep hq) 1).eq_or_lt with h|h
  · exact h
  obtain ⟨f,hf⟩ := slow_exists hq (Fin 1) (by simpa [g_zero] using h)
  exact one_obs_gap hf

end MiMC.Envelope
end
