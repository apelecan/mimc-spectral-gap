import LiftABase
import EigenA

/-! # A strict gap drop yields a normalized, cancelling eigenfunction -/
open Equiv Finset
noncomputable section
namespace MiMC.Envelope

theorem slow_exists {α : Type} [Field α] [Fintype α] [DecidableEq α]
    (hq : Fintype.card α % 3 = 2) (I : Type) [Fintype I] [DecidableEq I]
    (hd : g (cubicStep hq) (Fintype.card I) < g (cubicStep hq) (Fintype.card I-1)) :
    ∃ F : (I → α) → ℝ, SlowA hq F := by
  obtain ⟨S,hs,f,hf,he⟩ := attained (cubicStep hq) hd
  obtain ⟨j,hj⟩ := Lift.slots hs
  obtain ⟨F,hcoll,hcomp⟩ := Lift.extend j hj hf.1
  rw [← hs] at he hd
  refine Lift.normalize hq j hcoll hcomp hf.2.2 ?_ ?_
  · exact Lift.cancel_coord j hj hcoll hcomp (fun ht v hv => drop_orthogonal hq hf he hd ht v hv)
  intro σ
  rw [← hs]
  exact move_eigen hq hf he σ

end MiMC.Envelope
end
