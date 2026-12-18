import MeansA
import EraseA
import LiftA
import SampleFromHeatA
/-! # The comparison at the worst length

Bundle each admissible field so that the threshold and constant stay
uniform across characteristics and extension degrees.
-/
open Finset Equiv
noncomputable section
namespace MiMC.Envelope
open EraseA

private structure ModelA (β ν : ℝ) where
  carrier : Type
  [fieldInst : Field carrier]
  [finiteInst : Fintype carrier]
  [eqInst : DecidableEq carrier]
  admissible : Fintype.card carrier % 3 = 2
  range : RangeA carrier β ν

attribute [local instance] ModelA.fieldInst ModelA.finiteInst ModelA.eqInst

private def witnesses {β ν : ℝ} (x : ModelA β ν) (b t : ℕ) (D : RootLoss) : Prop :=
  ∃ f : (Fin b ⊕ Fin t → x.carrier) → ℝ, SlowA x.admissible f ∧ D = lossA f

theorem short_lists_of_fixed {β ν : ℝ} (hb : 0 < β) (hb3 : β < 1/3) (hn : 0 < ν)
    (hfixed : ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ,
      ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α%3=2),
      RangeA α β ν → Q ≤ Fintype.card α → c ≤ g (cubicStep hq) k) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ,
    ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α % 3 = 2),
      RangeA α β ν → Q ≤ Fintype.card α →
      ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (Fintype.card α:ℝ)^β → c ≤ g (cubicStep hq) k := by
  obtain ⟨δ,hd,hd4,H⟩ := sample_from_heat hb hb3 hn
  obtain ⟨C,m₀,Q₁,hS⟩ := H (1/1000) (by norm_num)
  let q (x : ModelA β ν) := Fintype.card x.carrier
  let G (x : ModelA β ν) := g (cubicStep x.admissible)
  have hF : ∀ k, ∃ c : ℝ, 0<c ∧ ∃ Q : ℕ, ∀ x, Q ≤ q x → c ≤ G x k := by
    intro k
    obtain ⟨c,hc,Q,hq⟩ := hfixed k
    exact ⟨c,hc,Q,fun x => hq x.carrier x.admissible x.range⟩
  suffices ∃ c : ℝ, 0<c ∧ ∃ Q : ℕ, ∀ x, Q ≤ q x →
      ∀ k : ℕ, 1≤k → (k:ℝ) ≤ (q x:ℝ)^β → c ≤ G x k by
    obtain ⟨c,hc,Q,hq⟩ := this
    refine ⟨c,hc,Q,?_⟩
    intro α _ _ _ hα hr
    exact hq { carrier := α, admissible := hα, range := hr }
  refine close_A hb hb3 hd hd4 q G (fun _ => g_zero _) (fun _ => g_nonneg _)
    (fun _ => g_anti _) hF witnesses ?_ ?_ C m₀ Q₁ ?_
  · intro x b t _ hdrop
    obtain ⟨f,hf⟩ := slow_exists x.admissible (Fin b ⊕ Fin t)
      (by simpa only [Fintype.card_sum,Fintype.card_fin] using hdrop)
    refine ⟨lossA f,⟨f,hf,rfl⟩,?_⟩
    change 0 < mass (poolTable b t f)
    rw [pool_norm hf]
    positivity
  · rintro x b t D ⟨f,hf,rfl⟩ hM ht T ε hT he hmin hcent
    exact shortening (cubicStep x.admissible) (poolTable b t f)
      (by simp [mul_comm]) rfl ht hT he hmin hM (pool_dep f hf.cancel) (pool_energy hf) hcent
  · rintro x b t D hQ ⟨f,hf,rfl⟩ ht hu hm hsize hq c hc hc1 hlo hδ
    exact predict_loss hf ht hu hq hc hc1 hlo hδ
      (hS x.carrier x.admissible x.range hQ _ hm hsize)

end MiMC.Envelope
end
