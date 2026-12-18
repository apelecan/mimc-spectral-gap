import EraseAPool
import SlowA
/-! # Eigenfunctions sampled on the pool -/
open Finset Equiv Matrix
open MiMC.Cubic.Dense MiMC.Cubic.Column
noncomputable section
namespace MiMC.Envelope.EraseA
variable {α : Type} [Field α] [Fintype α] [DecidableEq α] {b t : ℕ}
  {hq : Fintype.card α % 3 = 2} {f : (Fin b ⊕ Fin t → α) → ℝ}

theorem pool_eig (hf : SlowA hq f) (n : ℕ) :
    PredictA.eig (walkPerm hq n) (poolTable b t f) ((1-g (cubicStep hq) (b+t))^n) := by
  intro W I X
  let x := Sum.elim (fun i => W (i,I i)) X
  have hh := hf.eigen n x
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hh
  have hx (σ : Perm α) :
      poolTable b t f (σ ∘ W) I (σ ∘ X) = f (σ ∘ x) := by
    apply congrArg f
    funext a
    cases a <;> rfl
  simp only [hx]
  exact hh.symm

theorem pool_eig_one (hf : SlowA hq f) :
    PredictA.eig (cubicStep hq) (poolTable b t f) (1-g (cubicStep hq) (b+t)) := by
  intro W I X
  have hh := pool_eig hf 1 W I X
  rw [pow_one,walk_succ hq 0 (fun σ => poolTable b t f (σ ∘ W) I (σ ∘ X))] at hh
  simpa [walkPerm] using hh

private lemma eig_energy {M I Ω β : Type} [Fintype Ω] [Nonempty Ω] [Fintype β]
    [Fintype M] [Fintype I] [DecidableEq M] [DecidableEq β]
    (σ : Ω → Perm β) (D : (M → β) → Matrix I (Fin t → β) ℝ) {l : ℝ}
    (he : PredictA.eig σ D l) :
    energy σ (fun _ => Equiv.refl I) (act (Fin t)) D = (1-l) * mass D := by
  let A := fun z => rel (fun _ => Equiv.refl I) (act (Fin t)) D (σ z)
  let N := (Fintype.card Ω:ℝ)
  have hp : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α:=Ω))
  have hm (z : Ω) : (∑ W, hs (A z W) (A z W)) = mass D := by
    simp only [mass,hs_squares_rows]
    refine Fintype.sum_equiv (act M (σ z)) _ _ fun W => ?_
    exact sum_congr rfl fun i _ => Fintype.sum_equiv (act (Fin t) (σ z)) _ _ fun X => rfl
  have hz (W : M → β) : (∑ z, hs (A z W) (D W)) = N*l*hs (D W) (D W) := by
    simp only [hs_sum]
    rw [sum_comm, Finset.mul_sum]
    refine sum_congr rfl fun p _ => ?_
    have hh : (∑ z, A z W p.2 p.1) = l * D W p.2 p.1 * N := (eq_div_iff hp.ne').mp
      (he W p.2 p.1) |>.symm
    rw [← sum_mul,hh]
    ring
  have hc : (∑ z, ∑ W, hs (A z W) (D W)) = N*l*mass D := by
    rw [sum_comm]
    simp only [hz,← Finset.mul_sum,mass]
  change (∑ z, ∑ W, dist2 (A z W) (D W)) / (2*N) = _
  simp only [dist2_eq,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,hm,hc,
    sum_const,card_univ,nsmul_eq_mul]
  change (N * mass D + N * mass D - 2 * (N * l * mass D)) / (2 * N) = _
  rw [div_eq_iff (by positivity)]
  ring

theorem pool_energy (hf : SlowA hq f) :
    energy (cubicStep hq) (fun _ => Equiv.refl (Fin b → Bool)) (act (Fin t)) (poolTable b t f) =
      g (cubicStep hq) (b+t) * mass (poolTable b t f) := by
  rw [eig_energy _ _ (pool_eig_one hf),sub_sub_cancel]

local notation "triv" => (fun _ : Perm α => Equiv.refl (Fin b → Bool))

omit [Field α] in
private lemma entry (W : Fin b × Bool → α) (I J : Fin b → Bool) :
    avg triv triv (PredictA.rowGram (poolTable b t f)) W I J = row_avg f W I J := by
  simp only [avg,of_apply,PredictA.rowGram,mul_apply,transpose_apply,Equiv.refl_apply,row_avg,
    relcor,← sum_div]
  congr 1
  rw [sum_comm (s:= (univ : Finset (Fin t → α)))]
  refine sum_congr rfl fun γ _ => ?_
  symm
  refine Fintype.sum_equiv (act (Fin t) γ) _ _ fun X => ?_
  have hx (K : Fin b → Bool) : f (γ ∘ readRow W K X) =
      poolTable b t f (γ ∘ W) K (act (Fin t) γ X) := by
    apply congrArg f
    funext a
    cases a <;> rfl
  rw [hx,hx]

lemma pool_norm (hf : SlowA hq f) : mass (poolTable b t f) =
    (Fintype.card (Fin b × Bool → α):ℝ) * 2^b * (Fintype.card α:ℝ)^t := by
  rw [pool_mass,hf.norm,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,pow_add,pow_mul]
  ring

theorem pool_row (hf : SlowA hq f) (hsize : 100*(b+t)*(b+t) ≤ Fintype.card α) (hi : 1≤b+t) :
    let D := poolTable b t f
    (Fintype.card (Fin b × Bool → α):ℝ) * mass (avg triv triv (PredictA.rowGram D)) ≤
      4*(2/3)^b*(mass D)^2 := by
  dsimp only
  rw [pool_norm hf]
  simp only [mass,hs_squares_rows,entry]
  exact row_comb hf.norm hf.coll hf.cancel hsize hi

end MiMC.Envelope.EraseA
end
