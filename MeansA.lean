import EraseAEnergy
import CloseA
import ColCombA
import PredictAColumn
import PredictARow
import PostTransferA

/-! # Two bounds on the invariant mass of the Gram roots -/
open Equiv Finset Real
noncomputable section
namespace MiMC.Envelope
open EraseA PredictA MiMC.Cubic.Column
variable {α : Type} [Field α] [Fintype α] [DecidableEq α] {b t : ℕ}
  {hq : Fintype.card α % 3 = 2} {f : (Fin b ⊕ Fin t → α) → ℝ}

def lossA (f : (Fin b ⊕ Fin t → α) → ℝ) : RootLoss :=
  let D := poolTable b t f
  ⟨mass D, mass (avg (fun _ => Equiv.refl _) (fun _ => Equiv.refl _) (rows D)),
    mass (avg (act (Fin t)) (act (Fin t)) (cols D))⟩

theorem predict_loss (hf : SlowA hq f)
    (ht : 1≤t) (hu : t≤2*b) (hsize : 100*(b+t)*(b+t)≤Fintype.card α)
    {δ c : ℝ} (hc : 0<c) (hc1 : c≤1)
    (hlo : 2*((b+t:ℕ):ℝ)≤Fintype.card α*c^2)
    (hδ : exp ((1-δ)*log (Fintype.card α))≤Fintype.card α*c^2)
    {C : ℕ} (hs : SampleA hq C δ (1/1000) (2*b)) :
    (lossA f).Predicted (Fintype.card α) b t C c (1-g (cubicStep hq) (b+t)) := by
  let D := poolTable b t f
  obtain ⟨n,hC,H⟩ := hs
  let σ := walkPerm hq n
  let l := (1-g (cubicStep hq) (b+t))^n
  have hm : Fintype.card (Fin b × Bool) = 2*b := by simp [mul_comm]
  have hM : mass D = (Fintype.card (Fin b × Bool → α):ℝ)*2^b*(Fintype.card α:ℝ)^t :=
    pool_norm hf
  have hpos : 0<mass D := by rw [hM]; positivity
  have he : eig σ D l := pool_eig hf n
  have hs' := H (Fin b × Bool) hm
  refine ⟨n,hC,?_,?_⟩
  · refine (predict_row σ D he).trans ?_
    let R := (Fintype.card α:ℝ)^(t-1) * exp ((1/1000:ℝ)*(2*b))
    have htop (W : Fin b × Bool → α) :
        postMean σ W (fun x y => (agree σ x y:ℝ)^t) ≤ R := by
      refine post_row_bound σ W t ht ?_
      have h := hs' W 1 (by omega)
      rw [pow_one (min _ _),Nat.cast_mul,Nat.cast_ofNat] at h
      exact h.trans (min_le_left _ _)
    have hsum := sum_le_sum (s:=univ) (fun W _ => htop W)
    rw [sum_const,card_univ,nsmul_eq_mul] at hsum
    have hm0 : 0 ≤ mass (avg (fun _ => Equiv.refl _) (fun _ => Equiv.refl _) (rowGram D)) :=
      sum_nonneg fun _ _ => hs_nonneg _
    refine (mul_le_mul_of_nonneg_right hsum hm0).trans ?_
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right (pool_row hf hsize (by omega))
      (show 0≤R by unfold R; positivity)).trans ?_
    dsimp only [lossA,R]
    exact le_of_eq (by ring)
  · refine (predict_col σ D he).trans ?_
    have hlo' : 2*((b+t:ℕ):ℝ) ≤ c*Fintype.card α := by
      have hc2 : c^2 ≤ c := by nlinarith
      exact hlo.trans (by rw [mul_comm c]; gcongr)
    have hcor := relcor_bound hf.norm hf.coll hf.cancel (by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
      exact le_trans (by gcongr; norm_num) hsize) hc
      (by rwa [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin])
    have htop (W : Fin b × Bool → α) :
        postMean σ W (fun x y => colMatch D W ((σ x)⁻¹ * σ y)) ≤
          4*(4*c)^t*(2:ℝ)^b*(Fintype.card α:ℝ)^t := by
      apply post_col_bound σ W t b _ hc (by
        rw [Nat.cast_add] at hlo; linarith [Nat.cast_nonneg (α:=ℝ) b])
      · intro x y
        have hz := col_comb hf.coll hc hc1 hcor W ((σ x)⁻¹ * σ y)
        rw [fixed_agree] at hz
        exact hz
      · refine (hs' W t hu).trans (pow_le_pow_left₀ (by positivity) ?_ _)
        exact (min_le_right _ _).trans hδ
    have hsum := sum_le_sum (s:=univ) (fun W _ => htop W)
    rw [sum_const,card_univ,nsmul_eq_mul] at hsum
    refine (mul_le_mul_of_nonneg_left hsum hpos.le).trans ?_
    change mass D * _ ≤ _ * (mass D)^2
    rw [hM]
    exact le_of_eq (by ring)
end MiMC.Envelope
end
