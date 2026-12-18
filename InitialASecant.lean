import InitialASecantDefs
import Mathlib.Tactic.LinearCombination
/-! # Quadratic divided differences for the path equations -/
open MvPolynomial Finset
noncomputable section
namespace MiMC.Envelope.Initial

variable {n h : ℕ} {α : Type} [Field α]
local notation "V" => Col n h
local notation "R" => Row n h

private def slope (p : MvPolynomial V α) (a : α) : MvPolynomial V α :=
  p^2 + p*C a + C a^2

private lemma deg_slope (p : MvPolynomial V α) (a : α) (hp : p.totalDegree ≤ 1) :
    (slope p a).totalDegree ≤ 2 := by
  unfold slope
  refine (totalDegree_add ..).trans (max_le
    ((totalDegree_add ..).trans (max_le ((totalDegree_pow ..).trans ?_)
      ((totalDegree_mul ..).trans ?_))) ((totalDegree_pow ..).trans ?_))
  all_goals try rw [totalDegree_C]
  all_goals omega

private def sec (v : V → α) : R → V → MvPolynomial V α
  | .inl (i,j), k =>
    let a := slope (n:=n) (h:=h) (X (.inr (i.succ,j)) - X (.inl (i,2)))
      (v (.inr (i.succ,j)) - v (.inl (i,2)))
    let b := slope (n:=n) (h:=h) (X (.inr (i.castSucc,j)) + X (.inl (i,0)))
      (v (.inr (i.castSucc,j)) + v (.inl (i,0)))
    ((if k = .inr (i.succ,j) then a else 0) - (if k = .inl (i,2) then a else 0)) -
    ((if k = .inr (i.castSucc,j) then b else 0) + (if k = .inl (i,0) then b else 0)) -
    (if k = .inl (i,1) then 1 else 0)
  | .inr (s,j), k => if k = .inr (if s = 0 then 0 else Fin.last n,j) then 1 else 0

private lemma deg_sec (v : V → α) (r : R) (k : V) : (sec v r k).totalDegree ≤ 2 := by
  rcases r with ⟨i,j⟩|⟨i,j⟩
  · simp only [sec]
    refine (totalDegree_sub ..).trans (max_le ((totalDegree_sub ..).trans
      (max_le ((totalDegree_sub ..).trans (max_le ?_ ?_))
        ((totalDegree_add ..).trans (max_le ?_ ?_)))) ?_)
    all_goals split
    all_goals try solve | simp
    all_goals
      apply deg_slope
      first | refine (totalDegree_add ..).trans ?_ | refine (totalDegree_sub ..).trans ?_
      simp
  · simp only [sec]
    split_ifs <;> simp

private lemma sec_apply (w v d : V → α) (i : Fin n) (j : Fin h) :
    ∑ k, eval v (sec w (.inl (i,j)) k) * d k =
    (let a := v (.inr (i.succ,j)) - v (.inl (i,2))
     let b := w (.inr (i.succ,j)) - w (.inl (i,2))
     let c := v (.inr (i.castSucc,j)) + v (.inl (i,0))
     let e := w (.inr (i.castSucc,j)) + w (.inl (i,0))
     (a^2 + a*b + b^2) * (d (.inr (i.succ,j)) - d (.inl (i,2))) -
      (c^2 + c*e + e^2) * (d (.inr (i.castSucc,j)) + d (.inl (i,0))) -
      d (.inl (i,1))) := by
  conv_lhs =>
    simp only [sec,map_sub,map_add,apply_ite (eval v),map_zero,map_one,sub_mul,add_mul,
      ite_mul,zero_mul,one_mul,sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  simp only [slope,map_add,map_sub,map_pow,map_mul,eval_C,eval_X,mul_add,mul_sub]

private lemma sec_end (w v d : V → α) (i : Fin 2) (j : Fin h) :
    ∑ k, eval v (sec w (.inr (i,j)) k) * d k = d (.inr (if i = 0 then 0 else Fin.last n,j)) := by
  simp only [sec,apply_ite (eval v),map_zero,map_one,ite_mul,zero_mul,one_mul,
    sum_ite_eq',mem_univ,if_true]

private lemma sec_deriv (v d : V → α) (r : R) :
    deriv v d r = ∑ k, eval v (sec v r k) * d k := by
  rcases r with ⟨i,j⟩|⟨i,j⟩
  · rw [sec_apply,deriv]
    dsimp only
    ring
  · rw [sec_end,deriv]

private lemma sec_zero (x y : Fin h ↪ α) (w v : V → α) (hw : Valid x y w) (hv : Valid x y v)
    (r : R) : ∑ k, eval v (sec w r k) * (v k - w k) = 0 := by
  rcases r with ⟨i,j⟩|⟨i,j⟩
  · rw [sec_apply w v (fun k => v k - w k) i j]
    dsimp only
    linear_combination hv.1 i j - hw.1 i j
  · rw [sec_end w v (fun k => v k - w k) i j]
    split
    · rw [hv.2.1 j,hw.2.1 j,sub_self]
    · rw [hv.2.2 j,hw.2.2 j,sub_self]

theorem secant_count [Fintype α] [DecidableEq α] (x y : Fin h ↪ α) (S : Finset (V → α))
    (hs : ∀ v ∈ S, Valid x y v)
    (hr : ∀ v ∈ S, ∀ c : R → α, (∀ d : V → α, ∑ i, c i * deriv v d i = 0) → c = 0) :
    S.card ≤ 16^(Fintype.card V) * (Fintype.card α)^(Fintype.card V - Fintype.card R) := by
  refine regular_count S sec (fun v _ => deg_sec v) (fun w hw v hv =>
    sec_zero x y w v (hs w hw) (hs v hv)) ?_
  intro v hv c hc
  apply hr v hv c
  intro d
  simp only [sec_deriv,Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← Finset.sum_mul,hc,zero_mul,sum_const_zero]

end MiMC.Envelope.Initial
end
