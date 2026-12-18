import InitialADual
import InitialASecantDefs

/-!
# Interpreting row relations as dual paths

Varying the central key gives the zero-sum condition. Varying the
intermediate and endpoint states matches the incoming and outgoing
covectors, so any nontrivial row dependence is exceptional.
-/
open Finset Equiv
open scoped Classical
noncomputable section
namespace MiMC.Envelope.Initial

variable {α : Type} [Field α] [Fintype α] {h n : ℕ}
variable (hq : Fintype.card α % 3 = 2)

def record (x : Rows α h) (w : Fin n → KeyA α) : Col n h → α
  | .inl (i,j) => if j = 0 then (w i).1 else if j = 1 then (w i).2.1 else (w i).2.2
  | .inr (i,j) => path hq n x w i j

lemma record_injective (x : Rows α h) : Function.Injective (record (n := n) hq x) := by
  intro w w' he
  funext i
  apply Prod.ext
  · exact congrFun he (.inl (i,0))
  · exact Prod.ext (congrFun he (.inl (i,1))) (congrFun he (.inl (i,2)))

lemma record_valid (x y : Rows α h) (w : Fin n → KeyA α)
    (hw : x.trans (walkPerm hq n w).toEmbedding = y) : Valid x y (record hq x w) := by
  refine ⟨path_cube hq x w, ?_, ?_⟩
  · intro j; simp [record,path_zero]
  · intro j; simp [record,path_last,hw]

omit [Fintype α] in
lemma key_test (v : Col n h → α) (c : Row n h → α)
    (hc : ∀ d : Col n h → α, ∑ i, c i * deriv v d i = 0) (i : Fin n) :
    ∑ j, c (.inl (i,j)) = 0 := by
  let d : Col n h → α := Sum.elim (fun p => if p.1 = i ∧ p.2 = 1 then 1 else 0) (fun _ => 0)
  have he := hc d
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,deriv,d,mul_ite] at he
  rw [sum_comm] at he
  simpa using he

omit [Fintype α] in
lemma match_dual (P Q : Fin n → Cov α h) (a b : Cov α h)
    (he : ∀ z : Fin (n+1) → Fin h → α,
      (∑ i, ∑ j, (Q i j*z i.succ j - P i j*z i.castSucc j)) +
        ((∑ j, a j*z 0 j) + (∑ j, b j*z (Fin.last n) j)) = 0) :
    (Fin.cons a Q : Fin (n+1) → Cov α h) = Fin.snoc P (-b) := by
  let l : Fin (n+1) → Cov α h := Fin.cons a Q
  let r : Fin (n+1) → Cov α h := Fin.snoc P (-b)
  have hu (z : Fin (n+1) → Fin h → α) :
      (∑ i, ∑ j, l i j * z i j) = ∑ i, ∑ j, r i j * z i j := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun i => ∑ j, r i j * z i j)]
    have hv := he z
    simp only [sum_sub_distrib] at hv
    simp only [l,r,Fin.cons_zero,Fin.cons_succ,Fin.snoc_last,Fin.snoc_castSucc,
      Pi.neg_apply,neg_mul,sum_neg_distrib]
    linear_combination hv
  funext i j
  have hv := hu (fun k m => if k = i then if m = j then 1 else 0 else 0)
  simpa [mul_ite, sum_ite_irrel] using hv

lemma no_relation (x : Rows α h) (w : Fin n → KeyA α) (hw : ¬ exceptional hq x w)
    (c : Row n h → α)
    (hc : ∀ d : Col n h → α, ∑ i, c i * deriv (record hq x w) d i = 0) : c = 0 := by
  let C (i : Fin n) (j : Fin h) := c (.inl (i,j))
  let a (j : Fin h) := c (.inr (0,j))
  let b (j : Fin h) := c (.inr (1,j))
  let P (i : Fin n) := transport (path hq n x w i.castSucc) (w i).1 (C i)
  let Q (i : Fin n) := transport (path hq n x w i.succ) (-(w i).2.2) (C i)
  let l : Fin (n+1) → Cov α h := Fin.cons a Q
  have hm : l = Fin.snoc P (-b) := by
    apply match_dual
    intro z
    let d : Col n h → α := Sum.elim (fun _ => 0) (fun p => z p.1 p.2)
    have he := hc d
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fin.sum_univ_two] at he
    refine Eq.trans ?_ he
    congr 1
    · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp [C,P,Q,transport,deriv,d,record,sub_eq_add_neg]
      ring
  have hd := dual_path hq x w l C (key_test _ c hc)
    (fun i => by rw [hm,Fin.snoc_castSucc]) (fun i => by simp [l,Q])
  have hl : l 0 = 0 := by
    by_contra h
    exact hw ⟨_,h,hd.1⟩
  obtain ⟨hC,hl'⟩ := hd.2 hl
  have ha : a = 0 := by simpa [l] using hl
  have hb := hl' (Fin.last n)
  rw [hm,Fin.snoc_last,neg_eq_zero] at hb
  funext i
  rcases i with ⟨i,j⟩ | ⟨r,j⟩
  · exact congrFun (hC i) j
  · have h01 : r = 0 ∨ r = 1 := by omega
    rcases h01 with rfl|rfl
    · exact congrFun ha j
    · exact congrFun hb j

end MiMC.Envelope.Initial
