import KernelA
import IncLeftA

/-!
# Dual certificates of deficient paths

For a fixed nonzero input covector l, a multiplier c for the next cubic
equations must have zero sum and satisfy lᵢ = 3(xᵢ+a)²cᵢ. The sum condition
determines the missing component even at a pole. Existence forces the
shift to be a root of the obstruction polynomial. The output covector
is nonzero, so this test can be repeated at every step.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace MiMC.Envelope.Initial
variable {α : Type} [Field α] [Fintype α] {h n : ℕ}
abbrev Rows (α : Type) (h : ℕ) := Fin h ↪ α
abbrev Cov (α : Type) (h : ℕ) := Fin h → α

theorem char_ne_three (hq : Fintype.card α % 3 = 2) : (3:α) ≠ 0 := by
  intro hc
  letI : CharP α 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr (by simpa)
  obtain ⟨n,_,hn⟩ := FiniteField.card α 3
  have hh : 3 ∣ Fintype.card α := hn.symm ▸ dvd_pow_self _ (show (n:ℕ) ≠ 0 from n.ne_zero)
  exact absurd (Nat.mod_eq_zero_of_dvd hh) (by omega)

def move (hq : Fintype.card α % 3 = 2) (x : Rows α h) (k : KeyA α) :=
  x.trans (cubicStep hq k).toEmbedding

def transport (x : Rows α h) (a : α) (c : Cov α h) : Cov α h :=
  fun i => c i * (3 * (x i + a)^2)

omit [Fintype α] in
lemma transport_eq (h3 : (3:α) ≠ 0) {x : Rows α h} {a : α} {c d : Cov α h}
    (hc : ∑ i, c i = 0) (hd : ∑ i, d i = 0)
    (he : transport x a c = transport x a d) : c = d := by
  have hne (j : Fin h) (hj : x j + a ≠ 0) : c j = d j :=
    mul_right_cancel₀ (mul_ne_zero h3 (pow_ne_zero 2 hj)) (congrFun he j)
  funext i
  by_cases hi : x i + a = 0
  · have hs : ∑ j ∈ univ.erase i, c j = ∑ j ∈ univ.erase i, d j := by
      apply sum_congr rfl
      intro j hj
      exact hne _ (fun hja => (mem_erase.mp hj).1 (x.injective (add_right_cancel (hja.trans hi.symm))))
    rw [← add_sum_erase _ _ (mem_univ i),hs] at hc
    rw [← add_sum_erase _ _ (mem_univ i)] at hd
    exact add_right_cancel (hc.trans hd.symm)
  · exact hne _ hi

omit [Fintype α] in
lemma transport_zero (h3 : (3:α) ≠ 0) {x : Rows α h} {a : α} {c : Cov α h}
    (hc : ∑ i, c i = 0) (he : transport x a c = 0) : c = 0 :=
  transport_eq (x := x) (a := a) h3 hc (by simp) (by rw [he]; ext; simp [transport])

omit [Fintype α] in
lemma root_of_transport {x : Rows α h} {a : α} {c : Cov α h}
    (hc : ∑ i, c i = 0) : (IncA.obstruction x (transport x a c)).eval a = 0 := by
  rw [IncA.obstruction_eval]
  calc
    _ = (∑ i, c i) * (3 * ∏ j, (x j + a)^2) := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [← prod_erase_mul _ _ (mem_univ i)]
      unfold transport
      ring
    _ = _ := by rw [hc,zero_mul]

def survives (hq : Fintype.card α % 3 = 2) :
    (n : ℕ) → Rows α h → Cov α h → (Fin n → KeyA α) → Prop
  | 0, _, _, _ => True
  | n+1, x, l, w =>
    ∃ c : Cov α h, (∑ i, c i) = 0 ∧ transport x (w 0).1 c = l ∧
      survives hq n (move hq x (w 0))
        (transport (move hq x (w 0)) (-(w 0).2.2) c) (Fin.tail w)

def exceptional (hq : Fintype.card α % 3 = 2) (x : Rows α h)
    (w : Fin n → KeyA α) := ∃ l : Cov α h, l ≠ 0 ∧ survives hq n x l w

lemma survive_count (hq : Fintype.card α % 3 = 2) (n : ℕ)
    (x : Rows α h) (l : Cov α h) (hl : l ≠ 0) :
    #(univ.filter fun w => survives hq n x l w) ≤ (2*h * (Fintype.card α)^2)^n := by
  induction n generalizing x l with
  | zero => rw [pow_zero]; exact (card_le_univ _).trans (by simp)
  | succ n ih =>
    let A := IncA.obstruction x l
    let T := univ.filter (fun k : KeyA α => A.eval k.1 = 0)
    have hT : #T ≤ 2*h * (Fintype.card α)^2 := by
      have hsub : T ⊆ A.roots.toFinset ×ˢ (univ : Finset (α × α)) := by
        intro k hk
        rw [mem_product,Multiset.mem_toFinset,Polynomial.mem_roots (IncA.obstruction_ne x l hl)]
        exact ⟨(mem_filter.mp hk).2,mem_univ _⟩
      refine (card_le_card hsub).trans ?_
      rw [card_product,card_univ,Fintype.card_prod,sq]
      exact Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans
        (A.card_roots'.trans (IncA.obstruction_degree x l)))
    let e := Fin.consEquiv (n := n) (fun _ => KeyA α)
    let N := 2*h * (Fintype.card α)^2
    classical
    have hcnt (k : KeyA α) :
        #(univ.filter fun w => survives hq (n+1) x l (e (k,w))) ≤
          if A.eval k.1 = 0 then N^n else 0 := by
      let S := univ.filter (fun w => survives hq (n+1) x l (e (k,w)))
      by_cases hs : S.Nonempty
      · obtain ⟨w,hw⟩ := hs
        have hf (w : Fin n → KeyA α) (hw : w ∈ S) :
            ∃ c : Cov α h, (∑ i, c i) = 0 ∧ transport x k.1 c = l ∧
              survives hq n (move hq x k) (transport (move hq x k) (-k.2.2) c) w := by
          simpa [survives,e] using (mem_filter.mp hw).2
        obtain ⟨c,hc,he,_⟩ := hf w hw
        have hr : A.eval k.1 = 0 := by
          unfold A
          rw [← he]
          exact root_of_transport hc
        have hn : transport (move hq x k) (-k.2.2) c ≠ 0 := by
          intro hz
          have hc0 := transport_zero (char_ne_three hq) hc hz
          apply hl
          rw [← he,hc0]
          ext; simp [transport]
        rw [if_pos hr]
        refine le_trans (card_le_card ?_) (ih (move hq x k) _ hn)
        intro z hz
        obtain ⟨d,hd,hd',ht⟩ := hf z hz
        have hd0 := transport_eq (char_ne_three hq) hd hc (hd'.trans he.symm)
        subst d
        exact mem_filter.mpr ⟨mem_univ _,ht⟩
      · change #S ≤ _
        rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
        exact Nat.zero_le _
    rw [card_filter, ← Equiv.sum_comp e,Fintype.sum_prod_type,pow_succ']
    simp_rw [← card_filter]
    refine (sum_le_sum fun k _ => hcnt k).trans ?_
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hT

lemma exceptional_count (hq : Fintype.card α % 3 = 2) (n : ℕ) (x : Rows α h) :
    #(univ.filter fun w : Fin n → KeyA α => exceptional hq x w) ≤
      Fintype.card α ^ h * (2*h * (Fintype.card α)^2)^n := by
  let S := univ.filter (fun l : Cov α h => l ≠ 0)
  let T (l : Cov α h) := univ.filter (fun w => survives hq n x l w)
  have hc : #S ≤ Fintype.card α ^ h := (card_le_univ _).trans (by simp [Cov])
  have hs : (univ.filter fun w : Fin n → KeyA α => exceptional hq x w) ⊆ S.biUnion T := by
    intro w hw
    obtain ⟨l,hl,ht⟩ := (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  refine ((card_le_card hs).trans card_biUnion_le).trans ?_
  refine (sum_le_sum fun l hl => survive_count hq n x l (mem_filter.mp hl).2).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

def path (hq : Fintype.card α % 3 = 2) :
    (n : ℕ) → Rows α h → (Fin n → KeyA α) → Fin (n+1) → Rows α h
  | 0, x, _ => fun _ => x
  | n+1, x, w => Fin.cons x (path hq n (move hq x (w 0)) (Fin.tail w))

variable (hq : Fintype.card α % 3 = 2)

lemma path_zero (x : Rows α h) (w : Fin n → KeyA α) : path hq n x w 0 = x := by
  cases n <;> simp [path]

lemma path_succ (x : Rows α h) (w : Fin n → KeyA α) (i : Fin n) :
    path hq n x w i.succ = move hq (path hq n x w i.castSucc) (w i) := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [path, path_zero]
    | succ i =>
      simpa only [path, Fin.succ_castSucc, Fin.cons_succ, Fin.tail] using
        ih (move hq x (w 0)) (Fin.tail w) i

lemma path_last (x : Rows α h) (w : Fin n → KeyA α) :
    path hq n x w (Fin.last n) = x.trans (walkPerm hq n w).toEmbedding := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [path, ← Fin.succ_last,Fin.cons_succ,ih,walkPerm]
    rfl

lemma path_cube (x : Rows α h) (w : Fin n → KeyA α) (i : Fin n) (j : Fin h) :
    (path hq n x w i.succ j - (w i).2.2)^3 =
      (path hq n x w i.castSucc j + (w i).1)^3 + (w i).2.1 := by
  rw [path_succ]
  unfold move
  rw [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,cubicStep_apply,add_sub_cancel_right]
  exact (cubePerm hq).apply_symm_apply _

/-- A dual path with nonzero initial covector witnesses the exceptional event.
Starting with zero forces every multiplier to vanish. -/
lemma dual_path (x : Rows α h) (w : Fin n → KeyA α) (l : Fin (n+1) → Cov α h)
    (c : Fin n → Cov α h) (hc : ∀ i, ∑ j, c i j = 0)
    (hin : ∀ i, transport (path hq n x w i.castSucc) (w i).1 (c i) = l i.castSucc)
    (hout : ∀ i, transport (path hq n x w i.succ) (-(w i).2.2) (c i) = l i.succ) :
    survives hq n x (l 0) w ∧ (l 0 = 0 → (∀ i, c i = 0) ∧ (∀ i, l i = 0)) := by
  induction n generalizing x with
  | zero =>
    refine ⟨trivial,fun h0 => ⟨fun i => Fin.elim0 i,fun i => ?_⟩⟩
    rw [show i = 0 by omega,h0]
  | succ n ih =>
    obtain ⟨hs,hz⟩ := ih (move hq x (w 0)) (Fin.tail w) (Fin.tail l) (Fin.tail c)
      (fun i => hc i.succ)
      (fun i => by simpa only [path, Fin.succ_castSucc, Fin.cons_succ, Fin.tail] using hin i.succ)
      (fun i => by simpa only [path, Fin.cons_succ, Fin.tail] using hout i.succ)
    have hi := hin 0
    rw [Fin.castSucc_zero,path_zero] at hi
    have ho := hout 0
    rw [path_succ, Fin.castSucc_zero,path_zero] at ho
    constructor
    · exact ⟨c 0,hc 0,hi,by rw [ho]; exact hs⟩
    · intro h0
      have hc0 := transport_zero (char_ne_three hq) (hc 0) (hi.trans h0)
      have hl0 : Fin.tail l 0 = 0 := by
        change l (0 : Fin (n+1)).succ = 0
        rw [← ho,hc0]
        ext; simp [transport]
      obtain ⟨hc',hl'⟩ := hz hl0
      exact ⟨Fin.cases hc0 hc', Fin.cases h0 hl'⟩

end MiMC.Envelope.Initial
