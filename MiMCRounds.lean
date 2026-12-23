import TheoremA
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A finite-sum proof of the passage from a squared singular gap to total variation

Each block selects an independent uniform member of an indexed family of
permutations. The energy hypothesis is on observables. The resulting bound
is on the total variation distance of the output distribution from uniform.
-/
open Finset Equiv Real
noncomputable section
namespace BlockMixing

variable {Ω K : Type} [Fintype Ω] [Fintype K] (T : K → Perm Ω)

/-- Average on test functions. -/
def test (f : Ω → ℝ) (x : Ω) := (∑ u, f (T u x)) / Fintype.card K

/-- Push an input mass function through a uniformly random block. -/
def push (f : Ω → ℝ) (y : Ω) := (∑ u, f ((T u).symm y)) / Fintype.card K

def energy (f : Ω → ℝ) := ∑ x, f x ^ 2

def contraction (c : ℝ) : Prop :=
  ∀ f : Ω → ℝ, (∑ x, f x) = 0 → energy (test T f) ≤ (1 - c) * energy f

private lemma sumDiv {I : Type} [Fintype I] (f : I → ℝ) (q : ℝ) :
    (∑ i, f i) / q = ∑ i, f i / q := by simp only [div_eq_mul_inv, sum_mul]

lemma push_zero (f : Ω → ℝ) (hf : (∑ x, f x) = 0) : ∑ x, push T f x = 0 := by
  unfold push
  rw [← sumDiv, sum_comm]
  simp only [Equiv.sum_comp, hf, sum_const_zero, zero_div]

lemma adjoint (f g : Ω → ℝ) :
    (∑ x, test T f x * g x) = ∑ y, f y * push T g y := by
  simp only [test, push, div_mul_eq_mul_div, ← mul_div_assoc, sum_mul, mul_sum, ← sumDiv]
  rw [sum_comm, sum_comm (f := fun y u => f y * g ((T u).symm y))]
  congr 1
  exact sum_congr rfl (fun u _ => Fintype.sum_equiv (T u) _ _ fun x => by simp)

lemma dual {c : ℝ} (h : contraction T c) (f : Ω → ℝ) (hf : (∑ x, f x) = 0) :
    energy (push T f) ≤ exp (-c) * energy f := by
  let g := push T f
  have hf0 : 0 ≤ energy f := sum_nonneg fun _ _ => sq_nonneg _
  have hg0 : 0 ≤ energy g := sum_nonneg fun _ _ => sq_nonneg _
  have he : energy g = ∑ x, test T g x * f x := by
    rw [adjoint]
    simp only [energy, g, sq]
  have ht : energy (test T g) ≤ exp (-c) * energy g := by
    refine (h g (push_zero T f hf)).trans (mul_le_mul_of_nonneg_right ?_ hg0)
    linarith only [add_one_le_exp (-c)]
  rcases hg0.eq_or_lt with hz|hp
  · exact hz.ge.trans (mul_nonneg (exp_pos _).le hf0)
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = (∑ x, test T g x * f x)^2 := by change energy g * energy g = _; rw [← he, sq]
    _ ≤ energy (test T g) * energy f := sum_mul_sq_le_sq_mul_sq univ _ _
    _ ≤ (exp (-c) * energy g) * energy f := mul_le_mul_of_nonneg_right ht hf0
    _ = _ := by ring

variable [DecidableEq Ω]
def point (x : Ω) (y : Ω) : ℝ := if y = x then 1 else 0
def law (m : ℕ) (x : Ω) := (push T)^[m] (point x)
def center (m : ℕ) (x y : Ω) := law T m x y - 1 / (Fintype.card Ω : ℝ)
def tv (m : ℕ) (x : Ω) := (∑ y, |center T m x y|) / 2

variable [Nonempty K]
lemma center_succ (m : ℕ) (x : Ω) :
    center T (m+1) x = push T (center T m x) := by
  funext y
  simp only [center, law, Function.iterate_succ_apply', push, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, sub_div]
  rw [mul_div_cancel_left₀ _ (show (Fintype.card K : ℝ) ≠ 0 by exact ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos))]

lemma center_zero (m : ℕ) (x : Ω) : (∑ y, center T m x y) = 0 := by
  letI : Nonempty Ω := ⟨x⟩
  induction m with
  | zero =>
    simp only [center, law, Function.iterate_zero_apply, point, sum_sub_distrib,
      sum_const, card_univ, nsmul_eq_mul]
    simp [show (Fintype.card Ω : ℝ) ≠ 0 by exact ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)]
  | succ m ih =>
    rw [center_succ]
    exact push_zero T _ ih

omit [Nonempty K] in
lemma start (x : Ω) : energy (center T 0 x) ≤ 1 := by
  letI : Nonempty Ω := ⟨x⟩
  have h1 : (∑ y, point x y) = 1 := by simp [point]
  have h2 : (∑ y, point x y ^ 2) = 1 := by simp [point, ite_pow]
  simp only [energy, center, law, Function.iterate_zero_apply, sub_sq, sum_add_distrib,
    sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, ← mul_sum, h1, h2]
  have hn : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  field_simp
  linarith

theorem decay {c : ℝ} (h : contraction T c) (m : ℕ) (x : Ω) :
    energy (center T m x) ≤ exp (-c * m) := by
  induction m with
  | zero => simpa using start T x
  | succ m ih =>
    rw [center_succ, Nat.cast_succ, mul_add, mul_one, add_comm, exp_add]
    exact (dual T h _ (center_zero T m x)).trans (mul_le_mul_of_nonneg_left ih (exp_pos _).le)

/-- A uniform bound for every starting state. -/
theorem tv_bound {c : ℝ} (h : contraction T c) (m : ℕ) (x : Ω) :
    4 * tv T m x ^ 2 ≤ Fintype.card Ω * exp (-c * m) := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Ω => (1 : ℝ))
    (fun y => |center T m x y|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at hcs
  calc
    4 * tv T m x ^ 2 = (∑ y, |center T m x y|) ^ 2 := by unfold tv; ring
    _ ≤ (Fintype.card Ω : ℝ) * energy (center T m x) := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_left (decay T h m x) (Nat.cast_nonneg _)

/-- For a block of two rounds this gives a sufficient number of pairs. -/
theorem enough {c : ℝ} (h : contraction T c) (m : ℕ) (x : Ω) {ε : ℝ} (he : 0 < ε)
    (hm : log (Fintype.card Ω) + 2 * log (1/ε) ≤ c * m) : tv T m x ≤ ε := by
  letI : Nonempty Ω := ⟨x⟩
  have hn : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hex : (Fintype.card Ω : ℝ) * exp (-c * m) ≤ ε ^ 2 := by
    rw [← exp_log hn, ← exp_add, ← exp_log (pow_pos he 2), exp_le_exp, log_pow]
    rw [one_div, log_inv] at hm
    push_cast
    linarith
  nlinarith only [(tv_bound T h m x).trans hex, he, sq_nonneg (tv T m x)]


/-- A block of two rounds with independent keys. -/
def pair (u : K × K) := T u.2 * T u.1

omit [Fintype Ω] [DecidableEq Ω] [Nonempty K] in
lemma push_pair (f : Ω → ℝ) : push (pair T) f = push T (push T f) := by
  funext y
  simp only [push, Fintype.sum_prod_type, ← sumDiv, div_div, Fintype.card_prod, Nat.cast_mul]
  rw [sum_comm]
  rfl

omit [Fintype Ω] [Nonempty K] in
lemma law_succ (n : ℕ) (x : Ω) : law T (n+1) x = push T (law T n x) := by
  simp only [law, Function.iterate_succ_apply']

omit [Nonempty K] in
lemma tv_pair (m : ℕ) (x : Ω) : tv T (2*m) x = tv (pair T) m x := by
  have he : law T (2*m) x = law (pair T) m x := by
    induction m with
    | zero => simp [law]
    | succ n ih =>
      rw [Nat.mul_succ]
      rw [show 2*n + 2 = 2*n + 1 + 1 by rfl, law_succ, law_succ, law_succ]
      rw [ih, push_pair]
  simp only [tv, center, he]

lemma tv_succ (m : ℕ) (x : Ω) : tv T (m+1) x ≤ tv T m x := by
  unfold tv
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [center_succ]
  calc
    _ ≤ ∑ y, (∑ u, |center T m x ((T u).symm y)|) / (Fintype.card K : ℝ) := by
      refine sum_le_sum fun y _ => ?_
      rw [push, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card K) : (0:ℝ) ≤ _)]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← sumDiv, sum_comm]
      have hi (u : K) : (∑ y, |center T m x ((T u).symm y)|) = ∑ y, |center T m x y| :=
        Equiv.sum_comp (T u).symm fun y => |center T m x y|
      simp only [hi, sum_const, card_univ, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ (ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos))

theorem rounds {c : ℝ} (h : contraction (pair T) c) (r : ℕ) (x : Ω) {ε : ℝ} (he : 0 < ε)
    (hr : log (Fintype.card Ω) + 2 * log (1/ε) ≤ c * (r / 2 : ℕ)) : tv T r x ≤ ε := by
  have ha : Antitone (fun m => tv T m x) := antitone_nat_of_succ_le fun m => tv_succ T m x
  apply le_trans (ha (show 2*(r/2) ≤ r by omega))
  change tv T (2*(r/2)) x ≤ ε
  rw [tv_pair]
  exact enough _ h _ _ he hr


variable {α : Type} [Fintype α] [DecidableEq α] {t : ℕ}

omit [DecidableEq α] in
lemma tuple_card : Fintype.card (Fin t ↪ α) ≤ (Fintype.card α)^t := by
  have h := Fintype.card_le_of_injective (fun x : Fin t ↪ α => (x : Fin t → α))
    (fun x y hxy => Function.Embedding.ext fun i => congrFun hxy i)
  simpa only [Fintype.card_fun, Fintype.card_fin] using h

/-- Bound for ordered distinct tuples at every round count. -/
theorem tuple_rounds (R : K → Perm (Fin t ↪ α)) {c : ℝ} (h : contraction (pair R) c)
    (r : ℕ) (x : Fin t ↪ α) {ε : ℝ} (he : 0 < ε)
    (hr : t * log (Fintype.card α) + 2 * log (1/ε) ≤ c * (r / 2 : ℕ)) :
    tv R r x ≤ ε := by
  apply rounds R h r x he
  refine le_trans (add_le_add ?_ le_rfl) hr
  rw [← log_pow]
  letI : Nonempty (Fin t ↪ α) := ⟨x⟩
  exact log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (by exact_mod_cast tuple_card (α := α) (t := t))

end BlockMixing
end

/-! # MiMC with a new uniform key at every round

The common key acts on every coordinate of the embedding. The output law
is given by iterating the push-forward with a fresh key at each step.
-/
namespace MiMC.Envelope
open Real Equiv BlockMixing
noncomputable section

def roundOn {α : Type} [Field α] [Fintype α] (hq : Fintype.card α % 3 = 2)
    (t : ℕ) (a : α) : Perm (Fin t ↪ α) := post (Fin t) (cubicRound hq a)

theorem mimc_pairs {β ν : ℝ} (hb : 0 < β) (hb3 : β < 1/3) (hn : 0 < ν) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ,
    ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α % 3 = 2),
      RangeA α β ν → Q ≤ Fintype.card α →
      ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (Fintype.card α:ℝ)^β →
      ∀ ε : ℝ, 0 < ε → ∀ r : ℕ,
      t * log (Fintype.card α) + 2 * log (1/ε) ≤ c * (r / 2 : ℕ) →
      ∀ x : Fin t ↪ α, tv (roundOn hq t) r x ≤ ε := by
  obtain ⟨c,hc,Q,H⟩ := theorem_A_energy hb hb3 hn
  refine ⟨c,hc,Q,?_⟩
  intro α _ _ _ hq hR hQ t ht htb ε he r hr x
  exact tuple_rounds (roundOn hq t) (H α hq hR hQ t ht htb) r x he hr


private def cost (c : ℝ) := 4 / c + 2 / log 2

private theorem cost_pos {c : ℝ} (hc : 0 < c) : 0 < cost c :=
  add_pos (div_pos (by norm_num) hc) (div_pos (by norm_num) (log_pos (by norm_num)))

private theorem convert_rounds {c ε q : ℝ} (hc : 0 < c) (he : 0 < ε) (he1 : ε < 1)
    (hq : 2 ≤ q) {r t : ℕ} (ht : 1 ≤ t)
    (hr : cost c * (t * log q + log (1/ε)) ≤ r) :
    t * log q + 2 * log (1/ε) ≤ c * (r / 2 : ℕ) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hl := log_le_log (by norm_num : (0:ℝ)<2) hq
  have ha : 0 ≤ log (1/ε) := log_nonneg ((le_div_iff₀ he).mpr (by linarith))
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hq' : log 2 ≤ t * log q := hl.trans
    (le_mul_of_one_le_left (hp.le.trans hl) ht')
  let X := t * log q + log (1/ε)
  have hh : 2 ≤ (2 / log 2) * X := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    unfold X
    linarith
  have hi : (r:ℝ) ≤ 2 * ((r / 2 : ℕ):ℝ) + 1 := by
    exact_mod_cast (show r ≤ 2 * (r / 2) + 1 by omega)
  have h : 4 / c * X ≤ 2 * ((r / 2 : ℕ):ℝ) := by
    change cost c * X ≤ (r:ℝ) at hr
    rw [cost,add_mul] at hr
    linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at h
  unfold X at h
  nlinarith only [h,hq',hp]

/-- The large-field round bound in both parameter ranges. -/
theorem mimc_rounds {β ν : ℝ} (hb : 0 < β) (hb3 : β < 1/3) (hn : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q : ℕ,
    ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α % 3 = 2),
      RangeA α β ν → Q ≤ Fintype.card α →
      ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (Fintype.card α:ℝ)^β →
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ r : ℕ,
      C * (t * log (Fintype.card α) + log (1/ε)) ≤ r →
      ∀ x : Fin t ↪ α, tv (roundOn hq t) r x ≤ ε := by
  obtain ⟨c,hc,Q,H⟩ := mimc_pairs hb hb3 hn
  refine ⟨cost c,cost_pos hc,Q,?_⟩
  intro α _ _ _ hq hR hQ t ht htb ε he he1 r hr
  have hq2 : (2 : ℝ) ≤ Fintype.card α := by
    exact_mod_cast (show 2 ≤ Fintype.card α by omega)
  exact H α hq hR hQ t ht htb ε he r (convert_rounds hc he he1 hq2 ht hr)


/-- No subgroup hypothesis for exponents below one quarter. -/
theorem mimc_rounds_general {β : ℝ} (hb : 0 < β) (hb4 : β < 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q : ℕ,
    ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α % 3 = 2),
      Q ≤ Fintype.card α →
      ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (Fintype.card α:ℝ)^β →
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ r : ℕ,
      C * (t * log (Fintype.card α) + log (1/ε)) ≤ r →
      ∀ x : Fin t ↪ α, tv (roundOn hq t) r x ≤ ε := by
  obtain ⟨C,hC,Q,H⟩ := mimc_rounds hb (by linarith) (show (0:ℝ)<1 by norm_num)
  refine ⟨C,hC,Q,?_⟩
  intro α _ _ _ hq
  exact H α hq (Or.inl hb4)

/-- All admissible field sizes, with an implicit positive absolute exponent. -/
theorem mimc_rounds_all_fields :
    ∃ β₀ C₀ : ℝ, 0 < β₀ ∧ 0 < C₀ ∧
    ∀ (α : Type) [Field α] [Fintype α] [DecidableEq α] (hq : Fintype.card α % 3 = 2),
      ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (Fintype.card α:ℝ)^β₀ →
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ r : ℕ,
      C₀ * (t * log (Fintype.card α) + log (1/ε)) ≤ r →
      ∀ x : Fin t ↪ α, tv (roundOn hq t) r x ≤ ε := by
  obtain ⟨C,hC,Q,H⟩ :=
    mimc_rounds_general (show (0:ℝ)<0.24 by norm_num) (by norm_num)
  let L : ℝ := max (Q:ℝ) 2
  have hL : 1 < L := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_right _ _)
  have hlog := log_pos hL
  let b := min (0.24:ℝ) (log 2 / log L)
  have hb : 0 < b := lt_min (by norm_num) (div_pos (log_pos (by norm_num)) hlog)
  refine ⟨b,max C (cost 1),hb,hC.trans_le (le_max_left _ _),?_⟩
  intro α _ _ _ hq t ht htb ε he he1 r hr
  let q : ℝ := Fintype.card α
  have hq2 : 2 ≤ q := by
    unfold q
    exact_mod_cast (show 2 ≤ Fintype.card α by omega)
  have hp : 0 < q := by linarith
  have hn : 0 ≤ (t:ℝ) * log q + log (1/ε) :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg t) (log_nonneg (by linarith)))
      (log_nonneg ((le_div_iff₀ he).mpr (by linarith)))
  by_cases hQ : Q ≤ Fintype.card α
  · have hqt : (t:ℝ) ≤ q^(0.24:ℝ) :=
      htb.trans (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ q) (min_le_left _ _))
    exact H α hq hQ t ht hqt ε he he1 r
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) hn).trans hr)
  have hl : q < L := by
    have h : q < (Q:ℝ) := by unfold q; exact_mod_cast lt_of_not_ge hQ
    exact h.trans_le (le_max_left _ _)
  have hpow : q^b < 2 := by
    rw [rpow_def_of_pos hp, ← exp_log (by norm_num : (0:ℝ)<2), exp_lt_exp]
    have hbl : b * log L ≤ log 2 := (le_div_iff₀ hlog).mp (min_le_right _ _)
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left (log_lt_log hp hl) hb).trans_le hbl
  have ht2 : t < 2 := by exact_mod_cast htb.trans_lt hpow
  have ht1 : t = 1 := by omega
  subst t
  have hcon : contraction (pair (roundOn hq 1)) 1 := by
    intro f hf
    have h := tuple_gap hq (show 1 ≤ Fintype.card α from Fintype.card_pos) f hf
    rw [gap_one] at h
    exact h
  exact fun x => tuple_rounds _ hcon r x he
    (convert_rounds (by norm_num : (0:ℝ)<1) he he1 hq2 ht
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) hn).trans hr))

end
end MiMC.Envelope

#print axioms MiMC.Envelope.mimc_pairs
#print axioms MiMC.Envelope.mimc_rounds
#print axioms MiMC.Envelope.mimc_rounds_general
#print axioms MiMC.Envelope.mimc_rounds_all_fields
