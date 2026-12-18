import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Eliminating the cube roots

Multiplying over all choices of cube roots makes a polynomial invariant
under rescaling any one variable by a cube root of unity. Every monomial
that survives has all exponents divisible by three.
-/

noncomputable section
open Finset MvPolynomial
namespace MiMC.Envelope
namespace OrbitProduct

variable {h : ℕ} {K : Type} [CommRing K]

def scale (w : Fin h → K) : MvPolynomial (Fin h) K →+* MvPolynomial (Fin h) K :=
  eval₂Hom C (fun i => C (w i) * X i)

lemma scale_monomial (w : Fin h → K) (m : Fin h →₀ ℕ) (c : K) :
    scale w (monomial m c) = C (∏ i, w i ^ m i) * monomial m c := by
  rw [scale, eval₂Hom_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), map_prod]
  simp only [mul_pow, prod_mul_distrib, map_pow]
  exact mul_left_comm _ _ _

lemma coeff_scale (w : Fin h → K) (m : Fin h →₀ ℕ) (F : MvPolynomial (Fin h) K) :
    coeff m (scale w F) = (∏ i, w i ^ m i) * coeff m F := by
  induction F using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [scale_monomial, coeff_C_mul, coeff_monomial]
    by_cases e : n = m
    · subst n
      rfl
    · simp [e]
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]

lemma degree_scale (w : Fin h → K) (F : MvPolynomial (Fin h) K) :
    (scale w F).totalDegree ≤ F.totalDegree := by
  apply totalDegree_le_of_support_subset
  intro m hm
  rw [mem_support_iff, coeff_scale] at hm
  rw [mem_support_iff]
  exact right_ne_zero_of_mul hm

lemma eval_scale {R : Type} [CommRing R] (φ : K →+* R) (x : Fin h → R)
    (w : Fin h → K) (F : MvPolynomial (Fin h) K) :
    eval₂ φ x (scale w F) = eval₂ φ (fun i => φ (w i) * x i) F := by
  suffices (eval₂Hom φ x).comp (scale w) =
      eval₂Hom φ (fun i => φ (w i) * x i) by
    exact RingHom.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, scale, eval₂Hom_C, eval₂Hom_C, eval₂Hom_C]
  · intro i
    rw [RingHom.comp_apply, scale, eval₂Hom_X', map_mul, eval₂Hom_C,
      eval₂Hom_X', eval₂Hom_X']

lemma scale_scale (w u : Fin h → K) (F : MvPolynomial (Fin h) K) :
    scale w (scale u F) = scale (fun i => w i * u i) F := by
  change eval₂ C (fun i => C (w i) * X i) (scale u F) =
    eval₂ C (fun i => C (w i * u i) * X i) F
  rw [eval_scale]
  simp only [map_mul, mul_left_comm, mul_assoc]

variable (ω : Fin 3 → K) (hω : ∀ i, ω i ^ 3 = 1) (hinj : Function.Injective ω)

def orbit (F : MvPolynomial (Fin h) K) := ∏ a : Fin h → Fin 3, scale (ω ∘ a) F

lemma degree_orbit (F : MvPolynomial (Fin h) K) :
    (orbit ω F).totalDegree ≤ 3^h * F.totalDegree := by
  refine (totalDegree_finset_prod _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin h → Fin 3, F.totalDegree := sum_le_sum (fun _ _ => degree_scale _ _)
    _ = _ := by simp

variable [IsDomain K]

include hω hinj in
lemma roots_complete {z : K} (hz : z^3 = 1) : ∃ i, ω i = z := by
  by_contra! hne
  let f : Option (Fin 3) → K := fun a => match a with
    | none => z
    | some i => ω i
  have hf : Function.Injective f := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · exact (hne _ hab.symm).elim
    · exact (hne _ hab).elim
    · exact congrArg some (hinj hab)
  let P : Polynomial K := Polynomial.X ^ 3 - Polynomial.C 1
  have hd : P.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hf
    · intro i
      cases i <;> simp [P, f, hz, hω]
    · simp [hd]
  simp [hP] at hd

include hω hinj in
lemma perm_roots {z : K} (hz : z^3 = 1) :
    ∃ e : Equiv.Perm (Fin 3), ∀ i, ω (e i) = z * ω i := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hex : ∀ i, ∃ j, ω j = z * ω i := fun i =>
    roots_complete ω hω hinj (by rw [mul_pow, hz, hω, one_mul])
  choose e he using hex
  have hi : Function.Injective e := by
    intro i j h
    apply hinj
    apply mul_left_cancel₀ hz0
    rw [← he, ← he, h]
  exact ⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨hi, rfl⟩), he⟩

include hω hinj in
lemma invariant (w : Fin h → K) (hw : ∀ i, w i ^ 3 = 1) (F : MvPolynomial (Fin h) K) :
    scale w (orbit ω F) = orbit ω F := by
  choose e he using fun i => perm_roots ω hω hinj (hw i)
  let π : Equiv.Perm (Fin h → Fin 3) := Equiv.piCongrRight e
  unfold orbit
  rw [map_prod]
  refine Eq.trans ?_ (Equiv.prod_comp π (fun a => scale (ω ∘ a) F))
  apply prod_congr rfl
  intro a _
  rw [scale_scale]
  have eq : (fun i => w i * (ω ∘ a) i) = ω ∘ π a := by
    funext i
    exact (he i (a i)).symm
  rw [eq]

omit [IsDomain K] in
lemma three_dvd {z : K} (hz : z ^ 3 = 1) (hz1 : z ≠ 1) {n : ℕ} (hn : z ^ n = 1) :
    3 ∣ n := by
  have he : z ^ (n % 3) = 1 := by
    rw [← Nat.mod_add_div n 3, pow_add, pow_mul, hz, one_pow, mul_one] at hn
    exact hn
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h | h | h
  · exact Nat.dvd_of_mod_eq_zero h
  · rw [h, pow_one] at he
    exact (hz1 he).elim
  · rw [h] at he
    rw [show 3 = 2 + 1 by decide, pow_succ, he, one_mul] at hz
    exact (hz1 hz).elim

include hω hinj in
lemma support_dvd (F : MvPolynomial (Fin h) K) (m : Fin h →₀ ℕ)
    (hm : m ∈ (orbit ω F).support) (i : Fin h) : 3 ∣ m i := by
  have hex : ∃ j, ω j ≠ 1 := by
    by_contra! he
    exact (show (0 : Fin 3) ≠ 1 by decide) (hinj ((he 0).trans (he 1).symm))
  obtain ⟨j, hj⟩ := hex
  let w : Fin h → K := fun k => if k = i then ω j else 1
  have hw : ∀ k, w k ^ 3 = 1 := by
    intro k
    by_cases h : k = i <;> simp [w, h, hω]
  apply three_dvd (hω j) hj
  have eq := congrArg (coeff m) (invariant ω hω hinj w hw F)
  rw [coeff_scale, prod_eq_single i (by intro k _ hk; simp [w, hk]) (by simp)] at eq
  have hwj : w i = ω j := if_pos rfl
  rw [hwj] at eq
  apply mul_right_cancel₀ (mem_support_iff.mp hm)
  rw [one_mul]
  exact eq

def descend (v : Fin h → K) (P : MvPolynomial (Fin h) K) : Polynomial K :=
  ∑ m ∈ P.support, Polynomial.C (coeff m P) *
    ∏ i, (Polynomial.X + Polynomial.C (v i)) ^ (m i / 3)

lemma degree_descend (v : Fin h → K) (P : MvPolynomial (Fin h) K) :
    (descend v P).natDegree ≤ P.totalDegree := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hle := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp)] at hle
  refine le_trans (sum_le_sum ?_) hle
  intro i _
  refine Polynomial.natDegree_pow_le.trans ?_
  rw [Polynomial.natDegree_X_add_C, mul_one]
  exact Nat.div_le_self _ _

omit [IsDomain K] in
lemma eval_descend (v : Fin h → K) (P : MvPolynomial (Fin h) K)
    (hd : ∀ m ∈ P.support, ∀ i, 3 ∣ m i)
    {R : Type} [CommRing R] (φ : K →+* R) (c : R) (x : Fin h → R)
    (hx : ∀ i, x i ^ 3 = φ (v i) + c) :
    Polynomial.eval₂ φ c (descend v P) = eval₂ φ x P := by
  unfold descend
  conv_rhs => rw [P.as_sum, eval₂_sum]
  rw [Polynomial.eval₂_finset_sum]
  apply sum_congr rfl
  intro m hm
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_finset_prod,
    eval₂_monomial, Finsupp.prod_fintype _ _ (by simp)]
  apply congrArg (φ (coeff m P) * ·)
  apply prod_congr rfl
  intro i _
  rw [Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_C,
    Polynomial.eval₂_X, add_comm, ← hx, ← pow_mul, Nat.mul_div_cancel' (hd m hm i)]

end OrbitProduct

open OrbitProduct in
/-- The product over all choices of the cube roots is a single polynomial in
the translation parameter, uniformly over commutative target rings. -/
theorem norm_incidence {h : ℕ} {K : Type} [CommRing K] [IsDomain K]
    (ω : Fin 3 → K) (hω : ∀ i, ω i ^ 3 = 1) (hinj : Function.Injective ω)
    (F : MvPolynomial (Fin h) K) (v : Fin h → K) :
    ∃ J : Polynomial K, J.natDegree ≤ 3^h * F.totalDegree ∧
      ∀ {R : Type} [CommRing R] (φ : K →+* R) (c : R) (x : Fin h → R),
        (∀ i, x i ^ 3 = φ (v i) + c) →
        Polynomial.eval₂ φ c J =
          ∏ a : Fin h → Fin 3, MvPolynomial.eval₂ φ (fun i => φ (ω (a i)) * x i) F := by
  refine ⟨descend v (orbit ω F), (degree_descend _ _).trans (degree_orbit _ _), ?_⟩
  intro R _ φ c x hx
  rw [eval_descend v _ (support_dvd ω hω hinj F) φ c x hx, orbit, eval₂_prod]
  exact prod_congr rfl (fun a _ => eval_scale φ x (ω ∘ a) F)

end MiMC.Envelope
