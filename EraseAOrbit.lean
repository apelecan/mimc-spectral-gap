import EraseABase
import GapA
/-! # A Poincaré inequality for a table using a specified set of coordinates -/
open Finset Equiv Matrix
open MiMC.Cubic.Dense MiMC.Cubic.Column
noncomputable section
namespace MiMC.Envelope.EraseA

variable {α M I J W : Type} [Fintype α] [DecidableEq α] [Fintype W]

/-- The centered part of an entry pays the gap at any upper bound on its length. -/
lemma orbit_entry (P : W → Perm α) {j : ℕ} {a ε c : ℝ} (ha : 0 ≤ a)
    (he : 0 ≤ ε) (hc : c ≤ 2) (hl : 0 < j → a*c ≤ g P j + ε)
    (f : Perm α → ℝ) (hd : ∃ S : Finset α, S.card ≤ j ∧ Depends S f) :
    let m := (∑ σ, f σ) / (Fintype.card (Perm α):ℝ)
    a * (c * sqmass f - 2 * (Fintype.card (Perm α):ℝ) * m^2)
      ≤ dir P f + ε * sqmass f := by
  intro m
  let u (σ : Perm α) := f σ - m
  let N := (Fintype.card (Perm α) : ℝ)
  have hp : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α := Perm α))
  have hm : (∑ σ, f σ) = N * m := (mul_div_cancel₀ _ hp.ne').symm
  have hz : (∑ σ, u σ) = 0 := by
    simp only [u,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    exact sub_eq_zero.mpr hm
  obtain ⟨S,hS,hdep⟩ := hd
  have hu : Depends S u := fun x y h => congrArg (· - m) (hdep x y h)
  have hg : a*c*sqmass u ≤ dir P u + ε * sqmass u := by
    by_cases h : 0 < j
    · linarith only [g_good P j S hS u hu hz,
        mul_le_mul_of_nonneg_right (hl h) (sqmass_nonneg u)]
    · have hs : S = ∅ := card_eq_zero.mp (by omega)
      have hx (σ : Perm α) : u σ = 0 := by
        have hh (τ : Perm α) : u τ = u σ := hu τ σ (by simp [hs])
        have hc' : (∑ τ, u τ) = ∑ _ : Perm α, u σ := sum_congr rfl fun τ _ => hh τ
        rw [hz,sum_const,card_univ,nsmul_eq_mul] at hc'
        exact (mul_eq_zero.mp hc'.symm).resolve_left hp.ne'
      have h0 : sqmass u = 0 := by simp [sqmass,hx]
      rw [h0,mul_zero,mul_zero,add_zero]
      exact dir_nonneg P _
  have hE : dir P u = dir P f := by simp only [dir,u,sub_sub_sub_cancel_right]
  have hM : sqmass u = sqmass f - N*m^2 := by
    simp only [sqmass,u,sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,
      ← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    rw [hm]
    unfold N
    ring
  rw [hE,hM] at hg
  change a * (c * sqmass f - 2 * N * m^2) ≤ _
  linarith only [hg,mul_nonneg he (mul_nonneg hp.le (sq_nonneg m)),
    mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hc)) (mul_nonneg hp.le (sq_nonneg m))]

variable [Fintype M] [DecidableEq M] [Fintype I] [Fintype J]

omit [DecidableEq α] in
private lemma move_sum {G : Type} [Fintype G] (F : (M → α) → I → J → G → ℝ) :
    (∑ X, ∑ i, ∑ j, ∑ g, F X i j g) = ∑ g, ∑ X, ∑ i, ∑ j, F X i j g := by
  rw [sum_comm (s := (univ : Finset G))]
  refine sum_congr rfl fun X _ => ?_
  rw [sum_comm (s := (univ : Finset G))]
  exact sum_congr rfl fun i _ => sum_comm

omit [DecidableEq α] in
lemma rel_mass (e : Perm α → Perm I) (k : Perm α → Perm J)
    (D : Tab α M I J) (σ : Perm α) :
    mass (rel e k D σ) = mass D := by
  simp only [mass,hs_squares_rows]
  refine Fintype.sum_equiv (act M σ) _ _ fun X => ?_
  refine Fintype.sum_equiv (e σ) _ _ fun i => ?_
  exact Fintype.sum_equiv (k σ) _ _ fun j => rfl

omit [DecidableEq α] in
lemma energy_motion (P : W → Perm α) (e : Perm α → Perm I) (k : Perm α → Perm J)
    (D : Tab α M I J) :
    energy P e k D = (∑ w, mass (rel e k D (P w)-D)) / (2 * Fintype.card W) := rfl

private lemma orbit_mass (e : Perm α → Perm I) (k : Perm α → Perm J)
    (D : Tab α M I J) :
    (∑ X, ∑ i, ∑ j, sqmass (fun σ => rel e k D σ X i j)) =
      (Fintype.card (Perm α):ℝ) * mass D := by
  unfold sqmass
  rw [move_sum,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_congr rfl fun σ _ => ?_
  rw [← rel_mass e k D σ]
  simp only [mass,hs_squares_rows]

private lemma orbit_energy (P : W → Perm α) (e : Perm α → Perm I) (k : Perm α → Perm J)
    (em : ∀ σ τ, e (σ*τ) = e σ * e τ) (km : ∀ σ τ, k (σ*τ) = k σ * k τ)
    (D : Tab α M I J) :
    (∑ X, ∑ i, ∑ j, dir P (fun σ => rel e k D σ X i j)) =
      (Fintype.card (Perm α):ℝ) * energy P e k D := by
  simp only [dir,energy_motion,← sum_div,← mul_div_assoc]
  congr 1
  rw [move_sum,Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [move_sum,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_congr rfl fun σ _ => ?_
  rw [← rel_mass e k (rel e k D (P w)-D) σ]
  simp only [mass,hs_squares_rows,rel,em,km,Perm.mul_apply,submatrix_apply,
    Pi.sub_apply,Matrix.sub_apply]
  rfl

lemma orbit_bound (P : W → Perm α) (e : Perm α → Perm I) (k : Perm α → Perm J)
    (em : ∀ σ τ, e (σ*τ) = e σ * e τ) (km : ∀ σ τ, k (σ*τ) = k σ * k τ)
    (D : Tab α M I J) {n : ℕ} {a ε c : ℝ} (ha : 0 ≤ a)
    (he : 0 ≤ ε) (hc : c ≤ 2) (hl : 0 < n → a*c ≤ g P n + ε)
    (hd : ∀ X i j, ∃ S : Finset α, S.card ≤ n ∧ Depends S (fun σ => rel e k D σ X i j)) :
    a * (c * mass D - 2*mass (avg e k D)) ≤ energy P e k D + ε * mass D := by
  let N := (Fintype.card (Perm α):ℝ)
  have h (X : M → α) (i : I) (j : J) :
      a * (c * sqmass (fun σ => rel e k D σ X i j) - 2 * N * avg e k D X i j ^ 2)
        ≤ dir P (fun σ => rel e k D σ X i j) + ε * sqmass (fun σ => rel e k D σ X i j) :=
    orbit_entry P ha he hc hl _ (hd X i j)
  have hs := sum_le_sum (s := univ) fun X _ =>
    sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h X i j
  simp only [← Finset.mul_sum,sum_sub_distrib,sum_add_distrib] at hs
  have hm : (∑ X, ∑ i, ∑ j, avg e k D X i j ^ 2) = mass (avg e k D) := by
    simp only [mass,hs_squares_rows]
  rw [orbit_mass,orbit_energy P e k em km,hm] at hs
  apply le_of_mul_le_mul_left _ (show 0 < N by unfold N; exact_mod_cast (Fintype.card_pos (α := Perm α)))
  unfold N at *
  linarith only [hs]

end MiMC.Envelope.EraseA
end
