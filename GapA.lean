import KernelA
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.CardEmbedding
/-! # The Poincaré constant for functions reading at most k labels -/
open Finset Equiv
noncomputable section
namespace MiMC.Envelope
variable {α W : Type} [Fintype α] [DecidableEq α] [Fintype W]
def Depends (S : Finset α) (f : Perm α → ℝ) : Prop :=
  ∀ x y : Perm α, (∀ j ∈ S, x j = y j) → f x = f y
def sqmass (f : Perm α → ℝ) : ℝ := ∑ σ, f σ ^ 2
def dir (P : W → Perm α) (f : Perm α → ℝ) : ℝ :=
  (∑ w, ∑ σ : Perm α, (f (P w * σ) - f σ)^2) / (2 * Fintype.card W)
def Good (P : W → Perm α) (k : ℕ) (a : ℝ) : Prop :=
  ∀ S : Finset α, S.card ≤ k → ∀ f : Perm α → ℝ, Depends S f →
    (∑ σ, f σ) = 0 → a * sqmass f ≤ dir P f
def g (P : W → Perm α) (k : ℕ) : ℝ :=
  sSup {a : ℝ | a ≤ 1 ∧ Good P k a}
lemma sqmass_nonneg (u : Perm α → ℝ) : 0 ≤ sqmass u := sum_nonneg fun _ _ => sq_nonneg _
lemma sqmass_zero {u : Perm α → ℝ} (h : sqmass u = 0) (x : Perm α) : u x = 0 :=
  sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (s := univ) (f := fun σ => u σ ^ 2)
    (fun _ _ => sq_nonneg _)).mp h x (mem_univ _))
variable (P : W → Perm α)
lemma dir_nonneg (f : Perm α → ℝ) : 0 ≤ dir P f := by unfold dir; positivity
lemma zero_good (k : ℕ) : Good P k 0 := fun _ _ f _ _ => by
  rw [zero_mul]; exact dir_nonneg P f
lemma le_g {k : ℕ} {a : ℝ} (ha : a ≤ 1) (h : Good P k a) : a ≤ g P k :=
  le_csSup (show BddAbove {x : ℝ | x ≤ 1 ∧ Good P k x} from ⟨1,fun _ hx => hx.1⟩) ⟨ha,h⟩
lemma g_nonneg (k : ℕ) : 0 ≤ g P k := le_g P zero_le_one (zero_good P k)
lemma g_le (k : ℕ) : g P k ≤ 1 := csSup_le ⟨0,zero_le_one,zero_good P k⟩ fun _ h => h.1
lemma g_good (k : ℕ) : Good P k (g P k) := by
  intro S hS f hd hc
  rcases (sqmass_nonneg f).eq_or_lt with h|h
  · rw [← h,mul_zero]; exact dir_nonneg P f
  apply (le_div_iff₀ h).mp
  exact csSup_le ⟨0,zero_le_one,zero_good P k⟩ fun a ha =>
    (le_div_iff₀ h).mpr (ha.2 S hS f hd hc)
lemma g_anti : Antitone (g P) := by
  intro i j hij
  exact le_g P (g_le P j) fun S hS => g_good P j S (hS.trans hij)
lemma g_zero : g P 0 = 1 := by
  refine le_antisymm (g_le P _) (le_g P le_rfl ?_)
  intro S hS f hd hc
  have hh (σ : Perm α) : f σ = f 1 := hd σ 1 (fun x hx => by
    have hpos := card_pos.mpr ⟨x,hx⟩
    omega)
  simp only [hh,sum_const,card_univ,nsmul_eq_mul] at hc
  have h0 := (mul_eq_zero.mp hc).resolve_left (by positivity)
  simp only [sqmass,hh,h0,sq,mul_zero,sum_const_zero]
  exact dir_nonneg P f
end MiMC.Envelope
end
