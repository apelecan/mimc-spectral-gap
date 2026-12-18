import TentARun
/-!
# Tents with controlled support
Smooth the indicator of an additive block by averaging along a short
progression. Push two copies into the extension field by (x,y) ↦ x + ζy,
using the square root of the sum of squares in each fiber. Tensoring
then preserves a constant overlap. A subgroup needs no smoothing.
-/
open Finset
open scoped Classical
noncomputable section
namespace MiMC.Envelope
open Tent
variable {α E : Type} [Field α] [Fintype α] [Field E] [Fintype E] [Algebra α E]
    {ζ : E} {h s : ℕ}

theorem general_tent (hz : ζ ^ 2 = -1-ζ) (hh : 1 ≤ h)
    (hs : 1 ≤ s) (hq : s ≤ Fintype.card α) :
    HasTent α E ζ h s ((4096*h*s^2)^h) := by
  obtain ⟨V,e,l,hc,hl,hS,hbound⟩ := choose_block hs hq
  let m := Nat.sqrt h+1
  let R := 4*l*m
  let B := run V e R
  let f := smooth B e R
  have hr : 0 < R := by unfold R m; positivity
  have hp : 0 < B.card := card_pos.mpr ⟨0,sub_run hr hc.1⟩
  have hn : (R:ℝ)^2 * B.card ≤ 2 * energy f := smooth_energy V hp
  have he : 0 < energy f := by linarith only [hn,show (0:ℝ) < R^2*(B.card:ℝ) by positivity]
  have hm : (h:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' h).le
  have hd (z : α) (hz : z ∈ run V e l) : 2*h*delta f z ≤ energy f := by
    have hd' : delta f z ≤ (l:ℝ)^2*(2*B.card) := smooth_delta hc hz R
    refine (mul_le_mul_of_nonneg_left hd' (by positivity : (0:ℝ) ≤ 2*h)).trans ?_
    have ht : 8*(h:ℝ)*l^2 ≤ (R:ℝ)^2 := by
      unfold R
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (l:ℝ)),
        show (0:ℝ) ≤ (l:ℝ)^2 * m^2 by positivity]
    linarith only [hn,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg B.card : (0:ℝ) ≤ B.card)]
  obtain ⟨g,hg,hg'⟩ := normalize hh f (smooth_nonneg _ _ _) he hd
  apply tensor hz hh hS hg
  have hc' : (supp g).card ≤ 16*s*m := by
    calc
      _ ≤ 2*B.card := hg'.trans (smooth_card _ _ _)
      _ ≤ 2*(V.card*R) := Nat.mul_le_mul_left 2 (run_card _ _ _)
      _ = 8*(V.card*l)*m := by unfold R; ring
      _ ≤ 8*(2*s)*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hbound)
      _ = _ := by ring
  have hm' : m^2 ≤ 4*h := by
    unfold m
    nlinarith [Nat.sqrt_le h,Nat.sqrt_le_self h]
  refine (Nat.pow_le_pow_left hc' 2).trans ?_
  rw [mul_pow]
  refine (Nat.mul_le_mul_left _ hm').trans ?_
  nlinarith [show 0 ≤ h*s^2 by omega]

theorem subgroup_tent (hz : ζ ^ 2 = -1-ζ) (hh : 1 ≤ h)
    (H : AddSubgroup α) (hs : s ≤ Fintype.card H) :
    HasTent α E ζ h s ((Fintype.card H)^(2*h)) := by
  let S : Finset α := (H : Set α).toFinset
  have hs' : S.card = Fintype.card H := Set.toFinset_card _
  have hmem (x : α) : x ∈ S ↔ x ∈ H := by simp [S]
  have hp : 0 < energy (ind S) := by
    have he : energy (ind S) = (S.card:ℝ) := by
      rw [← ind_mass]
      exact sum_congr rfl fun x _ => by unfold ind; split <;> norm_num
    rw [he,hs']
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0,H.zero_mem⟩⟩)
  have hd (z : α) (hz : z ∈ S) : 2*h*delta (ind S) z ≤ energy (ind S) := by
    have he : ∀ x ∈ S, x+z ∈ S := fun x hx =>
      (hmem _).mpr (H.add_mem ((hmem _).mp hx) ((hmem _).mp hz))
    simpa [delta,ind_translate he] using hp.le
  obtain ⟨g,hg,hg'⟩ := normalize hh (ind S) (ind_nonneg S) hp hd
  rw [pow_mul]
  apply tensor hz hh (hs.trans hs'.ge) hg
  apply Nat.pow_le_pow_left _ 2
  refine hg'.trans ((card_le_card ?_).trans hs'.le)
  intro x hx
  by_contra h
  exact mem_supp.mp hx (by simp [ind,h])

end MiMC.Envelope
end
