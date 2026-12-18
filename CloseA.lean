import MinA
import GrowParamsA

/-! # Abstract reduction to two estimates and shortening

An index x encodes a field satisfying the relevant size and subgroup
conditions. The predicate roots x b t records the three masses computed
from one table, before normalization. Keeping it as a predicate allows
multiple eigenfunctions and tables at the same length.

No constant in the conclusion depends on the choice of field or length.
-/
open Real
noncomputable section
namespace MiMC.Envelope
open EraseA

/-- Total mass and invariant mass of each square root. -/
structure RootLoss where
  mass : ℝ
  row : ℝ
  col : ℝ

/-- The quantitative statements to be obtained from the prediction tests.
The two bounds are for the same number of walk steps. -/
def RootLoss.Predicted (D : RootLoss) (q b t C : ℕ) (c l : ℝ) : Prop :=
  ∃ n : ℕ, n ≤ C*(2*b) ∧
    (l^n*D.row)^2 ≤
      (4*(2/3:ℝ)^b * (q:ℝ)^(t-1) * exp ((1/1000:ℝ)*(2*b))) * D.mass^2 ∧
    (l^n*D.col)^2 ≤ (4*(4*c)^t) * D.mass^2

private lemma small_root {l X A i : ℝ} (hl : 0 < l) (hm : 0 < A) (hi : 0 < i)
    (h : (l*X)^2 ≤ (l/(20000*i^3))^2*A^2) :
    20000*i^3*X ≤ A := by
  rw [← mul_pow] at h
  have hh := le_of_sq_le_sq h (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hh
  exact le_of_mul_le_mul_left (by linarith only [hh]) hl

theorem RootLoss.small {D : RootLoss} {b t q C i : ℕ} {l c : ℝ}
    (hM : 0 < D.mass) (hi : 0 < i) (hl : 0 < l) (he : D.Predicted q b t C c l)
    (hn : ∀ n : ℕ, n ≤ C*(2*b) →
      4*(2/3:ℝ)^b * (q:ℝ)^(t-1) * exp ((1/1000:ℝ)*(2*b)) ≤ (l^n/(20000*(i:ℝ)^3))^2 ∧
      4*(4*c)^t ≤ (l^n/(20000*(i:ℝ)^3))^2) :
    10000*(i:ℝ)^3*(D.row + D.col) ≤ D.mass := by
  obtain ⟨n,hc,hr,hs⟩ := he
  obtain ⟨nr,ns⟩ := hn n hc
  have h (X r : ℝ) (hx : (l^n*X)^2 ≤ r*D.mass^2)
      (hxr : r ≤ (l^n/(20000*(i:ℝ)^3))^2) : 20000*(i:ℝ)^3*X ≤ D.mass :=
    small_root (pow_pos hl n) hM (by positivity)
      (hx.trans (mul_le_mul_of_nonneg_right hxr (sq_nonneg _)))
  linarith only [h _ _ hr nr,h _ _ hs ns]

variable {Ω : Type*}

/-- The closing argument, conditional on the model-specific estimates
listed in the statement. In the application, x ranges over admissible
fields, and g x j is the gap on j labels. -/
theorem close_A {β δ : ℝ} (hb : 0 < β) (hb3 : β < 1/3) (hd : 0 < δ) (hd4 : δ ≤ 1/4)
    (q : Ω → ℕ) (g : Ω → ℕ → ℝ)
    (hzero : ∀ x, g x 0 = 1) (hnonneg : ∀ x j, 0 ≤ g x j)
    (hanti : ∀ x, Antitone (g x))
    (hfixed : ∀ i, ∃ u : ℝ, 0 < u ∧ ∃ Q : ℕ, ∀ x, Q ≤ q x → u ≤ g x i)
    (roots : Ω → ℕ → ℕ → RootLoss → Prop)
    (hchoose : ∀ x b t, 1 ≤ t → g x (b+t) < g x (b+t-1) →
      ∃ D, roots x b t D ∧ 0 < D.mass)
    (hshort : ∀ x b t D, roots x b t D → 0 < D.mass → 1 ≤ t →
      ∀ T ε : ℝ, ((b+t:ℕ):ℝ) < T → 0 < ε →
      (∀ j : ℕ, 0 < j → (g x (b+t)+ε)*w T j ≤ (g x j+ε)*w T (b+t)) →
      10000*((b+t:ℕ):ℝ)^3*(D.row + D.col) ≤ D.mass → False)
    (C m₀ Q₁ : ℕ)
    (hpred : ∀ x b t D, Q₁ ≤ q x → roots x b t D →
      1 ≤ t → t ≤ 2*b → m₀ ≤ 2*b → ((2*b:ℕ):ℝ) ≤ 4*(q x:ℝ)^β →
      100*(b+t)*(b+t) ≤ q x → ∀ c : ℝ, 0 < c → c ≤ 1 →
      2*((b+t:ℕ):ℝ) ≤ q x*c^2 → exp ((1-δ)*log (q x)) ≤ q x*c^2 →
      D.Predicted (q x) b t C c (1-g x (b+t))) :
    ∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ, ∀ x, Q ≤ q x →
      ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (q x:ℝ)^β → c ≤ g x k := by
  obtain ⟨a,ha,ha1,i₀,Q₂,hpar⟩ := grow_params hb hb3 hd hd4 C m₀
  obtain ⟨u,hu,Q₃,hfix⟩ := hfixed i₀
  let r := min a u
  have hr : 0 < r := lt_min ha hu
  have hra : r ≤ a := min_le_left _ _
  refine ⟨r/16,by positivity,max Q₁ (max Q₂ Q₃),?_⟩
  intro x hQ k hk hkb
  obtain ⟨hQ₁,hQ₂,hQ₃⟩ := (show Q₁ ≤ q x ∧ Q₂ ≤ q x ∧ Q₃ ≤ q x by omega)
  by_contra! hbad
  let T := 2*(q x:ℝ)^β
  have hT : 2*(k:ℝ) ≤ T := by unfold T; linarith
  obtain ⟨i,hi,hit,hg,hdrop,hmin⟩ :=
    min_A (g x) (hzero x) (hnonneg x) hr (by linarith) hk hT hbad
  have hi₀ : i₀ ≤ i := by
    by_contra! hs
    exact hg.not_ge ((min_le_right a u).trans ((hfix x hQ₃).trans (hanti x hs.le)))
  obtain ⟨b,t,c,heq,ht,htb,hm,hsize,hc,hc1,hlo,hδ,hnum⟩ :=
    hpar (q x) i hQ₂ hi₀ hit.le
  subst i
  have hbound : ((2*b:ℕ):ℝ) ≤ 4*(q x:ℝ)^β := by
    unfold T at hit
    push_cast at hit ⊢
    linarith [Nat.cast_nonneg (α:=ℝ) t]
  obtain ⟨D,hD,hM⟩ := hchoose x b t ht hdrop
  have est := hpred x b t D hQ₁ hD ht htb hm hbound hsize c hc hc1 hlo hδ
  have hh := hnum (1-g x (b+t)) (by linarith)
  exact hshort x b t D hD hM ht T (r/16) hit (by positivity) hmin
    (RootLoss.small hM hi (by linarith) est hh)

end MiMC.Envelope
end
