import GapA
/-! # A strict drop is witnessed by a minimizer -/
open Finset Equiv
noncomputable section
namespace MiMC.Envelope
variable {α W : Type} [Fintype α] [DecidableEq α] [Fintype W]

def eligible (S : Finset α) (f : Perm α → ℝ) : Prop :=
  Depends S f ∧ (∑ σ, f σ) = 0 ∧ sqmass f = 1

private lemma compact_eligible (S : Finset α) : IsCompact {f | eligible S f} := by
  have hD : IsClosed {f | Depends S f} := by
    simp only [Depends,Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply x) (continuous_apply y)
  have hh : IsClosed {f : Perm α → ℝ | (∑ σ, f σ) = 0 ∧ sqmass f = 1} := by
    rw [Set.setOf_and]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by unfold sqmass; fun_prop) continuous_const)
  apply (isCompact_univ_pi (s:=fun _ : Perm α => Set.Icc (-1:ℝ) 1)
    (fun _ => isCompact_Icc)).of_isClosed_subset (hD.inter hh)
  intro f h x _
  have hu : f x ^ 2 ≤ sqmass f :=
    single_le_sum (f:=fun σ => f σ ^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  rw [h.2.2] at hu
  exact ⟨by nlinarith, by nlinarith⟩

variable (P : W → Perm α)
private lemma from_unit {k : ℕ} {a : ℝ}
    (h : ∀ S : Finset α, S.card ≤ k → ∀ f, eligible S f → a ≤ dir P f) : Good P k a := by
  intro S hs f hd hc
  rcases (sqmass_nonneg f).eq_or_lt with hz|hz
  · rw [← hz,mul_zero]; exact dir_nonneg P f
  let r := Real.sqrt (sqmass f)⁻¹
  have hr : r^2 = (sqmass f)⁻¹ := Real.sq_sqrt (by positivity)
  have hn : eligible S (fun σ => r*f σ) := by
    refine ⟨fun x y hx => congrArg (r*·) (hd x y hx),?_,?_⟩
    · rw [← mul_sum,hc,mul_zero]
    · unfold sqmass
      simp only [mul_pow,← mul_sum,hr]
      exact inv_mul_cancel₀ hz.ne'
  have he := h S hs _ hn
  simp only [dir,← mul_sub,mul_pow,← mul_sum,hr,mul_div_assoc] at he
  exact (le_div_iff₀ hz).mp (by rwa [div_eq_inv_mul])

lemma attained {i : ℕ} (hd : g P i < g P (i-1)) :
    ∃ S : Finset α, S.card = i ∧ ∃ f : Perm α → ℝ, eligible S f ∧ dir P f = g P i := by
  let U := ⋃ S : {S : Finset α // S.card ≤ i}, {f | eligible S.val f}
  have hU : IsCompact U := isCompact_iUnion fun S => compact_eligible S.val
  have hin (S : Finset α) (hs : S.card ≤ i) (f : Perm α → ℝ) (hf : eligible S f) : f ∈ U :=
    Set.mem_iUnion.mpr ⟨⟨S,hs⟩,hf⟩
  have hn : U.Nonempty := by
    by_contra he
    have h1 : 1 ≤ g P i := le_g P le_rfl (from_unit P (fun S hs f hf =>
      (he ⟨f,hin S hs f hf⟩).elim))
    exact hd.not_ge ((g_le P _).trans h1)
  obtain ⟨f,hf,hm⟩ := hU.exists_isMinOn hn (f:=dir P) (by unfold dir; fun_prop)
  obtain ⟨⟨S,hs⟩,he⟩ := Set.mem_iUnion.mp hf
  change eligible S f at he
  have ha := g_good P i S hs f he.1 he.2.1
  rw [he.2.2,mul_one] at ha
  have hb : min 1 (dir P f) ≤ g P i := le_g P (min_le_left _ _)
    (from_unit P (fun T ht u hu => (min_le_right _ _).trans (hm (hin T ht u hu))))
  have hc : dir P f = g P i :=
    le_antisymm ((min_le_iff.mp hb).resolve_left (hd.trans_le (g_le P _)).not_ge) ha
  refine ⟨S,?_,f,he,hc⟩
  by_contra hs'
  have hh := g_good P (i-1) S (by omega) f he.1 he.2.1
  rw [he.2.2,mul_one,hc] at hh
  exact hd.not_ge hh

end MiMC.Envelope
end
