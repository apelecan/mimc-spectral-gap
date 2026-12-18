import EraseAOps
/-! # Charging the spectral gap to the number of surviving coordinates -/
open Finset Equiv Matrix
noncomputable section
namespace MiMC.Envelope.EraseA
variable {α M I W : Type} [Fintype α] [Fintype M] [Fintype I] [Fintype W]
  [DecidableEq α] [DecidableEq M] [Nonempty α]

def reads (e : Perm α → Perm I) (n : ℕ) :=
  ∀ i j, ∃ S : Finset α, S.card ≤ n ∧ ∀ σ τ : Perm α,
    (∀ x ∈ S, σ x = τ x) → e σ i = e τ i ∧ e σ j = e τ j

def sees (F : Finset M) (D : Tab α M I I) :=
  ∀ X Y, (∀ i ∈ F, X i = Y i) → D X = D Y

omit [DecidableEq α] [Fintype M] [Fintype I] [Nonempty α] in
private lemma sees_hide {F : Finset M} {D : Tab α M I I}
    (hd : sees F D) (a : M) : sees (F.erase a) (hide a D) := by
  intro X Y hxy
  have h (y : α) : D (Function.update X a y) = D (Function.update Y a y) := by
    apply hd
    intro i hi
    by_cases h : i = a
    · subst i; simp
    simp only [Function.update_of_ne h,hxy i (mem_erase.mpr ⟨h,hi⟩)]
  ext i j
  simp only [hide,of_apply,h]

omit [Fintype M] [Fintype I] [DecidableEq M] [Fintype α] [Nonempty α] in
private lemma reads_sees {F : Finset M} {D : Tab α M I I} {e : Perm α → Perm I}
    {n : ℕ} (hr : reads e n) (hd : sees F D) (X : M → α) (i j : I) :
    ∃ S : Finset α, S.card ≤ n+F.card ∧ Depends S (fun σ => rel e e D σ X i j) := by
  obtain ⟨S,hs,he⟩ := hr i j
  refine ⟨S ∪ F.image X,(card_union_le _ _).trans (Nat.add_le_add hs card_image_le),?_⟩
  intro σ τ h
  have h1 := he σ τ fun x hx => h x (mem_union_left _ hx)
  have h2 : D (σ ∘ X) = D (τ ∘ X) :=
    hd _ _ fun x hx => h _ (mem_union_right _ (mem_image_of_mem _ hx))
  simp only [rel,submatrix_apply,h1.1,h1.2,h2]

omit [DecidableEq α] [Nonempty α] in
private lemma dep_lower (F : Finset M) (D : Tab α M I I) (hz : ∀ i ∈ F, hide i D = 0) :
    (F.card:ℝ)*mass D ≤ dep D := by
  rw [← nsmul_eq_mul,← sum_const]
  unfold dep
  refine le_trans (b:=∑ i ∈ F, mass (D-hide i D)) ?_ ?_
  · exact le_of_eq (sum_congr rfl fun i hi => by rw [hz i hi,sub_zero])
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    sum_nonneg fun _ _ => hs_nonneg _

lemma cost (P : W → Perm α) (e : Perm α → Perm I)
    (em : ∀ σ τ, e (σ*τ) = e σ * e τ) {n : ℕ} (hr : reads e n)
    {a ε A B : ℝ} (ha : 0 ≤ a) (he : 0 ≤ ε) (hb : 0 ≤ B)
    (hc : ∀ j : ℕ, A-B*j ≤ 2)
    (hl : ∀ j : ℕ, 0 < j → a*(A-B*j) ≤ g P j+ε) (D : Tab α M I I) :
    a * ((A-B*n)*mass D - B*dep D - 2*mass (avg e e D)) ≤
      energy P e e D + ε * mass D := by
  let GoodCost := fun H : Tab α M I I =>
    a * ((A-B*n)*mass H - B*dep H - 2*mass (avg e e H)) ≤ energy P e e H + ε * mass H
  suffices ∀ U F : Finset M, ∀ H : Tab α M I I, U ⊆ F → sees F H →
      (∀ i ∈ F, i ∉ U → hide i H = 0) → GoodCost H by
    exact this univ univ D (Subset.refl _) (fun X Y h => congrArg D (funext fun i => h i (mem_univ i)))
      (fun i _ h => False.elim (h (mem_univ i)))
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro F H _ hd hz
    have hd' := dep_lower F H fun i hi => hz i hi (notMem_empty _)
    have hs := orbit_bound P e e em em H ha he (hc (n+F.card)) (hl (n+F.card)) (reads_sees hr hd)
    rw [Nat.cast_add] at hs
    unfold GoodCost
    linarith only [hs,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd' hb) ha]
  | @insert a U hU ih =>
    intro F H hsub hd hz
    have hu : U ⊆ F := fun i hi => hsub (mem_insert_of_mem hi)
    have hzero (i : M) (hi : i ∈ F) (hne : i ≠ a) (hu : i ∉ U) : hide i H = 0 :=
      hz i hi (fun h => hu ((mem_insert.mp h).resolve_left hne))
    have h1 : GoodCost (hide a H) := by
      refine ih (F.erase a) _ ?_ (sees_hide hd a) ?_
      · exact fun i hi => mem_erase.mpr ⟨fun h => hU (h ▸ hi),hu hi⟩
      intro i hi h
      obtain ⟨hne,hf⟩ := mem_erase.mp hi
      rw [hide_comm,hzero i hf hne h,hide_zero]
    have h2 : GoodCost (H-hide a H) := by
      refine ih F _ hu ?_ ?_
      · intro X Y h
        rw [Pi.sub_apply,Pi.sub_apply,hd X Y h,
          sees_hide hd a X Y (fun i hi => h i (mem_erase.mp hi).2)]
      intro i hi h
      rw [hide_diff]
      by_cases e : i = a
      · subst i
        rw [hide_idem,sub_self]
      rw [hide_comm,hzero i hi e h,hide_zero,sub_self]
    unfold GoodCost at *
    rw [mass_split a H,dep_split a H,avg_split a H,energy_split a H]
    linarith only [h1,h2]

end MiMC.Envelope.EraseA
end
