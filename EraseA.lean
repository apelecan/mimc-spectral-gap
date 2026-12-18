import EraseASplit
import EraseARoot
import EraseALines
import EraseAEnergy

/-! # The short-list spectral comparison -/
open Finset Equiv Matrix
noncomputable section
namespace MiMC.Envelope.EraseA
variable {α M I W : Type}

lemma reads_rows (α I : Type) : reads (fun _ : Perm α => Equiv.refl I) 0 := by
  intro i j
  exact ⟨∅,by simp, fun _ _ _ => ⟨rfl,rfl⟩⟩

lemma reads_cols (α : Type) [DecidableEq α] (t : ℕ) : reads (act (α:=α) (Fin t)) (2*t) := by
  intro i j
  refine ⟨univ.image i ∪ univ.image j, ?_,?_⟩
  · rw [two_mul]
    have h (x : Fin t → α) : (univ.image x).card ≤ t :=
      card_image_le.trans (by simp)
    exact (card_union_le _ _).trans (Nat.add_le_add (h i) (h j))
  intro σ τ hh
  exact ⟨funext (fun x => hh _ (mem_union_left _ (mem_image_of_mem _ (mem_univ x)))),
    funext (fun x => hh _ (mem_union_right _ (mem_image_of_mem _ (mem_univ x))))⟩

variable [Fintype α] [Fintype M] [Fintype I] [Fintype W]
  [DecidableEq α] [DecidableEq M] [DecidableEq I] [Nonempty α]

/-- At a minimum of the gap-to-envelope ratio the two Gram roots cannot
both have so little invariant mass. Counting measure is unnormalized. -/
theorem shortening (P : W → Perm α) {b t i : ℕ}
    (D : (M → α) → Matrix I (Fin t → α) ℝ) {T ε : ℝ}
    (hm : Fintype.card M = 2*b) (hi : i=b+t) (ht : 1≤t) (hT : (i:ℝ)<T) (he : 0<ε)
    (hmin : ∀ j:ℕ, 0<j → (g P i+ε)*w T j ≤ (g P j+ε)*w T i)
    (hmass : 0 < mass D) (hdep : dep D = (b:ℝ)*mass D)
    (henergy : energy P (fun _ => Equiv.refl I) (act (Fin t)) D = g P i * mass D)
    (hcent : 10000*(i:ℝ)^3 *
      (mass (avg (fun _ => Equiv.refl I) (fun _ => Equiv.refl I) (rows D)) +
       mass (avg (act (Fin t)) (act (Fin t)) (cols D))) ≤ mass D) : False := by
  have hp : 0 < T := lt_of_le_of_lt (by positivity) hT
  have hw := w_positive hT
  let a := (g P i + ε)/w T i
  have ha : 0 < a := div_pos (add_pos_of_nonneg_of_pos (g_nonneg P i) he) hw
  have hl (j : ℕ) (hj : 0 < j) : a*w T j ≤ g P j+ε := by
    unfold a
    rw [div_mul_eq_mul_div,div_le_iff₀ hw]
    exact hmin j hj
  obtain ⟨hB,hR,hZ,hprod,h1,h2⟩ := angles hp i
  have hr := cost P (fun _ => Equiv.refl I) (fun _ _ => rfl) (reads_rows α I)
    ha.le he.le hR.le
    (fun j => (support T i h1 j).trans (w_upper hp j))
    (fun j hj => (mul_le_mul_of_nonneg_left (support T i h1 j) ha.le).trans (hl j hj)) (rows D)
  have hz := cost P (act (Fin t)) (fun _ _ => rfl) (reads_cols α t)
    ha.le he.le hZ.le
    (fun j => (support T i h2 j).trans (w_upper hp j))
    (fun j hj => (mul_le_mul_of_nonneg_left (support T i h2 j) ha.le).trans (hl j hj)) (cols D)
  have hE := root_energy P (fun _ => Equiv.refl I) (act (Fin t)) D
  rw [henergy] at hE
  have hs := weighted_dep D hB hR hZ hprod
  rw [hdep,hm,Nat.cast_mul,Nat.cast_ofNat] at hs
  have hmarg := margin (L:=w T i) hi ht hmass hs hcent
  have hh := mul_lt_mul_of_pos_left hmarg ha
  rw [Nat.cast_zero,mul_zero,sub_zero,mass_rows] at hr
  rw [Nat.cast_mul,Nat.cast_ofNat,mass_cols] at hz
  have heq : a*w T i = g P i+ε := div_mul_cancel₀ _ hw.ne'
  linarith only [hh,hr,hz,hE,congrArg (· * mass D) heq]

end MiMC.Envelope.EraseA
end
