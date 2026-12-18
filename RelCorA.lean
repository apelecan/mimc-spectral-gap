import Mathlib.Algebra.BigOperators.Field
import CancelA
import CoreA
import Mathlib.Algebra.Order.Ring.Pow

/-! # Correlation decay by cancellation at fresh labels -/
open Finset Equiv
noncomputable section
namespace MiMC.Envelope
variable {α I : Type} [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]
  {f : (I → α) → ℝ}
local notation "q" => Fintype.card α
local notation "d" => Fintype.card I

omit [DecidableEq I] [DecidableEq α] in
lemma perm_transitiveA (x y : I ↪ α) :
    ∃ π : Perm α, π ∘ x = (y : I → α) := by
  classical
  let e := x.toEquivRange.symm.trans y.toEquivRange
  refine ⟨e.extendSubtype,?_⟩
  funext i
  rw [Function.comp_apply,extendSubtype_apply_of_mem e _ (Set.mem_range_self i)]
  change y.toEquivRange (x.toEquivRange.symm (x.toEquivRange i)) = y i
  rw [Equiv.symm_apply_apply]
  rfl

lemma average_slots (i : I ↪ α) (f : (I → α) → ℝ)
    (hcoll : ∀ x, ¬ Function.Injective x → f x = 0) :
    (Fintype.card (I ↪ α):ℝ) * (∑ σ : Perm α, f (σ ∘ i)) =
      (Fintype.card (Perm α) : ℝ) * ∑ x, f x := by
  have he : (∑ j : I ↪ α, f j) = (∑ x, f x) := by
    refine Fintype.sum_of_injective (fun j : I ↪ α => (j : I → α))
      (fun _ _ h => Function.Embedding.ext (congrFun h)) _ _ ?_ (fun _ => rfl)
    exact fun x hx => hcoll x fun hi => hx ⟨⟨x,hi⟩,rfl⟩
  have hu (j : I ↪ α) : (∑ σ : Perm α, f (σ ∘ i)) = ∑ σ : Perm α, f (σ ∘ j) := by
    obtain ⟨π,hπ⟩ := perm_transitiveA i j
    rw [← hπ]
    exact (Equiv.sum_comp (Equiv.mulRight π) (fun σ : Perm α => f (σ ∘ i))).symm
  rw [← he]
  calc
    _ = ∑ _j : I ↪ α, ∑ σ : Perm α, f (σ ∘ i) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ = ∑ j : I ↪ α, ∑ σ : Perm α, f (σ ∘ j) := sum_congr rfl fun j _ => hu j
    _ = _ := by
      rw [sum_comm]
      have hh (σ : Perm α) : (∑ j : I ↪ α, f (σ ∘ j)) = ∑ j : I ↪ α, f j :=
        Equiv.sum_comp (Equiv.embeddingCongr (Equiv.refl I) σ) (fun j => f j)
      simp only [hh,sum_const,card_univ,nsmul_eq_mul]

private lemma falling_half (n m : ℕ) (hm : 4*m*m ≤ n) :
    (n:ℝ)^m ≤ 2*(n.descFactorial m:ℝ) := by
  by_cases hn : 0 < n
  swap
  · have hm0 : m = 0 := by nlinarith
    subst m
    norm_num
  have hmn : m ≤ n := by nlinarith
  have h : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have ha : 4*(m:ℝ)*m ≤ n := by exact_mod_cast hm
  have hp : 0 < (n:ℝ) := by positivity
  have hbase : -1 ≤ - (m:ℝ) / n := (le_div_iff₀ hp).mpr (by linarith)
  have hl : (1:ℝ)/2 ≤ (1 + - (m:ℝ) / n)^m := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) m)
    rw [← mul_div_assoc]
    have hh : -(1:ℝ)/4 ≤ (m:ℝ) * -m / n := (le_div_iff₀ hp).mpr (by linarith)
    linarith
  have hl' := mul_le_mul_of_nonneg_right hl (pow_nonneg hp.le m)
  rw [← mul_pow,add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hl'
  have hu : ((n:ℝ) + - (m:ℝ))^m ≤ (n.descFactorial m:ℝ) := by
    have h₁ : (n:ℝ) + - (m:ℝ) ≤ ((n+1-m:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ n+1),Nat.cast_add,Nat.cast_one]; linarith
    exact (pow_le_pow_left₀ (by linarith) h₁ m).trans (by exact_mod_cast Nat.pow_sub_le_descFactorial n m)
  linarith

variable (hnorm : (∑ x, f x ^ 2) = (Fintype.card α:ℝ)^(Fintype.card I))
    (hcoll : ∀ x, ¬Function.Injective x → f x = 0)
    (hcancel : ∀ x i, (∑ y, f (Function.update x i y)) = 0)

include hnorm hcoll in
private lemma relcor_start (hsize : 4*d*d ≤ q) (x y : I ↪ α) :
    |relcor f x y| ≤ 2 := by
  letI : Nonempty (I ↪ α) := ⟨x⟩
  have hs (z : I ↪ α) : (∑ γ : Perm α, f (γ ∘ z)^2) ≤ 2*(Fintype.card (Perm α):ℝ) := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card (I ↪ α))
    rw [average_slots z (fun u => (f u)^2) (fun u hu => by simp [hcoll u hu]),
      hnorm,Fintype.card_embedding_eq]
    have hh := falling_half q d hsize
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ Fintype.card (Perm α))]
  unfold relcor
  have hp : (0:ℝ) < Fintype.card (Perm α) := by exact_mod_cast Fintype.card_pos
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have h (γ : Perm α) : |f (γ ∘ x) * f (γ ∘ y)| ≤
      (f (γ ∘ x)^2 + f (γ ∘ y)^2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (f (γ ∘ x) + f (γ ∘ y)),sq_nonneg (f (γ ∘ x) - f (γ ∘ y))]
  refine (sum_le_sum (fun γ _ => h γ)).trans ?_
  rw [← sum_div,sum_add_distrib]
  linarith [hs x,hs y]

include hcoll hcancel in
private lemma relcor_slot (x y : I ↪ α) (a : α) (ha : a ∈ univ.map y) :
    ∑ b ∈ insert a (univ.map y)ᶜ, relcor f x (y.trans (swap a b).toEmbedding) = 0 := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp ha
  unfold relcor
  rw [← sum_div,sum_comm]
  suffices (∑ γ : Perm α, ∑ b ∈ insert (y i) (univ.map y)ᶜ,
      f (γ ∘ x) * f (γ ∘ (y.trans (swap (y i) b).toEmbedding))) = 0 by rw [this,zero_div]
  refine sum_eq_zero fun γ _ => ?_
  rw [← mul_sum]
  apply mul_eq_zero_of_right
  let z (b : α) := Function.update (γ ∘ y) i (γ b)
  have hu : (∑ b, f (z b)) = 0 :=
    (Equiv.sum_comp γ (fun b => f (Function.update (γ ∘ y) i b))).trans (hcancel _ _)
  refine Eq.trans ?_ hu
  refine Eq.trans ?_ (sum_subset (f := fun b => f (z b)) (subset_univ (insert (y i) (univ.map y)ᶜ)) ?_)
  · refine sum_congr rfl fun b hb => congrArg f ?_
    funext j
    by_cases hj : j = i
    · subst j; simp [z]
    have hn : y j ≠ b := by
      rcases mem_insert.mp hb with h|h
      · exact h.symm ▸ y.injective.ne hj
      · exact fun e => mem_compl.mp h (mem_map.mpr ⟨j,mem_univ _,e⟩)
    change γ (swap (y i) b (y j)) = Function.update (γ ∘ y) i (γ b) j
    rw [swap_apply_of_ne_of_ne (y.injective.ne hj) hn,Function.update_of_ne hj]; rfl
  · intro b _ hb
    have hm : b ∈ univ.map y := by
      by_contra hh
      exact hb (mem_insert_of_mem (mem_compl.mpr hh))
    obtain ⟨j,_,rfl⟩ := mem_map.mp hm
    have hj : j ≠ i := fun e => hb (mem_insert.mpr (.inl (congrArg _ e)))
    apply hcoll
    intro he
    apply hj
    apply he
    simp [z,hj]

include hnorm hcoll hcancel
private lemma relcor_decay (hsize : 4*d*d ≤ q) {ρ : ℝ} (hρ : 0<ρ)
    (hlo : 2*(d:ℝ) ≤ ρ*q) (x y : I ↪ α) (j : ℕ) (hj : #(univ.map y \ univ.map x) = j) :
    |relcor f x y| ≤ 2*ρ^j := by
  induction j generalizing y with
  | zero => simpa using relcor_start hnorm hcoll hsize x y
  | succ j ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < #(univ.map y \ univ.map x))
    let C (u v : I ↪ α) := relcor f u v
    have rel (u v : I ↪ α) (σ : Perm α) :
        C (u.trans σ.toEmbedding) (v.trans σ.toEmbedding) = C u v := by
      unfold C relcor
      congr 1
      exact Equiv.sum_comp (Equiv.mulRight σ) (fun γ : Perm α => f (γ ∘ u) * f (γ ∘ v))
    have hc := MiMC.CancelB.cancel C rel (relcor_slot hcoll hcancel) x y ha hj
    have hjd : j+1 ≤ d := by
      rw [← hj]
      simpa using card_le_card (sdiff_subset (s := univ.map y) (t := univ.map x))
    have hd : 4*d ≤ q := by nlinarith
    have hm : q ≤ 2 * (q-d-j) := by omega
    have hp : 0 < ((q-d-j:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < q-d-j)
    have hv : #(univ.map x \ univ.map y) = j+1 := (card_sdiff_comm (by simp)).trans hj
    have hr : ((j+1:ℕ):ℝ) ≤ ((q-d-j:ℕ):ℝ)*ρ := by
      have hm' : (q:ℝ) ≤ 2 * ((q-d-j:ℕ):ℝ) := by exact_mod_cast hm
      have hj' : ((j+1:ℕ):ℝ) ≤ (d:ℝ) := by exact_mod_cast hjd
      linarith [mul_le_mul_of_nonneg_left hm' hρ.le]
    apply le_of_mul_le_mul_left _ hp
    change _ * |C x y| ≤ _
    rw [← abs_of_pos hp,← abs_mul,hc,abs_neg,abs_of_pos hp]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _b ∈ univ.map x \ univ.map y, 2*ρ^j := by
        refine sum_le_sum fun b hb => ih _ ?_
        rw [MiMC.CancelB.remove_fresh ha hb,card_erase_of_mem ha,hj]
        omega
      _ ≤ _ := by
        rw [sum_const,hv,nsmul_eq_mul,pow_succ]
        linarith only [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 2*ρ^j)]

theorem relcor_bound (hsize : 4*d*d ≤ q) {ρ : ℝ} (hρ : 0<ρ)
    (hlo : 2*(d:ℝ) ≤ ρ*q) (x y : I → α) :
    |relcor f x y| ≤ 2*ρ^((univ.image y \ univ.image x).card) := by
  by_cases hx : Function.Injective x
  · by_cases hy : Function.Injective y
    · exact relcor_decay hnorm hcoll hcancel hsize hρ hlo ⟨x,hx⟩ ⟨y,hy⟩ _
        (by rw [map_eq_image,map_eq_image]; rfl)
    · have hz (γ : Perm α) := hcoll (γ ∘ y) (fun h => hy h.of_comp)
      simp only [relcor,hz,mul_zero,sum_const_zero,zero_div,abs_zero]
      positivity
  · have hz (γ : Perm α) := hcoll (γ ∘ x) (fun h => hx h.of_comp)
    simp only [relcor,hz,zero_mul,sum_const_zero,zero_div,abs_zero]
    positivity
end MiMC.Envelope
end
