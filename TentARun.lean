import TentABlock
import TentATensor
open Finset
open scoped Classical
noncomputable section
namespace MiMC.Envelope.Tent
variable {A : Type} [AddCommGroup A] [Fintype A] {V : Finset A}
variable {R l : ℕ} {e : A}

def ind (B : Finset A) (x : A) : ℝ := if x ∈ B then 1 else 0
def smooth (B : Finset A) (e : A) (R : ℕ) (x : A) : ℝ :=
  ∑ j ∈ range R, ind B (x+j • e)

omit [Fintype A] [AddCommGroup A] in
lemma ind_nonneg (B : Finset A) (x : A) : 0 ≤ ind B x := by unfold ind; split <;> norm_num

omit [Fintype A] in
lemma smooth_nonneg (B : Finset A) (e : A) (R : ℕ) (x : A) :
    0 ≤ smooth B e R x := sum_nonneg fun _ _ => ind_nonneg _ _

omit [AddCommGroup A] in
lemma ind_mass (B : Finset A) : ∑ x, ind B x = (B.card:ℝ) := by
  simp [ind]

lemma translate_sum (f : A → ℝ) (z : A) : (∑ x, f (x+z)) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight z) f

lemma smooth_mass (B : Finset A) (e : A) (R : ℕ) :
    (∑ x, smooth B e R x) = R*(B.card:ℝ) := by
  unfold smooth
  rw [sum_comm]
  simp only [translate_sum,ind_mass,sum_const,card_range,nsmul_eq_mul]

lemma smooth_card (V : Finset A) (e : A) (R : ℕ) :
    (supp (smooth (run V e R) e R)).card ≤ 2 * (run V e R).card := by
  let B := run V e R
  let U := B.image (fun x => x - R • e)
  have hU : U.card ≤ B.card := card_image_le
  refine le_trans (card_le_card ?_) ((card_union_le B U).trans (by unfold B at *; omega))
  intro x hx
  by_contra H
  refine mem_supp.mp hx (sum_eq_zero (fun j hj => ?_))
  unfold ind
  refine if_neg ?_
  intro h
  obtain ⟨v,hv,i,hi,he⟩ := mem_run.mp h
  rw [mem_range] at hj
  apply H
  rcases le_or_gt j i with hij|hij
  · refine mem_union_left _ (mem_run.mpr ⟨v,hv,i-j,by omega,?_⟩)
    apply add_right_cancel (b := j • e)
    rw [add_assoc,← add_nsmul,Nat.sub_add_cancel hij,he]
  refine mem_union_right _ (mem_image.mpr ⟨x+R • e,?_,add_sub_cancel_right _ _⟩)
  refine mem_run.mpr ⟨v,hv,i+R-j,by omega,?_⟩
  apply add_right_cancel (b := j • e)
  rw [add_assoc,← add_nsmul,Nat.sub_add_cancel (by omega),add_nsmul,← add_assoc,he,add_right_comm x]

omit [AddCommGroup A] in
lemma energy_bound (f : A → ℝ) : (∑ x, f x)^2 ≤ (supp f).card * energy f := by
  have hc := sum_mul_sq_le_sq_mul_sq univ (ind (supp f)) f
  have h1 (x : A) : ind (supp f) x * f x = f x := by
    by_cases h : f x = 0 <;> simp [ind,mem_supp,h]
  have h2 (x : A) : ind (supp f) x ^ 2 = ind (supp f) x := by
    unfold ind; split <;> norm_num
  simp only [h1,h2,ind_mass] at hc
  exact hc

lemma smooth_energy (V : Finset A) (he : 0 < (run V e R).card) :
    (R:ℝ)^2 * (run V e R).card ≤ 2 * energy (smooth (run V e R) e R) := by
  let B := run V e R
  have hp : 0 < (B.card:ℝ) := Nat.cast_pos.mpr he
  have hm : ((supp (smooth B e R)).card:ℝ) ≤ 2*(B.card:ℝ) := by
    exact_mod_cast smooth_card V e R
  have hn : 0 ≤ energy (smooth B e R) := sum_nonneg fun _ _ => sq_nonneg _
  have h := (energy_bound (smooth B e R)).trans (mul_le_mul_of_nonneg_right hm hn)
  rw [smooth_mass] at h
  apply le_of_mul_le_mul_right _ hp
  unfold B at *
  linarith only [h]

omit [Fintype A] in
lemma telescope (f : A → ℝ) (e : A) (n : ℕ) (x : A) :
    ∑ i ∈ range n, (f (x + i • e + e) - f (x+i • e)) = f (x+n • e) - f x := by
  simpa only [succ_nsmul,← add_assoc,zero_smul,add_zero] using
    sum_range_sub (fun i : ℕ => f (x+i • e)) n

lemma smooth_step (B : Finset A) (e : A) (R : ℕ) :
    delta (smooth B e R) e ≤ 2*(B.card:ℝ) := by
  have hu (x : A) : smooth B e R (x+e) - smooth B e R x = ind B (x+R • e) - ind B x := by
    unfold smooth
    rw [← sum_sub_distrib,← telescope (ind B) e R]
    exact sum_congr rfl fun i _ => by rw [add_right_comm x e]
  unfold delta
  simp_rw [hu]
  calc
    _ ≤ ∑ x, (ind B (x+R • e) + ind B x) := by
      refine sum_le_sum fun x _ => ?_
      unfold ind; split <;> split <;> norm_num
    _ = _ := by rw [sum_add_distrib,translate_sum,ind_mass,two_mul]

lemma delta_mult (f : A → ℝ) (e : A) (n : ℕ) :
    delta f (n • e) ≤ (n:ℝ)^2 * delta f e := by
  let d := fun x => f (x+e) - f x
  have hu (x : A) : (f (x+n • e)-f x)^2 ≤ n * ∑ i ∈ range n, d (x+i • e)^2 := by
    have h := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) (fun i => d (x+i • e))
    simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at h
    rw [← telescope f e n]
    exact h
  unfold delta
  refine (sum_le_sum fun x _ => hu x).trans_eq ?_
  rw [← mul_sum,sum_comm]
  have ht (i : ℕ) : (∑ x, d (x+i • e)^2) = ∑ x, d x^2 :=
    translate_sum (fun x => d x^2) (i • e)
  simp only [ht,sum_const,card_range,nsmul_eq_mul,← mul_assoc,← sq]
  rfl

omit [Fintype A] in
lemma ind_translate {B : Finset A} {v : A} (hv : ∀ x ∈ B, x+v ∈ B) (x : A) :
    ind B (x+v) = ind B x := by
  have hinj : Function.Injective (fun x : A => x+v) := fun _ _ h => add_right_cancel h
  have hs : B.image (fun x => x+v) ⊆ B := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hv y hy
  have he := eq_of_subset_of_card_le hs (card_image_of_injective B hinj).ge
  have ht : x+v ∈ B ↔ x ∈ B := by
    constructor
    · intro hx
      obtain ⟨y,hy,hyx⟩ := mem_image.mp (show x+v ∈ B.image (fun z => z+v) by rw [he]; exact hx)
      exact add_right_cancel hyx ▸ hy
    exact hv x
  simp [ind,ht]

omit [Fintype A] in
lemma smooth_shift (hc : closed V) {v : A} (hv : v ∈ V) (e : A) (R : ℕ) (x : A) :
    smooth (run V e R) e R (x+v) = smooth (run V e R) e R x := by
  have ht : ∀ y ∈ run V e R, y+v ∈ run V e R := by
    intro y hy
    obtain ⟨u,hu,i,hi,rfl⟩ := mem_run.mp hy
    exact mem_run.mpr ⟨u+v,hc.2 _ hu _ hv,i,hi,add_right_comm _ _ _⟩
  exact sum_congr rfl fun i _ => by rw [add_right_comm x v,ind_translate ht]

lemma smooth_delta (hc : closed V) {z : A} (hz : z ∈ run V e l) (R : ℕ) :
    delta (smooth (run V e R) e R) z ≤ (l:ℝ)^2 * (2*(run V e R).card) := by
  obtain ⟨v,hv,i,hi,rfl⟩ := mem_run.mp hz
  have ht (x : A) : smooth (run V e R) e R (x+(v+i • e)) =
      smooth (run V e R) e R (x+i • e) := by
    rw [← add_assoc,add_right_comm x v,smooth_shift hc hv]
  have he : delta (smooth (run V e R) e R) (v+i • e) =
      delta (smooth (run V e R) e R) (i • e) := by simp only [delta,ht]
  rw [he]
  refine (delta_mult _ _ _).trans ?_
  have hle : (i:ℝ)^2 ≤ (l:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hi.le 2
  exact mul_le_mul hle (smooth_step _ _ _) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

end MiMC.Envelope.Tent
end
