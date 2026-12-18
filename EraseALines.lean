import MinA
import CoreA
/-! # Two supporting lines at a single integer -/
noncomputable section
namespace MiMC.Envelope.EraseA
def slope (T : ℝ) (i : ℕ) := 1/T + 1/(1+(i:ℝ))^2
def tilt (i : ℕ) := 1 / (8*(1+(i:ℝ))^3)
def extra (i : ℕ) := tilt i / (8*(1+(i:ℝ)))

lemma w_positive {T : ℝ} {i : ℕ} (h : (i:ℝ)<T) : 0 < w T i := by
  have hp : 0<T := (Nat.cast_nonneg i).trans_lt h
  have hv := one_div_le_one_div_of_le (by positivity : 0 < 1+(i:ℝ)) (add_le_add_left h.le 1)
  unfold w
  linarith only [hv,(div_lt_one hp).mpr h]

lemma w_upper {T : ℝ} (h : 0<T) (i : ℕ) : w T i ≤ 2 := by
  have hv : 1/(1+(i:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  unfold w
  linarith only [hv,show 0 ≤ (i:ℝ)/T by positivity,show 0 ≤ 1/(1+T) by positivity]

private lemma adj_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 1 ≤ y-x ∨ 1 ≤ x-y) :
    2*(1/(8*(1+x)^3))*|x-y| ≤ (y-x)^2/((1+y)*(1+x)^2) := by
  have ht : 1 ≤ |x-y| := by
    rcases hd with h|h
    · exact h.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    · exact h.trans (le_abs_self _)
  have he : 1+y ≤ 4*(1+x)*|x-y| := by
    have he := mul_le_mul_of_nonneg_left ht hx
    linarith only [he,ht,hx,show y-x ≤ |x-y| by rw [abs_sub_comm]; exact le_abs_self _]
  rw [← neg_sub x y,neg_sq,← sq_abs]
  field_simp
  linarith only [he]

lemma support (T : ℝ) (i : ℕ) {D : ℝ} (hD : |D| ≤ 2*tilt i) (j : ℕ) :
    (w T i + (slope T i + D)*i) - (slope T i + D)*j ≤ w T j := by
  by_cases h : j = i
  · subst j; simp
  have hd : 1 ≤ (j:ℝ)-i ∨ 1 ≤ (i:ℝ)-j := by
    rcases lt_or_gt_of_ne h with h|h
    · right
      have : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
      linarith
    left
    have : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    linarith
  have hm : D*((i:ℝ)-j) ≤ ((j:ℝ)-i)^2/((1+(j:ℝ))*(1+(i:ℝ))^2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hD (abs_nonneg _)).trans
      (adj_bound (Nat.cast_nonneg i) (Nat.cast_nonneg j) hd)
  have hx : ((j:ℝ)-i)^2/((1+(j:ℝ))*(1+(i:ℝ))^2) =
      1/(1+(j:ℝ))-1/(1+(i:ℝ)) + (1/(1+(i:ℝ))^2)*((j:ℝ)-i) := by
    field_simp
    ring
  rw [hx] at hm
  unfold w slope
  simp only [div_eq_mul_inv] at hm ⊢
  linarith only [hm]

lemma angles {T : ℝ} (hT : 0<T) (i : ℕ) :
    let B := slope T i
    let u := tilt i
    let v := extra i
    0 < B ∧ 0 < B+(v+u) ∧ 0 < B+(v-u) ∧
    B^2 ≤ (B+(v+u))*(B+(v-u)) ∧ |v+u| ≤ 2*u ∧ |v-u| ≤ 2*u := by
  intro B u v
  have hu : 0 < u := by unfold u tilt; positivity
  have hv : 0 < v := by unfold v extra tilt; positivity
  have hl : u*8*(1+i) = 1/(1+(i:ℝ))^2 := by
    unfold u tilt
    field_simp
  have hr : v*8*(1+i) = u := by
    unfold v extra u
    field_simp
  have h1 : u*8 ≤ B := by
    unfold B slope
    linarith only [hl,mul_nonneg hu.le (Nat.cast_nonneg (α:=ℝ) i),show 0 < 1/T by positivity]
  have h2 : v ≤ u := by
    linarith only [hr,mul_nonneg hv.le (Nat.cast_nonneg (α:=ℝ) i),hv]
  have h3 : u^2 ≤ v*B := by
    have hlow : u*8*(1+i) ≤ B := by
      unfold B slope
      rw [hl]
      exact le_add_of_nonneg_left (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hlow hv.le,congrArg (u * ·) hr]
  refine ⟨by linarith,by linarith,by linarith,?_,?_,?_⟩
  · linarith only [h3,sq_nonneg v,sq_nonneg u]
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith


private lemma tilt_size {i : ℕ} (hi : 1 ≤ i) :
    1 < 1000*(i:ℝ)^3*tilt i := by
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hu := pow_le_pow_left₀ (show 0 ≤ 1+(i:ℝ) by positivity)
    (show 1+(i:ℝ) ≤ 2*i by linarith) 3
  unfold tilt
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
  linarith only [hu,show 0 < (i:ℝ)^3 by positivity]

lemma margin {i b t : ℕ} (hi : i=b+t) (ht : 1 ≤ t) {L B M dR dZ r c : ℝ} (hm : 0 < M)
    (hd : (B+(extra i + tilt i))*dR + (B+(extra i - tilt i))*dZ ≤
      2*B*((b:ℝ)*M)+(2*(b:ℝ))*((B+(extra i + tilt i))+(B+(extra i - tilt i))-2*B)*M)
    (hc : 10000*(i:ℝ)^3*(r+c) ≤ M) :
    2*L*M <
      ((L+(B+(extra i + tilt i))*i)*M - (B+(extra i + tilt i))*dR - 2*r) +
      ((L+(B+(extra i - tilt i))*i-(B+(extra i - tilt i))*(2*(t:ℝ)))*M -
        (B+(extra i - tilt i))*dZ - 2*c) := by
  have hi' : (i:ℝ) = b+t := by exact_mod_cast hi
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hu : 0 < tilt i := by unfold tilt; positivity
  have hv : 0 < extra i := by unfold extra tilt; positivity
  have hx : extra i * (8*(1+(i:ℝ))) = tilt i :=
    div_mul_cancel₀ _ (by positivity)
  have hb : (b:ℝ)*extra i ≤ tilt i/8 := by
    linarith only [hx,mul_le_mul_of_nonneg_left
      (show (b:ℝ) ≤ 1+i by linarith) hv.le]
  have hc' : r+c < tilt i * M/2 := by
    have hi1 : 1 ≤ i := by omega
    have hp : 0 < (i:ℝ) := by exact_mod_cast hi1
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 10000*(i:ℝ)^3 by positivity)
    linarith only [hc,hm,mul_lt_mul_of_pos_right (tilt_size hi1) hm]
  have ht'' := mul_le_mul_of_nonneg_right ht' hu.le
  have hmain : (t:ℝ)*tilt i - (b:ℝ)*extra i ≥ tilt i/2 := by linarith only [ht'',hu,hb]
  linarith only [hd,hc',mul_le_mul_of_nonneg_right hmain hm.le,
    congrArg (fun x => B*x*M) hi',congrArg (fun x => extra i*x*M) hi']

end MiMC.Envelope.EraseA
end
