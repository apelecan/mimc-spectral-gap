import AttainA
/-! # Equality in the Rayleigh quotient forces the eigenfunction equation -/
open Finset Equiv
noncomputable section
namespace MiMC.Envelope
variable {α : Type} [Fintype α] [DecidableEq α] [Field α]
variable (hq : Fintype.card α % 3 = 2)
local notation "P" => cubicStep hq
local notation "N" => (Fintype.card (KeyA α) : ℝ)
local notation "U" => (Perm α → ℝ)

def move (hq : Fintype.card α % 3 = 2) (f : U) (x : Perm α) :=
  (∑ w, f (cubicStep hq w * x)) / Fintype.card (KeyA α)

lemma move_adj (f v : U) : (∑ x, move hq f x * v x) = ∑ x, f x * move hq v x := by
  simp only [move,div_mul_eq_mul_div,← mul_div_assoc,Finset.sum_mul,Finset.mul_sum,← sum_div]
  rw [sum_comm,sum_comm (f := fun x w => f x * v (P w * x))]
  congr 1
  rw [← cubic_reverse hq (fun s => ∑ x, f x * v (s * x))]
  refine sum_congr rfl fun w _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft (P w)) _ _ fun x => ?_
  simp

lemma move_form (f : U) : dir P f = sqmass f - ∑ x, f x * move hq f x := by
  have h (w : KeyA α) : (∑ x, (f (P w*x)-f x)^2) =
      2*sqmass f - 2*(∑ x, f x*f (P w*x)) := by
    have he : (∑ x, f (P w*x)^2) = sqmass f :=
      Equiv.sum_comp (Equiv.mulLeft (P w)) (fun x => f x ^ 2)
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,he, mul_assoc,← mul_sum]
    simp only [mul_comm (f (P w * _)) (f _),sqmass]
    ring
  simp only [dir,h,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    move,← mul_div_assoc,Finset.mul_sum,← sum_div]
  rw [sum_comm (f:=fun x w => f x * f (P w*x))]
  simp only [← Finset.mul_sum]
  field_simp

private lemma move_center {f : U} (hc : ∑ x, f x = 0) : ∑ x, move hq f x = 0 := by
  unfold move
  rw [← sum_div,sum_comm]
  have h (w : KeyA α) : (∑ x, f (P w * x)) = 0 := (Equiv.sum_comp (Equiv.mulLeft (P w)) f).trans hc
  simp only [h,sum_const_zero,zero_div]

omit [DecidableEq α] in
private lemma move_add (f v : U) (t : ℝ) (x : Perm α) :
    move hq (fun y => t*f y + v y) x = t * move hq f x + move hq v x := by
  simp only [move,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]

private lemma linear_nonneg (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ t*a+b) : a = 0 := by
  by_contra hn
  have hh := h ((-b-1)/a)
  rw [div_mul_cancel₀ _ hn] at hh
  linarith

private lemma extremal {S : Finset α} (f v : U)
    (hf : Depends S f) (hc : ∑ x, f x = 0)
    (he : dir P f = g P S.card * sqmass f)
    (hv : Depends S v) (hz : ∑ x, v x = 0) :
    ∑ x, v x * (move hq f x - (1-g P S.card)*f x) = 0 := by
  let l := 1-g P S.card
  let b := l * sqmass v - ∑ x, v x * move hq v x
  rw [move_form] at he
  have hf0 : l * sqmass f - (∑ x, f x * move hq f x) = 0 := by unfold l; linarith
  have hsym : (∑ x, f x * move hq v x) = ∑ x, v x * move hq f x := by
    rw [← move_adj]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  let a := ∑ x, v x * (move hq f x - l*f x)
  have ha : -2*a = 0 := by
    apply linear_nonneg _ b
    intro t
    let u := fun x => t*f x + v x
    have hu : Depends S u := fun x y h => by unfold u; rw [hf x y h,hv x y h]
    have hu0 : ∑ x, u x = 0 := by simp only [u,sum_add_distrib,← mul_sum,hc,hz,mul_zero,add_zero]
    have h := g_good P S.card S le_rfl _ hu hu0
    rw [move_form] at h
    have hu1 : 0 ≤ l * sqmass u - ∑ x, u x * move hq u x := by unfold l; linarith
    have heq : l * sqmass u - (∑ x, u x * move hq u x) =
        t^2*(l * sqmass f - (∑ x, f x * move hq f x)) + t*(-2*a) + b := by
      unfold a b sqmass u
      have heq' (x : Perm α) :
          l*(t*f x+v x)^2 - (t*f x+v x)*move hq (fun y => t*f y+v y) x =
          t^2*(l*f x^2-f x*move hq f x)+t*(-2*(v x*(move hq f x-l*f x)))+
          (l*v x^2-v x*move hq v x)+t*(v x*move hq f x-f x*move hq v x) := by
        rw [move_add]; ring
      have heq'' := sum_congr (s₁:=univ) rfl (fun x _ => heq' x)
      simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,hsym,sub_self,mul_zero,add_zero] at heq''
      exact heq''
    rw [heq,hf0,mul_zero,zero_add] at hu1
    exact hu1
  change a = 0
  linarith

lemma move_eigen {S : Finset α} {f : U} (h : eligible S f) (he : dir P f = g P S.card)
    (x : Perm α) : move hq f x = (1-g P S.card) * f x := by
  obtain ⟨hf,hc,hn⟩ := h
  let v := fun y => move hq f y - (1-g P S.card)*f y
  have hv : Depends S v := by
    intro y z hy
    have hh (w : KeyA α) : f (P w*y) = f (P w*z) :=
      hf _ _ fun j hj => congrArg (P w) (hy j hj)
    simp only [v,move,hh,hf y z hy]
  have hz : ∑ y, v y = 0 := by
    simp only [v,sum_sub_distrib,← mul_sum,hc,move_center hq hc,mul_zero,sub_zero]
  apply sub_eq_zero.mp
  apply sqmass_zero (u:=v) _ x
  simp only [sqmass,sq]
  exact extremal hq f v hf hc (by rw [he,hn,mul_one]) hv hz

lemma drop_orthogonal {S : Finset α} {f : U} (hf : eligible S f)
    (he : dir P f = g P S.card) (hd : g P S.card < g P (S.card-1)) {T : Finset α}
    (ht : T.card ≤ S.card-1) (v : U) (hv : Depends T v) : ∑ σ, f σ * v σ = 0 := by
  classical
  let R := univ.filter (fun π : Perm α => ∀ i ∈ T, π i = i)
  let z := fun x => ∑ π ∈ R, f (x*π)
  have hR : 1 ∈ R := mem_filter.mpr ⟨mem_univ _,fun i _ => rfl⟩
  have hz : Depends T z := by
    intro x y h
    unfold z R
    rw [sum_filter,sum_filter]
    refine Fintype.sum_equiv (Equiv.mulLeft (y⁻¹*x)) _ _ fun π => ?_
    have hp (i : α) (hi : i ∈ T) : (y⁻¹*x*π) i = i ↔ π i = i := by
      change y.symm (x (π i)) = i ↔ _
      rw [Equiv.symm_apply_eq,← h i hi,x.injective.eq_iff]
    simp only [Equiv.coe_mulLeft]
    exact if_congr (forall_congr' fun i => forall_congr' fun hi => (hp i hi).symm)
      (by rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]) rfl
  have hc : ∑ x, z x = 0 := by
    unfold z
    rw [sum_comm]
    exact sum_eq_zero fun π _ => (Equiv.sum_comp (Equiv.mulRight π) f).trans hf.2.1
  have hm (x : Perm α) : move hq z x = (1-g P S.card) * z x := by
    unfold move z
    rw [sum_comm,Finset.sum_div,Finset.mul_sum]
    exact sum_congr rfl fun π _ => by simp only [mul_assoc]; exact move_eigen hq hf he _
  have hE : dir P z = g P S.card * sqmass z := by
    rw [move_form]
    simp only [hm,mul_left_comm (z _) (1-g P S.card),← mul_sum,← sq]
    unfold sqmass
    ring
  have hG := g_good P (S.card-1) T ht z hz hc
  rw [hE] at hG
  have hzero : sqmass z = 0 := by
    exact (sqmass_nonneg z).eq_or_lt.resolve_right (fun hp => hG.not_gt (mul_lt_mul_of_pos_right hd hp)) |>.symm
  have hp : (R.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨1,hR⟩).ne'
  apply (mul_eq_zero.mp (show (R.card:ℝ)*(∑ σ, f σ * v σ) = 0 from ?_)).resolve_left hp
  have hswap (π : Perm α) (hπ : π ∈ R) :
      (∑ σ, f σ * v σ) = ∑ σ, f (σ*π) * v σ := by
    refine Fintype.sum_equiv (Equiv.mulRight π) _ _ (fun σ => ?_) |>.symm
    have hs : v (σ*π) = v σ := hv _ _ fun j hj => congrArg σ ((mem_filter.mp hπ).2 j hj)
    exact congrArg (f (σ*π) * ·) hs.symm
  rw [← nsmul_eq_mul,← sum_const,sum_congr rfl hswap,sum_comm]
  exact sum_eq_zero fun σ _ => by rw [← sum_mul]; exact mul_eq_zero_of_left (sqmass_zero hzero σ) _

end MiMC.Envelope
end
