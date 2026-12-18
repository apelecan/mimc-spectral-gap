import TentACommon
open Finset
open scoped Classical
noncomputable section
namespace MiMC.Envelope.Tent
variable {A : Type} [AddCommGroup A]

def closed (V : Finset A) := 0 ∈ V ∧ ∀ x ∈ V, ∀ y ∈ V, x+y ∈ V

def run (V : Finset A) (e : A) (n : ℕ) :=
  (V ×ˢ range n).image fun p => p.1 + p.2 • e

variable {V : Finset A} {e x : A} {n : ℕ}
lemma mem_run : x ∈ run V e n ↔ ∃ v ∈ V, ∃ i < n, v + i • e = x := by
  simp [run]
  constructor
  · rintro ⟨v,i,⟨hv,hi⟩,he⟩; exact ⟨v,hv,i,hi,he⟩
  rintro ⟨v,hv,i,hi,he⟩; exact ⟨v,i,⟨hv,hi⟩,he⟩

lemma sub_run (hn : 0 < n) : V ⊆ run V e n := by
  intro x hx
  exact mem_run.mpr ⟨x,hx,0,hn,by simp⟩

lemma run_card (V : Finset A) (e : A) (n : ℕ) : (run V e n).card ≤ V.card*n :=
  card_image_le.trans (by rw [card_product,card_range])

lemma run_succ (V : Finset A) (e : A) (n : ℕ) :
    run V e (n+1) ⊆ run V e n ∪ V.image (fun v => v + n • e) := by
  intro x hx
  obtain ⟨v,hv,i,hi,rfl⟩ := mem_run.mp hx
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hlt
  · exact mem_union_right _ (mem_image_of_mem _ hv)
  exact mem_union_left _ (mem_run.mpr ⟨v,hv,i,hlt,rfl⟩)

lemma run_closed (hc : closed V) (hn : 0 < n) (hz : n • e ∈ run V e n) :
    closed (run V e n) ∧ e ∈ run V e n := by
  have hv (x : A) (hx : x ∈ V) (y : A) (hy : y ∈ run V e n) : x+y ∈ run V e n := by
    obtain ⟨v,hv,i,hi,rfl⟩ := mem_run.mp hy
    exact mem_run.mpr ⟨x+v,hc.2 x hx _ hv,i,hi,add_assoc _ _ _⟩
  have hs (x : A) (hx : x ∈ run V e n) : x+e ∈ run V e n := by
    obtain ⟨v,hv',i,hi,rfl⟩ := mem_run.mp hx
    rw [add_assoc,← succ_nsmul]
    rcases (show i+1 ≤ n from hi).eq_or_lt with he|hlt
    · rw [he]
      exact hv v hv' _ hz
    exact mem_run.mpr ⟨v,hv',i+1,hlt,rfl⟩
  have h0 : 0 ∈ run V e n := sub_run hn hc.1
  refine ⟨⟨h0,?_⟩,by simpa using hs _ h0⟩
  intro x hx y hy
  obtain ⟨v,hv',i,hi,rfl⟩ := mem_run.mp hx
  rw [add_right_comm]
  clear hx hi
  induction i with
  | zero => simpa using hv v hv' y hy
  | succ i ih => rw [succ_nsmul,← add_assoc]; exact hs _ ih

private lemma exact_succ (hc : closed V) (hz : n • e ∉ run V e n) :
    (run V e (n+1)).card = (run V e n).card + V.card := by
  have hinj (y : A) : Function.Injective (fun v : A => v+y) :=
    fun _ _ h => add_right_cancel h
  have hneg (v : A) (hv : v ∈ V) : -v ∈ V := by
    have hs : V.image (fun x => x+v) ⊆ V := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact hc.2 z hz v hv
    have he := eq_of_subset_of_card_le hs (card_image_of_injective V (hinj v)).ge
    obtain ⟨x,hx,h⟩ := mem_image.mp (show -v+v ∈ V.image (fun x => x+v) by
      rw [he,neg_add_cancel]; exact hc.1)
    exact add_right_cancel h ▸ hx
  have hd : Disjoint (run V e n) (V.image (fun x => x+n • e)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨u,hu,i,hi,he⟩ := mem_run.mp hx
    refine hz (mem_run.mpr ⟨-v+u,hc.2 _ (hneg v hv) _ hu,i,hi,?_⟩)
    rw [add_assoc,he,neg_add_cancel_left]
  have hrun : run V e (n+1) = run V e n ∪ V.image (fun x => x+n • e) := by
    refine Subset.antisymm (run_succ _ _ _) ?_
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨v,hv,i,hi,rfl⟩ := mem_run.mp h
      exact mem_run.mpr ⟨v,hv,i,by omega,rfl⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact mem_run.mpr ⟨v,hv,n,by omega,rfl⟩
  rw [hrun,card_union_of_disjoint hd,card_image_of_injective V (hinj _)]

theorem choose_block [Fintype A] {s : ℕ} (hs : 1 ≤ s) (hq : s ≤ Fintype.card A) :
    ∃ (V : Finset A) (e : A) (l : ℕ), closed V ∧ 0 < l ∧
      s ≤ (run V e l).card ∧ V.card*l ≤ 2*s := by
  let C := univ.filter (fun V : Finset A => closed V ∧ V.card ≤ s)
  have hc : C.Nonempty := by
    refine ⟨{0},mem_filter.mpr ⟨mem_univ _,?_,by simpa⟩⟩
    simp [closed]
  obtain ⟨V,hV,hm⟩ := exists_max_image C card hc
  obtain ⟨_,hclosed,hVs⟩ := mem_filter.mp hV
  have hp : 0 < V.card := card_pos.mpr ⟨0,hclosed.1⟩
  rcases hVs.eq_or_lt with heq|hlt
  · refine ⟨V,0,1,hclosed,by decide,heq.ge.trans (card_le_card (sub_run (by decide))),by omega⟩
  obtain ⟨e,_,he⟩ := exists_mem_notMem_of_card_lt_card
    (show V.card < (univ : Finset A).card by rw [card_univ]; omega)
  have HG (n : ℕ) (h : V.card*n ≤ 2*s) :
      (run V e n).card = V.card*n ∨ ∃ l : ℕ, 0 < l ∧ s ≤ (run V e l).card ∧ V.card*l ≤ 2*s := by
    induction n with
    | zero => left; simp [run]
    | succ n ih =>
      rw [Nat.mul_succ] at h
      rcases ih (by omega) with hx|hx
      · by_cases hc' : s ≤ (run V e n).card
        · right; exact ⟨n, Nat.pos_of_ne_zero (by intro he; simp [he,run] at hc'; omega),hc',by omega⟩
        left
        have hz : n • e ∉ run V e n := by
          intro hz
          have hn : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he,run] at hz)
          obtain ⟨hB,heB⟩ := run_closed hclosed hn hz
          have hm' := hm _ (mem_filter.mpr ⟨mem_univ _,hB,(not_le.mp hc').le⟩)
          exact (card_lt_card ((ssubset_iff_of_subset (sub_run hn)).mpr ⟨e,heB,he⟩)).not_ge hm'
        rw [exact_succ hclosed hz,hx,Nat.mul_succ]
      exact Or.inr hx
  let l := s / V.card + 1
  have hL : s < V.card*l := by
    unfold l
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  have hU : V.card*l ≤ 2*s := by
    unfold l
    rw [Nat.mul_succ]
    have := Nat.mul_div_le s V.card
    omega
  have hfin : ∃ l : ℕ, 0 < l ∧ s ≤ (run V e l).card ∧ V.card*l ≤ 2*s := by
    rcases HG l hU with h|h
    · exact ⟨l,Nat.succ_pos _,hL.le.trans h.ge,hU⟩
    exact h
  obtain ⟨j,hj,hj1,hj2⟩ := hfin
  exact ⟨V,e,j,hclosed,hj,hj1,hj2⟩

end MiMC.Envelope.Tent
end
