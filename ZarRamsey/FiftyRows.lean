module

public import ZarRamsey.SubplaneIn

@[expose] public section

/-! The graph of missing pairs for an extremal 50 by 50 array. Any
triangle forces a five-clique. Other components exhaust all twelve
ordinary meetings at each vertex, so the two types cannot coexist. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey

namespace Fifty
open Recovery OneSide Tight

variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {i x y k : α}

/-- Every row in this closed neighbourhood has the same closed neighbourhood. -/
def cluster (M : α → β → ℤ) (i : α) := ∀ x ∈ part M 7 i, part M 7 x = part M 7 i

variable (h : Tight M 7 2)
include h

theorem partFive (hi : i ∈ low M 7) : (part M 7 i).card = 5 := by
  have e := h.partCard hi
  norm_num at e
  exact_mod_cast e

theorem atMostTwo (hi : i ∈ low M 7) (hx : x ∈ low M 7)
    (ne : part M 7 i ≠ part M 7 x) : (part M 7 i ∩ part M 7 x).card ≤ 2 := by
  have t := h.apart hi hx ne
  have u := card_sdiff_add_card_inter (part M 7 i) (part M 7 x)
  rw [partFive h hi] at u
  norm_num at t
  omega

private theorem triangleEq (ix : x ∈ part M 7 i) (iy : y ∈ part M 7 i)
    (xy : y ∈ part M 7 x) (a : i ≠ x) (b : i ≠ y) (c : x ≠ y) :
    part M 7 i = part M 7 x := by
  have hi := h.partLow (symPart ix)
  have hx := h.partLow ix
  by_contra ne
  have u : ({i,x,y} : Finset α) ⊆ part M 7 i ∩ part M 7 x := by
    simp [Finset.insert_subset_iff,h.partSelf hi,h.partSelf hx,ix,iy,xy,symPart ix]
  have r := (card_le_card u).trans (atMostTwo h hi hx ne)
  simp [a,b,c] at r

theorem sameCluster (ix : x ∈ part M 7 i) (a : i ≠ x) (e : part M 7 i = part M 7 x) :
    cluster M i := by
  intro y hy
  by_cases b : i = y
  · rw [b]
  by_cases c : x = y
  · exact c ▸ e.symm
  exact (triangleEq h hy ix (symPart (e ▸ hy : y ∈ part M 7 x)) b a (Ne.symm c)).symm

theorem noCommon (out : ¬cluster M i) (ix : x ∈ part M 7 i)
    (iy : y ∈ part M 7 i) (xy : y ∈ part M 7 x) (a : i ≠ x) (b : i ≠ y) (c : x ≠ y) : False :=
  out (sameCluster h ix a (triangleEq h ix iy xy a b c))

theorem twelve (hi : i ∈ low M 7) (out : ¬cluster M i) :
    (targets M 7 i).card = 12 := by
  let A := (part M 7 i).erase i
  let Y := targets M 7 i
  have ca : A.card = 4 := by rw [card_erase_of_mem (h.partSelf hi),partFive h hi]
  have lo (x) (hx : x ∈ A) : (3:ℤ) ≤ ∑ y ∈ Y, W M 7 x y := by
    obtain ⟨nx,ix⟩ := mem_erase.mp hx
    have ne : part M 7 x ≠ part M 7 i := fun t => out (sameCluster h ix (Ne.symm nx) t.symm)
    have sub : part M 7 x \ part M 7 i ⊆ Y ∩ part M 7 x := by
      intro y hy
      obtain ⟨a,b⟩ := mem_sdiff.mp hy
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨h.partLow a,b⟩,
        ⟨x,mem_inter.mpr ⟨ix,symPart a⟩⟩⟩,a⟩
    rw [h.count]
    exact (h.apart (h.partLow ix) hi ne).trans (Int.ofNat_le.mpr (card_le_card sub))
  have up (y) (hy : y ∈ Y) : ∑ x ∈ A, W M 7 x y ≤ (1:ℤ) := by
    obtain ⟨u,⟨z,hz⟩⟩ := mem_filter.mp hy
    obtain ⟨a,b⟩ := mem_inter.mp hz
    simp_rw [Wsym M 7 _ y]
    rw [h.count]
    exact (Int.ofNat_le.mpr (card_le_card
      (inter_subset_inter_right (erase_subset i _)))).trans (h.fewCommon a b (mem_sdiff.mp u).2)
  have r := sum_le_sum lo
  rw [sum_comm] at r
  have v := r.trans (sum_le_sum up)
  have u := h.targetsCard hi
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,ca] at v
  unfold Y at v
  norm_num at v u
  omega

/-- Every meeting on an ordinary column occurs at the end of a two-step path. -/
theorem lightPair (hi : i ∈ low M 7) (out : ¬cluster M i)
    (hy : y ∈ low M 7) (ne : y ≠ i) {j : β} (hj : j ∈ low (swap M) 7)
    (a : M i j = 1) (b : M y j = 1) : y ∈ targets M 7 i := by
  by_contra no
  have sub : insert y (targets M 7 i) ⊆ (low M 7).erase i := by
    intro x hx
    rcases mem_insert.mp hx with rfl|e
    · exact mem_erase.mpr ⟨ne,hy⟩
    obtain ⟨l,o⟩ := mem_sdiff.mp (mem_filter.mp e).1
    exact mem_erase.mpr ⟨by rintro rfl; exact o (h.partSelf hi),l⟩
  have up := h.meetingBound hi sub (by
    intro x hx
    rcases mem_insert.mp hx with rfl|e
    · exact ⟨j,hj,a,b⟩
    exact h.targetMeets e)
  rw [card_insert_of_notMem no,twelve h hi out] at up
  norm_num at up

omit h in
theorem alsoCluster (c : cluster M x) (hy : y ∈ part M 7 x) : cluster M y := by
  unfold cluster
  rw [c y hy]
  exact c

theorem noMix (hi : i ∈ low M 7) (out : ¬cluster M i) (hk : k ∈ low M 7)
    (c : cluster M k) : False := by
  let F := (high (swap M) 7).filter fun j => M i j = 1
  have lower : ((part M 7 k).card:ℤ) ≤ mass (swap M) F (part M 7 k) := by
    apply covers h.free.flip
    intro y hy
    have notIn : i ∉ part M 7 k := fun t => out (alsoCluster c t)
    have ne : i ≠ y := by rintro rfl; exact notIn hy
    have miss : y ∉ part M 7 i := fun t => notIn (c y hy ▸ symPart t)
    have w : W M 7 i y = 0 := (h.wbit i y).resolve_right fun e => miss (memPart.mpr e)
    obtain ⟨j,a,b⟩ := (meet_iff h.free 7 ne).mp w
    have hj : j ∈ high (swap M) 7 := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra v
      have t := lightPair h hi out (h.partLow hy) (Ne.symm ne)
        (mem_filter.mpr ⟨mem_univ _,v⟩) a b
      obtain ⟨x,hx⟩ := (mem_filter.mp t).2
      obtain ⟨ix,yx⟩ := mem_inter.mp hx
      exact notIn (c x (c y hy ▸ yx) ▸ symPart ix)
    exact ⟨j,mem_filter.mpr ⟨hj,a⟩,b⟩
  have upper : mass (swap M) F (part M 7 k) ≤ ∑ _ ∈ F, (1:ℤ) := by
    apply sum_le_sum
    intro j hj
    obtain ⟨x,⟨a,b⟩,u⟩ := (h.fullTest (mem_filter.mp hj).1).unique h.free (h.ordinaryLow hk)
    rw [deg,sum_eq_single_of_mem x (show x ∈ part M 7 k from a)]
    · exact b.le
    intro y hy ne
    exact (h.free.bit y j).resolve_right (fun t => ne (u _ ⟨hy,t⟩))
  have v := lower.trans upper
  rw [partFive h hk,sum_const,nsmul_eq_mul,h.fullThrough hi] at v
  norm_num at v

theorem fiveCriterion (all : ∀ i ∈ low M 7, cluster M i) : Criterion M 7 7 univ := by
  have lossEq (i : α) : loss M 7 i = 1-flag M 7 i := by rw [loss,h.degrees]; ring
  have lowLoss (i) : loss M 7 i ≤ 1 := by rw [lossEq]; unfold flag; split <;> decide
  refine ⟨h.free,by simpa [side,planeSize] using h.nb,?_,?_,?_,?_,?_,?_⟩
  · intro i _
    rw [lossEq]; unfold flag; split <;> decide
  · intro i _ a x _
    rw [lossEq] at a
    exact h.wzero i x (by omega)
  · intro j
    right
    by_contra! t
    have z : deg (swap M) (high M 7) j = 0 := by
      apply sum_eq_zero
      intro i hi
      exact (h.free.bit _ _).resolve_right (t i (mem_univ _) (by rw [lossEq,flag1 hi]; decide))
    rw [h.block] at z
    unfold flag at z
    split at z <;> contradiction
  · have v := h.flip.cardH
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (high (swap M) 7).card by norm_num at v; omega)
    exact ⟨j,h.fullTest hj,fun x _ => lowLoss x⟩
  · exact fun i _ a => ((lowLoss i).not_gt a).elim
  · intro i hi x _ hx
    have l := (mem_filter.mp hi).2
    rw [lossEq] at l
    exact all i (memLow.mpr (by omega)) x hx

theorem noCluster (ban : ¬ContainsPlane 7 2) (hi : i ∈ low M 7) : ¬cluster M i := by
  intro c
  have all : ∀ x ∈ low M 7, cluster M x := fun _ hx =>
    by_contra fun out => noMix h hx out hi c
  obtain ⟨_,_,_,_,_,_,_,p,_⟩ := (criterion (b := 7) (fiveCriterion h all)
    (by decide) (by decide) (by decide) (by simpa [side,planeSize] using h.na)).1
  exact ban (h.contains p)

end Fifty
end ZarRamsey
