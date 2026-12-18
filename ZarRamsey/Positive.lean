module

public import ZarRamsey.Differences

@[expose] public section

/-! Positivity of the difference between the two counts below makes
missing an ordinary row an equivalence relation. No spectral estimate is needed. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey

open Recovery OneSide
variable {α β : Type} [Fintype α] [Fintype β] {q s : ℤ} {M : α → β → ℤ}
  {i k x y : α} {j : β}

def part (M : α → β → ℤ) (q : ℤ) (i : α) := univ.filter (fun j => W M q i j = 1)
theorem memPart {i j : α} : j ∈ part M q i ↔ W M q i j = 1 := by simp [part]

theorem flag0 (h : i ∈ low M q) : flag M q i = 0 := by simp [flag,(mem_filter.mp h).2]
theorem flag1 (h : i ∈ high M q) : flag M q i = 1 := by simp [flag,(mem_filter.mp h).2]

theorem symPart (h : x ∈ part M q i) : i ∈ part M q x :=
  memPart.mpr ((Wsym M q x i).trans (memPart.mp h))

namespace Tight
variable (g : Tight M q s)
include g

theorem partLow (h : x ∈ part M q i) : x ∈ low M q := by
  refine mem_filter.mpr ⟨mem_univ _,fun hi => ?_⟩
  exact zero_ne_one ((g.wzero x i (flag1 (mem_filter.mpr ⟨mem_univ _,hi⟩))).symm.trans
    (memPart.mp (symPart h)))

theorem ordinaryLow (h : i ∈ low M q) : i ∈ ordinary M q univ :=
  mem_filter.mpr ⟨mem_univ _,by rw [Recovery.loss,g.degrees,flag0 h]; ring⟩

theorem partSelf (hi : i ∈ low M q) : i ∈ part M q i := by
  rw [memPart,g.diag,flag0 hi]; decide

theorem partCard (hi : i ∈ low M q) : ((part M q i).card:ℤ) = q-s := by
  have w := g.wsum i
  rw [flag0 hi,sub_zero,mul_one] at w
  rw [part,←w,←sum_boole]
  exact sum_congr rfl fun j _ => by rcases g.wbit i j with v|v <;> simp [v]

theorem fullTest (hj : j ∈ high (swap M) q) : test M q univ j :=
  ⟨subset_univ _,fun l => g.flip.wzero j l (flag1 hj)⟩

theorem fullThrough (hx : x ∈ low M q) :
    (((high (swap M) q).filter fun j => M x j = 1).card:ℤ) = q-s^2 := by
  have a := g.flip.block x
  rw [show swap (swap M) = M from rfl,flag0 hx,mul_zero,sub_zero] at a
  rw [←a,←sum_boole]
  exact sum_congr rfl fun j _ => by rcases g.free.bit x j with v|v <;> simp [v]

/-- Every full column through one side of a difference meets the other side. -/
theorem apart (hi : i ∈ low M q) (hk : k ∈ low M q) (ne : part M q i ≠ part M q k) :
    q-s^2 ≤ ((part M q i \ part M q k).card:ℤ) := by
  have sub : ¬part M q k ⊆ part M q i := by
    intro a
    exact ne (eq_of_subset_of_card_le a (by have := g.partCard hi; have := g.partCard hk; omega)).symm
  obtain ⟨x,hx,nx⟩ := not_subset.mp sub
  rw [←g.fullThrough (g.partLow hx)]
  exact comparison g.free (g.ordinaryLow hk) (g.ordinaryLow hi) (mem_sdiff.mpr ⟨hx,nx⟩)
    (fun _ h => g.fullTest (mem_filter.mp h).1)
    (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)

theorem noFull (a : x ∈ part M q i) (b : x ∈ part M q y)
    (ne : i ≠ y) (hj : j ∈ high (swap M) q) (u : M i j = 1) (v : M y j = 1) : False :=
  ne (((g.fullTest hj).unique g.free (g.ordinaryLow (g.partLow a))).unique
    ⟨symPart a,u⟩ ⟨symPart b,v⟩)

/-- If i and y meet and both miss x, they meet on a light column.
The full columns through y therefore cannot use i itself. -/
theorem fewCommon (a : x ∈ part M q i) (b : x ∈ part M q y) (off : y ∉ part M q i) :
    ((part M q i ∩ part M q y).card:ℤ) ≤ s^2-s-1 := by
  have hi := g.partLow (symPart a)
  have hy := g.partLow (symPart b)
  have ne : i ≠ y := fun e => off (e ▸ g.partSelf hi)
  let A := part M q i \ part M q y
  let J := (high (swap M) q).filter fun j => M y j = 1
  have sz : (J.card:ℤ) ≤ (A.erase i).card := by
    refine le_trans ?_ (meetBound g.free _ (fun z => off
      (mem_sdiff.mp (mem_erase.mp z).2).1) (i := y) (B := J)
      (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩))
    apply covers g.free
    intro j hj
    obtain ⟨h,u⟩ := mem_filter.mp hj
    obtain ⟨z,⟨inI,v⟩,_⟩ := (g.fullTest h).unique g.free (g.ordinaryLow hi)
    refine ⟨z,mem_erase.mpr ⟨by rintro rfl; exact g.noFull a b ne h v u,mem_sdiff.mpr ⟨inI,?_⟩⟩,v⟩
    intro inY
    have eq := ((g.fullTest h).unique g.free (g.ordinaryLow hy)).unique (y₁ := z)
      ⟨inY,v⟩ ⟨g.partSelf hy,u⟩
    exact off (eq ▸ (show z ∈ part M q i from inI))
  have mem : i ∈ A := mem_sdiff.mpr ⟨g.partSelf hi,fun h => off (symPart h)⟩
  have pos := card_pos.mpr ⟨i,mem⟩
  rw [card_erase_of_mem mem,Nat.cast_sub pos] at sz
  have v : (J.card:ℤ) = q-s^2 := g.fullThrough hy
  have w : A.card+(part M q i ∩ part M q y).card = (part M q i).card :=
    card_sdiff_add_card_inter _ _
  have := g.partCard hi
  omega

omit g in
def targets (M : α → β → ℤ) (q : ℤ) (i : α) :=
  (low M q \ part M q i).filter fun y => (part M q i ∩ part M q y).Nonempty

theorem meetingBound (hi : i ∈ low M q) {Y : Finset α} (sub : Y ⊆ (low M q).erase i)
    (coversY : ∀ y ∈ Y, ∃ j ∈ low (swap M) q, M i j = 1 ∧ M y j = 1) :
    (Y.card:ℤ) ≤ s^2*(s^2-1) := by
  let J := (low (swap M) q).filter fun j => M i j = 1
  have sz : (J.card:ℤ) = s^2 := by
    have h : deg M (low (swap M) q) i = s^2 := g.flip.lightdeg i (flag0 hi)
    rw [←h]
    unfold J
    rw [←sum_boole]
    exact sum_congr rfl fun j _ => by rcases g.free.bit i j with v|v <;> simp [v]
  have lower : (Y.card:ℤ) ≤ mass (swap M) J Y := by
    apply covers g.free.flip
    intro y hy
    obtain ⟨j,h,u,v⟩ := coversY y hy
    exact ⟨j,mem_filter.mpr ⟨h,u⟩,v⟩
  have upper : mass (swap M) J Y ≤ ∑ _ ∈ J, (s^2-1) := by
    refine (smaller g.free.flip J sub).trans (sum_le_sum fun j hj => ?_)
    obtain ⟨h,m⟩ := mem_filter.mp hj
    rw [show deg (swap M) ((low M q).erase i) j = deg (swap M) (low M q) j-M i j
      from sum_erase_eq_sub hi,g.lightdeg j (flag0 h),m]
  rw [sum_const,nsmul_eq_mul,sz] at upper
  exact lower.trans upper

theorem targetMeets (hy : y ∈ targets M q i) :
    ∃ j ∈ low (swap M) q, M i j = 1 ∧ M y j = 1 := by
  obtain ⟨z,⟨x,hx⟩⟩ := mem_filter.mp hy
  obtain ⟨a,b⟩ := mem_inter.mp hx
  have off := (mem_sdiff.mp z).2
  have ne : i ≠ y := by rintro rfl; exact off (g.partSelf (g.partLow (symPart a)))
  have w : W M q i y = 0 := (g.wbit i y).resolve_right fun e => off (memPart.mpr e)
  obtain ⟨j,u,v⟩ := (meet_iff g.free q ne).mp w
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,fun h =>
    g.noFull a b ne (mem_filter.mpr ⟨mem_univ _,h⟩) u v⟩,u,v⟩

theorem targetsCard (hi : i ∈ low M q) :
    ((targets M q i).card:ℤ) ≤ s^2*(s^2-1) := by
  refine g.meetingBound hi ?_ (fun _ h => g.targetMeets h)
  intro y hy
  obtain ⟨l,o⟩ := mem_sdiff.mp (mem_filter.mp hy).1
  exact mem_erase.mpr ⟨by rintro rfl; exact o (g.partSelf hi),l⟩

theorem count (A : Finset α) (i : α) :
    ∑ x ∈ A, W M q i x = ((A ∩ part M q i).card:ℤ) := by
  rw [part,show A ∩ univ.filter (fun j => W M q i j = 1) =
    A.filter (fun j => W M q i j = 1) by ext; simp,←sum_boole]
  exact sum_congr rfl fun j _ => by rcases g.wbit i j with v|v <;> simp [v]

private theorem range : 0 ≤ q-s^2 ∧ 0 ≤ s^2-s-1 := by
  have t := g.hq
  have h := g.hs
  unfold degreeOrder at t
  split at t
  next e => subst s; constructor <;> linarith
  next => constructor <;> nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ s by omega)]

theorem pairs (a : k ∈ part M q i) (ne : part M q i ≠ part M q k) :
    (q-s^2)^2 ≤ s^2*(s^2-1)*(s^2-s-1) := by
  let A := part M q i \ part M q k
  let Y := targets M q i
  have hi := g.partLow (symPart a)
  have hk := g.partLow a
  have lo (x) (hx : x ∈ A) : q-s^2 ≤ ∑ y ∈ Y, W M q x y := by
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    have off : part M q x ≠ part M q i := fun e =>
      v (symPart (e.symm ▸ a : k ∈ part M q x))
    have sub : part M q x \ part M q i ⊆ Y ∩ part M q x := by
      intro y hy
      obtain ⟨b,c⟩ := mem_sdiff.mp hy
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨g.partLow b,c⟩,
        ⟨x,mem_inter.mpr ⟨u,symPart b⟩⟩⟩,b⟩
    rw [g.count]
    exact (g.apart (g.partLow u) hi off).trans (Int.ofNat_le.mpr (card_le_card sub))
  have up (y) (hy : y ∈ Y) : ∑ x ∈ A, W M q x y ≤ s^2-s-1 := by
    obtain ⟨h,⟨z,hz⟩⟩ := mem_filter.mp hy
    obtain ⟨b,c⟩ := mem_inter.mp hz
    simp_rw [Wsym M q _ y]
    rw [g.count]
    exact le_trans (Int.ofNat_le.mpr (card_le_card (inter_subset_inter_right sdiff_subset)))
      (g.fewCommon b c (mem_sdiff.mp h).2)
  have w := sum_le_sum lo
  rw [sum_comm] at w
  have u := w.trans (sum_le_sum up)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at u
  rw [sq]
  exact (mul_le_mul_of_nonneg_right (g.apart hi hk ne) g.range.1).trans
    (u.trans (mul_le_mul_of_nonneg_right (g.targetsCard hi) g.range.2))

theorem margin (o : 8 ≤ q) :
    s^2*(s^2-1)*(s^2-s-1) < (q-s^2)^2 := by
  have h := g.hq
  have hs := g.hs
  unfold degreeOrder at h
  split at h
  next e =>
    subst s
    nlinarith [sq_nonneg (q-8)]
  next =>
    have p : 0 < s^2 := sq_pos_of_ne_zero (by omega)
    have v : s^2*(s^2-1) < s^4 := by linarith only [p]
    have w : s^2*(s^2-1)*(s^2-s-1) < s^6 := by
      linarith only [mul_le_mul_of_nonneg_right v.le g.range.2,
        mul_pos (pow_pos (by omega : 0 < s) 4) (show 0 < s+1 by omega)]
    have b : s^3 ≤ q-s^2 := by linarith only [h,hs,p]
    linarith only [w,pow_le_pow_left₀ (pow_nonneg (by omega : 0 ≤ s) 3) b 2]

theorem same (o : 8 ≤ q) (a : k ∈ part M q i) : part M q i = part M q k := by
  by_contra ne
  exact (g.margin o).not_ge (g.pairs a ne)

end Tight
end ZarRamsey
