module

public import ZarRamsey.Cubic

@[expose] public section

/-! Propagate a deletion bound from R to any smaller number of deletions.
Every nonempty square of side at most q²+q+1 has a row and a column of
degree at most q+1. Removing them costs at most 2(q+1) marks. -/
open Finset Function
namespace ZarRamsey
variable {q r R w n : ℤ}

theorem Free.shortRow {α β : Type} {M : α → β → ℤ} {A : Finset α} {B : Finset β}
    (f : Free M) (hq : 1 ≤ q) (hn : 0 < n) (size : n ≤ planeSize q)
    (ca : (A.card : ℤ) = n) (cb : (B.card : ℤ) = n) : ∃ i ∈ A, deg M B i ≤ q+1 := by
  by_contra! bad
  have he : heavy M A B (q+1) = A := filter_true_of_mem bad
  have cut := f.cut A B (q+1) hn.le (by rw [he,ca]) (by omega : 0 ≤ q+1)
  rw [cb] at cut
  have neg : n-1 < (q+1)*(q+2) := by unfold planeSize at size; linarith
  linarith only [cut,mul_lt_mul_of_pos_left neg hn]

theorem Upper.oneLess (g : Upper (side q (r+1)) (bound q (r+1) w))
    (hq : 1 ≤ q) (hr : 0 ≤ r) (hn : 0 < side q r) :
    Upper (side q r) (bound q r w) := by
  classical
  intro α β M A B f ca cb
  have size : side q r ≤ planeSize q := by unfold side planeSize; omega
  obtain ⟨i,hi,di⟩ := f.shortRow hq hn size ca cb
  obtain ⟨j,hj,dj⟩ := f.flip.shortRow hq hn size cb ca
  have low : deg (swap M) (A.erase i) j ≤ deg (swap M) A j :=
    sum_le_sum_of_subset_of_nonneg (erase_subset i A) (fun x _ _ => f.nonneg x j)
  have row : mass M (A.erase i) B = mass M A B - deg M B i := sum_erase_eq_sub hi
  have col : mass M (A.erase i) (B.erase j) =
      mass M (A.erase i) B - deg (swap M) (A.erase i) j := by
    rw [turn,turn M (A.erase i) B]; exact sum_erase_eq_sub hj
  have val := g M (A.erase i) (B.erase j) f
    (by rw [card_erase_of_mem hi]; unfold side at *; omega)
    (by rw [card_erase_of_mem hj]; unfold side at *; omega)
  unfold bound at *
  linarith only [row,col,di,dj,low,val]

theorem Upper.smaller (g : Upper (side q R) (bound q R w))
    (hq : 1 ≤ q) (pos : 0 < side q R) (hr : 0 ≤ r) (le : r ≤ R) :
    Upper (side q r) (bound q r w) := by
  suffices ∀ d : ℕ, (d : ℤ) ≤ R → Upper (side q (R-d)) (bound q (R-d) w) by
    simpa only [show R-((R-r).toNat : ℤ) = r by omega] using this (R-r).toNat (by omega)
  intro d
  induction d with
  | zero => intro _; simpa using g
  | succ d ih =>
    intro hd
    apply Upper.oneLess _ hq (by omega) (by unfold side at *; omega)
    rw [show R-((d+1 : ℕ) : ℤ)+1 = R-d by omega]
    exact ih (by omega)

/-- The full range of the cubic one-colour bound. -/
theorem cubicUpper (hq : 17 ≤ q) (hr : 0 ≤ r) (le : r ≤ cubicRoot q) :
    Upper (side q r) (bound q r q) := by
  have small := (Cubic.valid hq).2.2.2.1
  exact (Cubic.boundary hq).smaller (by omega) (by unfold side; linarith [sq_nonneg q]) hr le

end ZarRamsey
