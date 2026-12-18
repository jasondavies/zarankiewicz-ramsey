module

public import ZarRamsey.SevenEquality

@[expose] public section

/-! The order-six note. Three integer pair bounds keep the two excesses separate. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey

namespace ThirtySix
open ZarRamsey.Uniform
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ}
set_option maxHeartbeats 600000

private def choices (b L c : ℤ) : Prop :=
  (b = 0 ∧ L = 2 ∧ c = 15) ∨ (b = 1 ∧ L = 2 ∧ c = 7) ∨ (b = 0 ∧ L = 1 ∧ c = 6)

private theorem adjusted {x d b L c : ℤ} (hx : 0 ≤ x) (hd : x ≤ d) (hh : d ≤ 6)
    (step : choices b L c) :
    (12*(L-b)-c)*(6-d) ≤ (L-x)*(L-x+1)+2*(L-b)*((6-x)*(6-d)) := by
  have : x ≤ 6 := hd.trans hh
  rcases step with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    interval_cases x <;> linarith

private theorem budget (f : Free M) {b L c : ℤ} (step : choices b L c) :
    let S := high M 6
    let U := low (swap M) 6
    (12*(L-b)-c)*deficit (swap M) univ univ 6 ≤
      (∑ j ∈ U, (L-deg (swap M) S j)*(L-deg (swap M) S j+1)) +
      2*(L-b)*loss (swap M) univ univ 6 := by
  intro S U
  unfold loss deficit
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  apply adjusted _ _ (le_of_not_gt (mem_filter.mp hj).2) step
  · exact sum_nonneg fun i _ => f.nonneg i j
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => f.nonneg i j

structure Data (M : α → β → ℤ) : Prop where
  free : Free M
  rows : ((univ : Finset α).card : ℤ) = 36
  cols : ((univ : Finset β).card : ℤ) = 36
  total : mass M univ univ = 224

def shift (M : α → β → ℤ) := ((high M 6).card:ℤ)-8
def extra (M : α → β → ℤ) := mass M (high M 6) univ-7*(high M 6).card

namespace Data
variable (g : Data M)
include g

theorem flip : Data (swap M) :=
  ⟨g.free.flip,g.cols,g.rows,by rw [←turn M]; exact g.total⟩

private theorem tangents {b L c : ℤ} (step : choices b L c) :
    let h := ((high M 6).card:ℤ)
    let k := ((high (swap M) 6).card:ℤ)
    2*L*(7*h+extra M)+10*(L-b)*extra M-c*(k-8+extra (swap M))-
      k*b*(b+1)-(36-k)*L*(L+1) ≤ h*(h-1) := by
  intro h k
  let S := high M 6
  let T := high (swap M) 6
  let U := low (swap M) 6
  let x := deg (swap M) S
  have r := g.free.cross univ (Subset.refl S)
  rw [←splitSum (swap M) univ univ 6,←pairLine U x L] at r
  have z := (add_le_add (tangent T x b) le_rfl).trans r
  have csz : (T.card:ℤ)+U.card = 36 := (splitCard _ _ _ _).trans g.cols
  have a1 : ∑ j ∈ U, x j = mass M S univ - mass M S T := by
    rw [turn M S univ,turn M S T]
    exact eq_sub_of_add_eq' (splitSum (swap M) univ univ 6 x)
  have a2 : ∑ j ∈ T, x j = mass M S T := (turn M S T).symm
  change 2*b*(∑ j ∈ T, x j)-_+(2*L*(∑ j ∈ U, x j)-_+_) ≤ _ at z
  rw [a1,a2,show (U.card:ℤ) = 36-T.card by omega] at z
  have up := Uniform.crossing g.free univ univ 6
  rw [g.rows] at up
  have pd := budget g.free step
  have cp : 0 ≤ 2*(L-b) := by unfold choices at step; omega
  have p := totalDef (swap M) univ univ 6
  rw [←turn M univ univ,g.total,g.cols] at p
  have bound := mul_le_mul_of_nonneg_left up cp
  have eq := congrArg (c*·) p
  dsimp only [h,k,x,S,T,U,extra,high,low] at z bound eq pd ⊢
  linarith only [z,pd,eq,bound]

private def tests (u v P Q : ℤ) : Prop :=
  0 ≤ P ∧ 13*u-u^2-9*v+24*P-15*Q ≤ 0 ∧
    13*u-u^2-3*v-16+14*P-7*Q ≤ 0 ∧ -u-u^2-4*v+12*P-6*Q ≤ 0

private theorem bounds : tests (shift M) (shift (swap M)) (extra M) (extra (swap M)) := by
  unfold tests shift
  refine ⟨sub_nonneg.mpr (totals M univ univ 6).1,?_,?_,?_⟩
  · linarith only [g.tangents (b := 0) (L := 2) (c := 15) (by unfold choices; decide)]
  · linarith only [g.tangents (b := 1) (L := 2) (c := 7) (by unfold choices; decide)]
  · linarith only [g.tangents (b := 0) (L := 1) (c := 6) (by unfold choices; decide)]

omit g in
private theorem combine {u v P Q : ℤ} (lo : -u ≤ v) (ord : v ≤ u) (hi : u ≤ 7)
    (a : tests u v P Q) (b : tests v u Q P) : u ≤ 0 := by
  obtain ⟨p,A,B,D⟩ := a
  obtain ⟨q,A',B',D'⟩ := b
  by_contra! pos
  by_cases z : v ≤ 0
  · linarith only [p,A,D',mul_pos pos (show 0 < 8-u by omega),
      mul_nonneg (show 0 ≤ -v by omega) (show 0 ≤ 41+5*v by omega)]
  by_cases h : u ≤ 3
  · linarith only [p,q,A,A',mul_pos pos (show 0 < 4-u by omega),
      mul_pos (show 0 < v by omega) (show 0 < 4-v by omega)]
  · linarith only [p,B,B',mul_nonneg (show 0 ≤ u-4 by omega) (show 0 ≤ 7-u by omega),
      mul_nonneg (show 0 ≤ v by omega) (show 0 ≤ 7-v by omega),h]

theorem heavyLe (ord : (high (swap M) 6).card ≤ (high M 6).card) :
    ((high M 6).card:ℤ) ≤ 8 := by
  have z := g.free.counts (q := 6) (n := 36) (a := 8) (r := 7)
    (by decide) (by decide) (by decide) g.rows g.cols g.total.ge ord
  have hi : ((high M 6).card:ℤ) ≤ 16 := by
    by_contra! bad
    have t := z.cut 17 3 (by decide) (by exact bad) (by decide)
    norm_num at t
  have e : ((high M 6).card:ℤ) ≠ 16 := by
    intro t
    have p := z.lines 2 3
    unfold high at t
    rw [t] at p
    linarith only [p,t,z.big,z.overlap,z.kpos]
  have lo : -(shift M) ≤ shift (swap M) := by
    unfold shift high
    linarith only [z.overlap,z.nonneg]
  have h := combine lo (by unfold shift; omega) (by unfold shift; omega) g.bounds g.flip.bounds
  unfold shift at h; omega

theorem atBound : AtBound M 6 7 8 2 2 := by
  refine ⟨⟨by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,Or.inr ?_,by decide⟩,g.free,g.rows,g.cols,g.total.ge⟩
  rcases le_total (high (swap M) 6).card (high M 6).card with o|o
  · have := g.heavyLe o; omega
  · have := g.flip.heavyLe o; omega

end Data
end ThirtySix
end ZarRamsey
