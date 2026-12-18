module

public import ZarRamsey.Uniform
public import ZarRamsey.Equality

@[expose] public section

/-! At seven deletions, keep both the overlap loss and the integer
remainder from light columns. Together these control the heavy count down to q = 7. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey

namespace Seven
open ZarRamsey.Uniform
variable {α β : Type} [Fintype α] [Fintype β] {q : ℤ} {M : α → β → ℤ}
set_option maxHeartbeats 650000

private theorem adjusted {z d : ℤ} (hd : 0 ≤ d) (hz : d ≤ z+1) {l c : ℤ}
    (step : l = 2 ∧ c = 3 ∨ l = 1 ∧ c = 1) :
    c*d ≤ (z-3)*(z-2)+l*z*d := by
  by_cases h : d = 0
  · rw [h,mul_zero,mul_zero,add_zero]
    linarith only [cons (z-3)]
  by_cases b : 2 ≤ z
  · have a : 0 ≤ (z-3)*(z-2) := by linarith only [cons (z-3)]
    rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      linarith only [a,mul_nonneg (show 0 ≤ z-2 by omega) hd,hd]
  have u : z = 0 ∨ z = 1 := by omega
  rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases u with rfl|rfl <;> omega

private theorem budget (f : Free M) {l c : ℤ} (step : l = 2 ∧ c = 3 ∨ l = 1 ∧ c = 1) :
    let S := high M q
    let U := low (swap M) q
    c*deficit (swap M) univ univ q ≤
      (∑ j ∈ U, (q-4-deg (swap M) S j)*(q-4-deg (swap M) S j+1)) +
      l*(loss (swap M) univ univ q-deficit (swap M) univ univ q) := by
  intro S U
  unfold loss deficit
  rw [←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have a := le_of_not_gt (mem_filter.mp hj).2
  have b : deg (swap M) S j ≤ deg (swap M) univ j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => f.nonneg i j
  have h := adjusted (z := q-1-deg (swap M) S j)
    (sub_nonneg.mpr a) (by omega) step
  change _ ≤ _ + l*((q-deg (swap M) S j)*_ - _)
  linarith only [h]

structure Data (M : α → β → ℤ) (q : ℤ) : Prop where
  order : 7 ≤ q
  free : Free M
  rows : ((univ : Finset α).card : ℤ) = side q 7
  cols : ((univ : Finset β).card : ℤ) = side q 7
  total : mass M univ univ = q*side q 7+(q-2)*(q-4)

namespace Data
variable (g : Data M q)
include g

theorem flip : Data (swap M) q :=
  ⟨g.order,g.free.flip,g.cols,g.rows,by rw [←turn M]; exact g.total⟩

private theorem better :
    let S := high M q
    let T := high (swap M) q
    let D := deficit (swap M) univ univ q
    let E := loss (swap M) univ univ q
    2*mass M S T+(E-D) ≤ (2*q-7)*((S.card:ℤ)+T.card)-2*(q-1)*((q-2)*(q-4)) ∧
      (T.card:ℤ)-(q-2)*(q-4) ≤ D := by
  intro S T D E
  have h := Uniform.crossing g.free univ univ q
  have k := g.free.flip.one univ univ q
  have p := totalDef (swap M) univ univ q
  have b := (totals (swap M) univ univ q).1
  dsimp only at h k b
  rw [show swap (swap M) = M from rfl,←turn M univ univ,←turn M S T] at k
  rw [←turn M univ univ,g.total,g.cols] at p
  rw [g.total,g.cols,g.rows] at k
  rw [g.rows] at h
  unfold S T D E high
  unfold side at h k p
  constructor
  · linarith only [h,k,congrArg ((q-1)*·) p]
  · linarith only [p,b]

private theorem tangents {l c : ℤ} (step : l = 2 ∧ c = 3 ∨ l = 1 ∧ c = 1) :
    let b := q-4-l
    let L := q-4
    let h := ((high M q).card:ℤ)
    let k := ((high (swap M) q).card:ℤ)
    let a := (q-2)*(q-4)
    2*L*(q+1)*h-l*((2*q-7)*(h+k)-2*(q-1)*a)-k*b*(b+1)-
      (side q 7-k)*L*(L+1)+c*(k-a) ≤ h*(h-1) := by
  intro b L h k a
  let S := high M q
  let T := high (swap M) q
  let U := low (swap M) q
  let x := deg (swap M) S
  have r := g.free.cross univ (Subset.refl S)
  rw [←splitSum (swap M) univ univ q,←pairLine U x L] at r
  have z := (add_le_add (tangent T x b) le_rfl).trans r
  have csz : (T.card:ℤ)+U.card = side q 7 := (splitCard _ _ _ _).trans g.cols
  have a1 : ∑ j ∈ U, x j = mass M S univ - mass M S T := by
    rw [turn M S univ,turn M S T]
    exact eq_sub_of_add_eq' (splitSum (swap M) univ univ q x)
  have a2 : ∑ j ∈ T, x j = mass M S T := (turn M S T).symm
  change 2*b*(∑ j ∈ T, x j)-_+(2*L*(∑ j ∈ U, x j)-_+_) ≤ _ at z
  rw [a1,a2,show (U.card:ℤ) = side q 7-T.card by omega] at z
  obtain ⟨up,df⟩ := g.better
  have pd := budget (q := q) g.free step
  have r1 := mul_le_mul_of_nonneg_left (totals M univ univ q).1
    (show 0 ≤ 2*L by have := g.order; unfold L; omega)
  have r2 := mul_le_mul_of_nonneg_left up (show 0 ≤ l by omega)
  have r3 := mul_le_mul_of_nonneg_left df (show 0 ≤ c by omega)
  dsimp only [L,b,h,k,a,x,S,T,U,high,low] at z r1 r2 r3 pd ⊢
  linarith only [z,pd,r1,r2,r3]

theorem heavyLe (ord : (high (swap M) q).card ≤ (high M q).card) :
    ((high M q).card:ℤ) ≤ (q-2)*(q-4) := by
  have hq := g.order
  let h := ((high M q).card:ℤ)
  let k := ((high (swap M) q).card:ℤ)
  let a := (q-2)*(q-4)
  let u := h-a
  have ha : 0 < a := mul_pos (by omega) (by omega)
  have z := g.free.counts (r := 7) (by omega : 1 ≤ q) rfl ha g.rows g.cols g.total.ge ord
  have hk : k ≤ h := by omega
  by_contra! bad
  have pos : 0 < u := sub_pos.mpr bad
  have lo : 2*q-10 ≤ u := by
    by_contra! neg
    have d := mul_pos pos (show 0 < 2*q-10-u by omega)
    have t := g.tangents (l := 2) (c := 3) (by decide)
    dsimp only [u,h,k,a,high,side] at d t hk
    linarith only [t,d,hk]
  have hi : u ≤ 2*q-4 := by
    by_contra! neg
    have t := z.cut (a+2*q-3) (q-3) (by omega) (by change a+2*q-3 ≤ h; omega) (by omega)
    unfold a at t
    linarith only [t,hq]
  by_cases m : u ≤ 2*q-6
  · have d := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr m)
    have t := g.tangents (l := 1) (c := 1) (by decide)
    dsimp only [u,h,k,a,high,side] at d t
    linarith only [t,d,sq_nonneg (q-7),hq]
  · have d := mul_nonneg (show 0 ≤ u-(2*q-5) by omega) (sub_nonneg.mpr hi)
    have t := z.tangents (b := q-5) (L := q-3) (by omega) (by omega) (by omega)
    have f : 0 ≤ u-(2*q-5) := by omega
    dsimp only [u,h,k,a,high,side] at d t f
    linarith only [t,d,f,sq_nonneg (q-7),hq]

theorem atBound : AtBound M q 7 ((q-2)*(q-4)) 2 (q-4) := by
  have hq := g.order
  refine ⟨⟨by omega,by decide,mul_pos (by omega) (by omega),by decide,by omega,
    by omega,by omega,?_,Or.inr ?_,?_⟩,g.free,g.rows,g.cols,g.total.ge⟩
  · unfold base side; linarith
  · rcases le_total (high (swap M) q).card (high M q).card with o|o
    · have := g.heavyLe o; omega
    · have h := g.flip.heavyLe o
      omega
  · unfold slope; linarith

end Data
end Seven
end ZarRamsey
