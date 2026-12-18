module

public import ZarRamsey.More

@[expose] public section

/-! Lemma 2. Equality in the certificate controls all individual degrees.
Expand the remainder about s on the heavy columns. The squares there and
the products of consecutive integers on the light columns must vanish. -/
open Finset Function
open scoped Classical
namespace ZarRamsey
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {q r a s L : ℤ}

abbrev high (M : α → β → ℤ) (q : ℤ) := heavy M univ univ q
abbrev low (M : α → β → ℤ) (q : ℤ) := light M univ univ q

structure Certificate (q r a s L h : ℤ) : Prop where
  order : 3 ≤ q
  deletions : 4 ≤ r
  positive : 0 < a
  step : 1 ≤ s
  lower : 0 < L
  upper : 2*L ≤ 2*q-r
  choice : L = q+1-r+s
  constant : 0 ≤ base q (side q r) a s L
  rising : 0 ≤ slope q a s L ∨ h ≤ a
  falling : slope q a s L ≤ 2*L

structure AtBound (M : α → β → ℤ) (q r a s L : ℤ) : Prop where
  cert : Certificate q r a s L (max ((high M q).card:ℤ) (high (swap M) q).card)
  free : Free M
  rows : ((univ : Finset α).card : ℤ) = side q r
  cols : ((univ : Finset β).card : ℤ) = side q r
  size : q*side q r+a ≤ mass M univ univ

structure Degrees (M : α → β → ℤ) (q a s L : ℤ) : Prop where
  count : ((high M q).card : ℤ) = a
  heavy : ∀ i ∈ high M q, deg M univ i = q+1
  light : ∀ i ∈ low M q, deg M univ i = q
  onHeavy : ∀ j ∈ high (swap M) q, deg (swap M) (high M q) j = L-s
  onLight : ∀ j ∈ low (swap M) q, deg (swap M) (high M q) j = L ∨
    deg (swap M) (high M q) j = L+1

namespace AtBound
variable (g : AtBound M q r a s L)
include g

theorem flip : AtBound (swap M) q r a s L :=
  ⟨by rw [max_comm]; exact g.cert,g.free.flip,g.cols,g.rows,by rw [←turn M]; exact g.size⟩

theorem oriented (ord : (high (swap M) q).card ≤ (high M q).card) :
    ((high M q).card : ℤ) = a ∧ ((high (swap M) q).card : ℤ) = a ∧
    base q (side q r) a s L = 0 ∧ mass M univ univ = q*side q r+a ∧
    mass M (high M q) univ = (q+1)*a ∧ mass M (high M q) (high (swap M) q) = (L-s)*a := by
  have h := g.cert
  have c := g.free.counts (r := r) (show 1 ≤ q by linarith only [h.order])
    rfl h.positive g.rows g.cols g.size ord
  obtain ⟨b,x,m,e,z,y⟩ := c.rigid h.order h.deletions h.positive h.step h.lower h.upper
    h.choice h.constant (h.rising.imp_right (le_trans (le_max_left _ _))) h.falling
  refine ⟨x,y,b,e,m,?_⟩
  rw [x,y] at z
  unfold D at z
  linarith only [z]

theorem count : ((high M q).card : ℤ) = a := by
  rcases le_total (high (swap M) q).card (high M q).card with h|h
  · exact (g.oriented h).1
  · exact (g.flip.oriented h).2.1

theorem totals :
    base q (side q r) a s L = 0 ∧ mass M univ univ = q*side q r+a ∧
    mass M (high M q) univ = (q+1)*a ∧ mass M (high M q) (high (swap M) q) = (L-s)*a :=
  (g.oriented (by have := g.count; have := g.flip.count; omega)).2.2

theorem highDegrees (i) (hi : i ∈ high M q) : deg M univ i = q+1 := by
  have z : ∑ x ∈ high M q, (deg M univ x-(q+1)) = 0 := by
    rw [sum_sub_distrib,←mass,g.totals.2.2.1,sum_const,nsmul_eq_mul,g.count]; ring
  apply sub_eq_zero.mp
  exact (sum_eq_zero_iff_of_nonneg (fun x hx =>
    show 0 ≤ deg M univ x-(q+1) by
      have := (mem_filter.mp (show x ∈ high M q from hx)).2; omega)).mp z i hi

theorem lowDegrees (i) (hi : i ∈ low M q) : deg M univ i = q := by
  have z : ∑ x ∈ low M q, (q-deg M univ x) = 0 := by
    have c := splitCard M univ univ q
    have e := splitSum M univ univ q (deg M univ)
    change mass M (high M q) univ + mass M (low M q) univ = mass M univ univ at e
    rw [g.totals.2.2.1,g.totals.2.1] at e
    rw [g.rows,g.count] at c
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mass]
    linarith only [e,congrArg (q*·) c]
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun _ h =>
    sub_nonneg.mpr (le_of_not_gt (mem_filter.mp h).2))).mp z i hi)).symm

theorem degrees : Degrees M q a s L := by
  let x := deg (swap M) (high M q)
  let T := high (swap M) q
  let U := low (swap M) q
  have rem : ∑ j, (L-x j)*(L-x j+1) ≤ s*(s+1)*a := by
    have h := g.free.cross univ (Subset.refl (high M q))
    rw [←pairLine _ _ L,←mass,←turn M,g.totals.2.2.1,g.count,g.cols] at h
    have e := g.totals.1
    unfold x
    unfold base at e
    linarith only [e,h]
  have hz : ∑ j ∈ T, (L-x j) = s*a := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,g.flip.count]
    have b : ∑ j ∈ T, x j = (L-s)*a :=
      (turn M (high M q) T).symm.trans g.totals.2.2.2
    rw [b]; ring
  have h (j) : (L-x j)*(L-x j+1) =
      (L-x j-s)^2+(2*s+1)*(L-x j)-s^2 := by ring
  rw [←splitSum (swap M) univ univ q] at rem
  change (∑ j ∈ T, _) + (∑ j ∈ U, _) ≤ _ at rem
  rw [sum_congr (s₂ := T) rfl (fun j _ => h j),sum_sub_distrib,sum_add_distrib,
    ←mul_sum,hz,sum_const,nsmul_eq_mul,g.flip.count] at rem
  have p (j) (_ : j ∈ T) := sq_nonneg (L-x j-s)
  have v (j) (_ : j ∈ U) := cons (L-x j)
  have e : (∑ j ∈ T, (L-x j-s)^2) = 0 := by linarith only [rem,sum_nonneg p,sum_nonneg v]
  have z : (∑ j ∈ U, (L-x j)*(L-x j+1)) = 0 := by linarith only [rem,e,sum_nonneg v]
  refine ⟨g.count,g.highDegrees,g.lowDegrees,?_,?_⟩
  · intro j hj
    change x j = _
    have u := sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg p).mp e j hj)
    omega
  · intro j hj
    change x j = L ∨ x j = L+1
    rcases mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg v).mp z j hj) with w|w <;> omega

theorem equality : base q (side q r) a s L = 0 ∧ mass M univ univ = q*side q r+a ∧
    Degrees M q a s L ∧ Degrees (swap M) q a s L :=
  ⟨g.totals.1,g.totals.2.1,g.degrees,g.flip.degrees⟩

end AtBound
end ZarRamsey
