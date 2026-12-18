module

public import ZarRamsey.Differences
public import ZarRamsey.Equality

@[expose] public section

/-! Theorem 5 for four deletions. Full vertices meet every other vertex
on their side. An ordinary row misses too few others for disagreement. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey.Recovery
open OneSide
variable {q b c t K : ℤ}
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {i x : α} {j : β}

structure Four (M : α → β → ℤ) (q : ℤ) : Prop where
  order : 3 ≤ q
  free : Free M
  rows : (Fintype.card α : ℤ) = side q 4
  cols : (Fintype.card β : ℤ) = side q 4
  total : bound q 4 9 ≤ mass M univ univ

namespace Four
variable (p : Four M q)
include p

theorem flip : Four (swap M) q :=
  ⟨p.order,p.free.flip,p.cols,p.rows,by rw [←turn M]; exact p.total⟩

theorem equality : AtBound M q 4 ((q-1)*(q-2)) 1 (q-2) := by
  have h := p.order
  have a : 0 < (q-1)*(q-2) := mul_pos (by omega) (by omega)
  refine ⟨⟨h,by decide,a,by decide,by omega,by omega,by ring,?_,?_,?_⟩,p.free,?_,?_,?_⟩
  · exact le_of_eq (by unfold ZarRamsey.base side; ring)
  · left; unfold slope; linarith
  · unfold slope; linarith
  · rw [card_univ,p.rows]
  · rw [card_univ,p.cols]
  · have z := p.total
    unfold bound at z
    unfold side; linarith only [z]

theorem high (h : i ∈ ZarRamsey.high M q) : loss M q i = 0 := by
  rw [loss,p.equality.highDegrees i h,sub_self]

theorem low (h : i ∈ ZarRamsey.low M q) : loss M q i = 1 := by
  rw [loss,p.equality.lowDegrees i h]; ring

theorem bits (i : α) : loss M q i = 0 ∨ loss M q i = 1 := by
  by_cases h : q < deg M univ i
  · exact Or.inl (p.high (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact Or.inr (p.low (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem light (h : loss M q i = 1) : i ∈ ZarRamsey.low M q := by
  refine mem_filter.mpr ⟨mem_univ _,fun e => ?_⟩
  exact zero_ne_one ((p.high (mem_filter.mpr ⟨mem_univ _,e⟩)).symm.trans h)

theorem full (h : loss M q i = 0) : i ∈ ZarRamsey.high M q := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra z
  exact zero_ne_one (h.symm.trans (p.low (mem_filter.mpr ⟨mem_univ _,z⟩)))

theorem misses (i : α) :
    ∑ x, W M q i x = side q 4 + q - q*deg M univ i - load (swap M) q i := by
  have e := lossSum M q i
  have a (j) (hj : j ∈ ZarRamsey.high (swap M) q) : M i j * loss (swap M) q j = 0 := by
    rw [p.flip.high hj,mul_zero]
  have v (j) (hj : j ∈ ZarRamsey.low (swap M) q) : M i j * loss (swap M) q j = M i j := by
    rw [p.flip.low hj,mul_one]
  rw [←splitSum (swap M) univ univ q,sum_congr rfl a,sum_congr rfl v,
    sum_const_zero,zero_add,p.rows] at e
  have h := splitSum (swap M) univ univ q (M i)
  change load (swap M) q i + (∑ j ∈ ZarRamsey.low (swap M) q, M i j) = deg M univ i at h
  linarith only [h,e]

theorem meets (h : loss M q i = 0) (x : α) : W M q i x = 0 := by
  have e : ∑ z, W M q i z = 0 := by
    rw [p.misses,p.equality.highDegrees i (p.full h),load,
      p.flip.equality.degrees.onHeavy i (p.full h)]
    unfold side; ring
  exact (sum_eq_zero_iff_of_nonneg (fun x _ => nonneg p.free h.ge x)).mp e x (mem_univ _)

theorem enough (h : loss M q i = 1) : q-2 ≤ load (swap M) q i := by
  rcases p.flip.equality.degrees.onLight i (p.light h) with u|u
  · exact u.ge
  exact le_trans (by omega : q-2 ≤ q-2+1) u.ge

theorem size (hi : i ∈ ordinary M q univ) : ((trace M q univ i).card : ℤ) ≤ q-1 := by
  have h := (mem_filter.mp hi).2
  have eq : ((trace M q univ i).card : ℤ) = ∑ x, W M q i x := by
    rw [trace,←sum_boole]
    apply sum_congr rfl
    intro x _
    by_cases ne : i = x
    · subst x; simp [diag p.free,h]
    rcases off p.free q ne with e|e <;> simp [e]
  rw [eq,p.misses,p.equality.lowDegrees i (p.light h),side]
  linarith only [p.enough h]

theorem testFull (hj : j ∈ ZarRamsey.high (swap M) q) : test M q univ j :=
  ⟨subset_univ _,p.flip.meets (p.flip.high hj)⟩

theorem fixed (j : β) : loss (swap M) q j = 0 ∨
    ∃ i ∈ (univ : Finset α), loss M q i = 0 ∧ M i j = 1 := by
  rcases p.flip.bits j with h|h
  · exact Or.inl h
  right
  have z : load M q j ≠ 0 := by
    have t : q-2 ≤ load M q j := p.flip.enough h
    have := p.order; omega
  obtain ⟨i,hi,v⟩ := exists_ne_zero_of_sum_ne_zero z
  exact ⟨i,mem_univ _,p.high hi,(p.free.bit i j).resolve_left v⟩

theorem subset {y : α} (hi : i ∈ ordinary M q univ) (hy : y ∈ ordinary M q univ)
    (a : y ∈ trace M q univ i) : trace M q univ i ⊆ trace M q univ y := by
  intro x hx
  by_contra n
  have ne : i ≠ y := by rintro rfl; contradiction
  have b : i ∈ trace M q univ y := mem_filter.mpr
    ⟨mem_univ _,(Wsym _ _ _ _).trans (mem_filter.mp a).2⟩
  have t : 1 < (trace M q univ y ∩ trace M q univ i).card :=
    one_lt_card.mpr ⟨i,mem_inter.mpr ⟨b,own p.free hi⟩,y,mem_inter.mpr ⟨own p.free hy,a⟩,ne⟩
  have light : loss M q x = 1 := by
    apply (p.bits x).resolve_left
    intro h
    exact zero_ne_one ((p.meets h i).symm.trans ((Wsym M q x i).trans (mem_filter.mp hx).2))
  let J := (ZarRamsey.high (swap M) q).filter fun j => M x j = 1
  have v : (J.card : ℤ) = load (swap M) q x := by
    unfold J
    rw [←sum_boole]
    exact sum_congr rfl fun j _ => by rcases p.free.bit x j with z|z <;> simp [swap,z]
  have h := comparison p.free hi hy (mem_sdiff.mpr ⟨hx,n⟩) (J := J)
    (fun _ z => p.testFull (mem_filter.mp z).1)
    (fun _ z => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp z).2⟩)
  have := card_sdiff_add_card_inter (trace M q univ y) (trace M q univ i)
  have := p.enough light; have := p.size hy
  omega

theorem criterion : Criterion M q 4 univ := by
  refine ⟨p.free,p.cols,?_,fun _ _ h x _ => p.meets h x,p.fixed,?_,?_,?_⟩
  · intro i _; have := p.bits i; omega
  · have e := p.flip.equality.count
    have u := p.equality.cert.positive
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (ZarRamsey.high (swap M) q).card by omega)
    exact ⟨j,p.testFull hj,fun x _ => by have := p.bits x; omega⟩
  · intro i _ e; have := p.bits i; omega
  · intro i hi y hy a
    have b : i ∈ trace M q univ y := mem_filter.mpr
      ⟨mem_univ _,(Wsym _ _ _ _).trans (mem_filter.mp a).2⟩
    exact Subset.antisymm (p.subset hy hi b) (p.subset hi hy a)

theorem unique : UniqueCompletion q M :=
  (Recovery.criterion p.criterion (by have := p.order; omega) (b := 4) (by decide)
    (by have := p.order; omega) p.rows).1

end Four
end ZarRamsey.Recovery
