module

public import ZarRamsey.SixDegrees

@[expose] public section

open Finset Function
namespace ZarRamsey
variable {α β : Type} [Fintype α] [Fintype β] {q s : ℤ} {M : α → β → ℤ}

def flag (M : α → β → ℤ) (q : ℤ) (i : α) : ℤ := if q < deg M univ i then 1 else 0
def full (M : α → β → ℤ) (q : ℤ) (i : α) : ℤ := q+flag M q i

def degreeOrder (s : ℤ) := if s = 2 then 6 else s*(s+1)^2
def rebuildOrder (s : ℤ) := max 8 (degreeOrder s)

structure Tight (M : α → β → ℤ) (q s : ℤ) : Prop where
  hs : 2 ≤ s
  hq : degreeOrder s ≤ q
  free : Free M
  na : ((univ : Finset α).card : ℤ) = side q (planeSize s)
  nb : ((univ : Finset β).card : ℤ) = side q (planeSize s)
  total : mass M univ univ = subBound q s

theorem Tight.flip (g : Tight M q s) : Tight (swap M) q s :=
  ⟨g.hs,g.hq,g.free.flip,g.nb,g.na,(turn M univ univ).symm.trans g.total⟩

theorem tightUpper (hs : 2 ≤ s) (hq : degreeOrder s ≤ q) :
    Upper (side q (planeSize s)) (subBound q s) := by
  unfold degreeOrder at hq
  split at hq
  next e =>
    subst s
    exact seven (by omega)
  next => exact uniformSubplane (by omega) hq

theorem Tight.profile (g : Tight M q s) :
    Degrees M q ((q-s)*(q-s^2)) s (q-s^2) := by
  have hq := g.hq
  unfold degreeOrder at hq
  split at hq
  next e =>
    subst s
    by_cases lowOrder : q = 6
    · subst q
      have d : ThirtySix.Data M := ⟨g.free,g.na,g.nb,g.total⟩
      exact d.atBound.degrees
    have d : Seven.Data M q := ⟨by omega,g.free,g.na,g.nb,by
      rw [g.total]; unfold subBound bound side planeSize; ring⟩
    exact d.atBound.degrees
  next ne =>
    have hs : (5:ℝ)/2 ≤ s := by
      have h : (3:ℝ) ≤ s := by exact_mod_cast (show 3 ≤ s by have := g.hs; omega)
      linarith only [h]
    have p := uniformParams (s := s) (r := planeSize s) (q := q) hs
      (by unfold planeSize; push_cast; rfl) (by exact_mod_cast hq)
    have u : (mass M univ univ:ℝ) = (q:ℝ)*side q (planeSize s)+(q-s)*(q-(s:ℝ)^2) := by
      rw [g.total]; unfold subBound bound side planeSize; push_cast; ring
    obtain ⟨n,h,l⟩ := Uniform.blocks g.free p (by exact_mod_cast g.na)
      (by exact_mod_cast g.nb) u.ge
    rw [turn] at u
    obtain ⟨_,h',l'⟩ := Uniform.blocks g.free.flip p (by exact_mod_cast g.nb)
      (by exact_mod_cast g.na) u.ge
    refine ⟨by unfold high; exact_mod_cast n,fun i hi => (h i hi).1,
      fun i hi => (l i hi).1,?_,?_⟩
    · intro j hj
      have a := (h' j hj).2
      unfold planeSize at a
      push_cast at a
      unfold high
      apply Int.cast_injective (α := ℝ)
      push_cast
      linarith only [a]
    · intro j hj
      left
      unfold high
      exact_mod_cast (l' j hj).2

theorem Tight.cardH (g : Tight M q s) :
    ((high M q).card : ℤ) = (q-s)*(q-s^2) := g.profile.count

theorem flagSum (M : α → β → ℤ) (q : ℤ) : ∑ i, flag M q i = (high M q).card := by
  simp [flag,high,heavy,sum_boole]

theorem Tight.degrees (g : Tight M q s) (i : α) :
    deg M univ i = q+flag M q i := by
  unfold flag
  split
  next h => exact g.profile.heavy i (mem_filter.mpr ⟨mem_univ _,h⟩)
  next h =>
    rw [add_zero]
    exact g.profile.light i (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem Tight.block (g : Tight M q s) (j : β) :
    deg (swap M) (high M q) j = q-s^2-s*flag (swap M) q j := by
  let x := deg (swap M) (high M q)
  have sx : ∑ j, x j = (q+1)*((q-s)*(q-s^2)) :=
    by
      unfold x
      rw [←mass,←turn M,mass,sum_congr rfl g.profile.heavy,sum_const,nsmul_eq_mul,g.cardH]
      ring
  have a (j) (_ : j ∈ (univ : Finset β)) : 0 ≤ x j - (q-s^2-s*flag (swap M) q j) := by
    unfold flag x
    split
    next h =>
      rw [g.profile.onHeavy j (mem_filter.mpr ⟨mem_univ _,h⟩),mul_one,sub_self]
    next h =>
      rw [mul_zero,sub_zero]
      rcases g.profile.onLight j (mem_filter.mpr ⟨mem_univ _,h⟩) with e|e <;> omega
  have z : ∑ j, (x j - (q-s^2-s*flag (swap M) q j)) = 0 := by
    rw [sum_sub_distrib,sx,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,
      flagSum,g.flip.cardH,g.nb]
    unfold side planeSize; ring
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg a).mp z j (mem_univ _))

end ZarRamsey
