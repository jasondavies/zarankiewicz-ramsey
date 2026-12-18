module

public import ZarRamsey.Tables

@[expose] public section

open Finset Function
namespace ZarRamsey

private theorem light15 {x d : ℤ} (e : x ≤ d) (l : d ≤ 4) :
    5*x-10+2*d ≤ x*(x-1)+x*(d-1) := by
  by_cases sm : x ≤ 2
  · linarith only [cons (x-2),mul_nonneg (show 0 ≤ 2-x by omega) (show 0 ≤ 4-d by omega)]
  · have hx : 3 ≤ x := by omega
    linarith only [mul_nonneg (show 0 ≤ x-2 by omega) (show 0 ≤ x-1-(4-d) by omega)]

private theorem third {α β : Type} {M : α → β → ℤ} {A : Finset α} {B : Finset β}
    (f : Free M) (na : (A.card : ℤ) = 15) (nb : (B.card : ℤ) = 15)
    (he : 62 ≤ mass M A B)
    (hp : (heavy M A B 4).card = 3) (hk : (heavy (swap M) B A 4).card = 3)
    (hz : mass M (heavy M A B 4) (heavy (swap M) B A 4) = 0) :
    5*mass M (heavy M A B 4) B - 2*mass (swap M) (heavy (swap M) B A 4) A ≤ 44 := by
  let P := heavy M A B 4
  let T := heavy (swap M) B A 4
  let U := light (swap M) B A 4
  let x := deg (swap M) P
  let d := deg (swap M) A
  have sub : P ⊆ A := filter_subset _ _
  have c : (U.card : ℤ) = 12 := by
    have z := splitCard (swap M) B A 4
    rw [hk,nb] at z; change ((light (swap M) B A 4).card : ℤ) = 12; omega
  have hx : (∑ j ∈ U, x j) = mass M P B := by
    rw [turn]
    have ht : (∑ j ∈ T, x j) = 0 := (turn M P T).symm.trans hz
    exact (zero_add _).symm.trans ((congrArg (· + ∑ j ∈ U, x j) ht.symm).trans
      (splitSum (swap M) B A 4 x))
  have hd : (∑ j ∈ T, d j) + (∑ j ∈ U, d j) = mass M A B :=
    (splitSum (swap M) B A 4 d).trans (turn M A B).symm
  have hh := f.cross B sub
  have ht := f.cross B (Finset.Subset.refl P)
  have h3 : (P.card : ℤ) = 3 := by simp [P,hp]
  rw [h3,na] at hh
  rw [h3] at ht
  have cc : ∑ j ∈ U, (5*x j-10+2*d j) ≤ (3:ℤ)*(3-1)+3*(15-1) := by
    apply le_trans _ (add_le_add ht hh)
    rw [← sum_add_distrib]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show U ⊆ B from filter_subset _ _) ?_)
    · apply sum_le_sum
      intro j hu
      exact light15 (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => f.nonneg i j))
        (le_of_not_gt (mem_filter.mp hu).2)
    · intro j _ _
      have l : x j ≤ d j := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => f.nonneg i j)
      have m : 0 ≤ x j := sum_nonneg fun i _ => f.nonneg i j
      change 0 ≤ x j*(x j-1)+x j*(d j-1)
      linarith only [cons (x j-1), mul_le_mul_of_nonneg_left l m]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hx, sum_const,nsmul_eq_mul,c] at cc
  change 5*mass M P B-2*(∑ j ∈ T, d j) ≤ 44
  linarith only [cc,hd,he]

private theorem threeOnly {e h k H X : ℤ} (g : Counts 4 6 15 2 e h k H X) :
    h = 3 ∧ k = 3 ∧ X = 0 := by
  have h7 : h < 7 := by
    by_contra! hh
    have := g.cut 7 2 (by decide) hh (by decide)
    omega
  have h3 : 3 ≤ h := by linarith only [g.overlap,g.order,g.nonneg]
  have o := g.order
  have v := g.overlap
  have n := g.nonneg
  have b := g.big
  have l := g.lines 0 1
  have l' := g.lines 1 2
  have kp := g.kpos
  interval_cases h <;> norm_num at * <;> omega

theorem upper15 : Upper 15 61 := by
  intro α β M A B f na nb
  by_contra! bad
  have he : 62 ≤ mass M A B := by omega
  have res : (heavy M A B 4).card = 3 ∧ (heavy (swap M) B A 4).card = 3 ∧
      mass M (heavy M A B 4) (heavy (swap M) B A 4) = 0 := by
    rcases le_total (heavy (swap M) B A 4).card (heavy M A B 4).card with h|h
    · obtain ⟨a,b,c⟩ := threeOnly (f.counts (by decide) (by decide) (by decide) na nb he h)
      exact ⟨by omega,by omega,c⟩
    · rw [turn] at he
      obtain ⟨a,b,c⟩ := threeOnly (f.flip.counts (by decide) (by decide) (by decide) nb na he h)
      rw [show swap (swap M) = M from rfl] at b c
      exact ⟨by omega,by omega,(turn _ _ _).trans c⟩
  obtain ⟨hp,hk,hz⟩ := res
  have a := third f na nb he hp hk hz
  rw [turn] at he hz
  have b := third f.flip nb na he hk hp hz
  rw [show swap (swap M) = M from rfl] at b
  have l := (totals M A B 4).1
  have l' := (totals (swap M) B A 4).1
  rw [hp] at l
  rw [hk] at l'
  norm_num at l l'
  linarith only [a,b,l,l']

theorem six {q : ℤ} (hq : 4 ≤ q) : Upper (side q 6) (bound q 6 16) := by
  rcases eq_or_lt_of_le hq with e|e
  · subst q; exact upper15
  exact sixLarge (by omega)

end ZarRamsey
