module

public import ZarRamsey.Subfield
public import ZarRamsey.PlaneBlocks

@[expose] public section
open Finset Function
namespace ZarRamsey

set_option maxHeartbeats 900000

/-- Repeatedly drop a row while keeping the density strictly above 1/q. -/
theorem denseRows {α β : Type} {M : α → β → ℤ} {A : Finset α} {B : Finset β}
    {m q : ℤ} (hm : 0 < m) (am : m ≤ A.card)
    (dense : (A.card:ℤ)*B.card < q*mass M A B) :
    ∃ S : Finset α, (S.card:ℤ) = m ∧ m*B.card < q*mass M S B := by
  classical
  by_cases e : (A.card:ℤ) = m
  · exact ⟨A,e,by rwa [←e]⟩
  have t : ∃ i ∈ A, ((A.card:ℤ)-1)*B.card < q*(mass M A B - deg M B i) := by
    by_contra! bad
    have z := sum_le_sum bad
    rw [←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at z
    unfold mass at z dense
    linarith only [z,mul_lt_mul_of_pos_left dense (show (0:ℤ) < A.card-1 by omega)]
  obtain ⟨i,hi,lt⟩ := t
  have sz : ((A.erase i).card:ℤ) = A.card-1 := by rw [card_erase_of_mem hi]; omega
  apply denseRows (M := M) (A := A.erase i) hm (by omega)
  rw [sz,show mass M (A.erase i) B = mass M A B - deg M B i from sum_erase_eq_sub hi]
  exact lt
termination_by A.card
decreasing_by
  classical
  exact card_erase_lt_of_mem hi

theorem denseSquare {m n q e : ℤ} (hm : 0 < m) (le : m ≤ n) (g : Attains n e)
    (dense : n^2 < q*e) : ∃ z, Attains m z ∧ m^2 < q*z := by
  obtain ⟨α,β,M,A,B,f,ha,hb,he⟩ := g
  obtain ⟨S,hs,t⟩ := denseRows (A := A) (B := B) (M := M) (q := q) hm
    (ha.symm ▸ le) (by rw [ha,hb,he,←sq]; exact dense)
  obtain ⟨T,ht,w⟩ := denseRows (A := B) (B := S) (M := swap M) (q := q) hm
    (hb.symm ▸ le) (by rw [hs,mul_comm (B.card:ℤ),←turn]; exact t)
  rw [hs,←turn] at w
  exact ⟨mass M S T,⟨α,β,M,S,T,f,hs,ht,rfl⟩,by rwa [sq]⟩

open Recovery

/-- In the subfield plane of order s, take the complement of s points
and s lines forming the configuration of Section 3.1. -/
theorem cubicBlock {s : ℕ} (hs : IsPrimePow s) :
    Block ((s:ℤ)^3) ((s:ℤ)^2+1) ((s:ℤ)^2+1) ((s:ℤ)^3+3*s-2) := by
  classical
  obtain ⟨_,_,M,A,C,B,D,g,p,a,b⟩ := embedded (k := 3) hs (by decide)
  have h := hs.one_lt
  obtain ⟨P,pc,T,td,cp,ct,e⟩ := p.star (by omega) (s-1) (by omega)
  obtain ⟨u,v,w⟩ := p.delete pc td (r := s) (by omega) (by omega) e
  refine ⟨_,_,M,A,C \ P,B,D \ T,g,sdiff_subset.trans a,sdiff_subset.trans b,?_,?_,?_⟩
  · rw [u,side]; ring
  · rw [v,side]; ring
  · rw [w,bound,show ((s-1:ℕ):ℤ) = s-1 by omega]; ring

/-- At every cubic prime power the colour-class test fails already at
side q² + q − q^(2/3) and at every smaller positive side. -/
theorem subfieldDensity {s : ℕ} (hs : IsPrimePow s) {m : ℤ} (hm : 0 < m)
    (le : m ≤ ((s:ℤ)^3)^2+(s:ℤ)^3-(s:ℤ)^2) :
    ∃ z, Attains m z ∧ m^2 < (s:ℤ)^3*z := by
  obtain ⟨_,_,M,A,B,f,x,y,w⟩ := (cubicBlock hs).delete
  apply denseSquare hm (n := side ((s:ℤ)^3) ((s:ℤ)^2+1)) (by unfold side; linarith only [le])
    (e := mass M A B) ⟨_,_,M,A,B,f,x,y,rfl⟩
  have sp : 1 < (s:ℤ) := by have := hs.one_lt; omega
  rw [w,baseline,side,planeSize]
  linarith only [mul_pos (pow_pos (show (0:ℤ) < s by omega) 3) (show (0:ℤ) < 2*s-3 by omega)]

/-- The coefficient one itself obstructs a colour-class proof, for
arbitrarily large orders q = p³. -/
theorem densityObstruction {c : ℝ} (hc : 1 ≤ c) (N : ℕ) :
    ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ ∀ m : ℤ, 0 < m →
      (m:ℝ) ≤ ((p:ℝ)^3)^2+(p:ℝ)^3-c*(p:ℝ)^2 →
      ∃ z, Attains m z ∧ m^2 < (p:ℤ)^3*z := by
  obtain ⟨p,le,prime⟩ := Nat.exists_infinite_primes N
  refine ⟨p,le,prime,?_⟩
  intro m hm bound
  apply subfieldDensity prime.isPrimePow hm
  have z : (m:ℝ) ≤ ((p:ℝ)^3)^2+(p:ℝ)^3-(p:ℝ)^2 := by
    linarith only [bound,mul_le_mul_of_nonneg_right hc (sq_nonneg (p:ℝ))]
  exact_mod_cast z

end ZarRamsey
