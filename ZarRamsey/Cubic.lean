module

public import ZarRamsey.CubicPolynomial
public import ZarRamsey.Ramsey

@[expose] public section
namespace ZarRamsey
variable {q r : ℤ}

/-- The floor of the cube root of 3q²/4, specified by integer inequalities below. -/
def cubicRoot (q : ℤ) : ℤ :=
  Nat.findGreatest (fun i : ℕ => 4*i^3 ≤ 3*q.toNat^2) q.toNat

theorem cubicRoot_spec (hq : 1 ≤ q) :
    0 ≤ cubicRoot q ∧ 4*cubicRoot q^3 ≤ 3*q^2 ∧ 3*q^2 < 4*(cubicRoot q+1)^3 := by
  let P (i : ℕ) := 4*i^3 ≤ 3*q.toNat^2
  let r := Nat.findGreatest P q.toNat
  have lo : P r := Nat.findGreatest_spec (Nat.zero_le _) (by simp [P])
  have less : r < q.toNat := by
    have le : r ≤ q.toNat := Nat.findGreatest_le _
    by_contra! h
    have eq : r = q.toNat := by omega
    rw [eq] at lo
    unfold P at lo
    have hn : 0 < q.toNat := by omega
    linarith only [lo, mul_le_mul_of_nonneg_right (show 1 ≤ q.toNat by omega)
        (sq_nonneg q.toNat),sq_pos_of_pos hn]
  have hi : ¬ P (r+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self _) less
  unfold P at lo hi
  rw [←show (q.toNat : ℤ) = q by omega]; simp only [Int.toNat_natCast,cubicRoot]
  exact ⟨Int.natCast_nonneg _,by exact_mod_cast lo,by exact_mod_cast lt_of_not_ge hi⟩

namespace Cubic

def tangentChoice (q r : ℤ) := if q ≤ 21 then 1 else if q ≤ 49 then 2 else q/(r+1)

def Valid (q r s : ℤ) : Prop :=
  1 ≤ s ∧ s+4 < r ∧ 2*s+2 ≤ r ∧ 2*r ≤ q ∧ 0 < gap q r s

instance (q r s : ℤ) : Decidable (Valid q r s) := by unfold Valid; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem finiteChecks : ∀ i : Fin 263,
    let q : ℤ := i.val+17
    Valid q (cubicRoot q) (tangentChoice q (cubicRoot q)) := by
  decide +kernel

theorem validSmall (hq : 17 ≤ q) (b : q < 280) :
    Valid q (cubicRoot q) (tangentChoice q (cubicRoot q)) := by
  have e := finiteChecks ⟨(q-17).toNat,by omega⟩
  dsimp only at e
  rwa [show ((q-17).toNat : ℤ)+17 = q by omega] at e

theorem validLarge (hq : 280 ≤ q) (hr : 0 ≤ r)
    (lo : 4*r^3 ≤ 3*q^2) (hi : 3*q^2 < 4*(r+1)^3) :
    Valid q r (q/(r+1)) := by
  have size : 7*(r+1) ≤ q := by
    by_contra! h
    have p := pow_le_pow_left₀ (show 0 ≤ q-7 by omega) (show q-7 ≤ 7*r by omega) 3
    linarith only [lo,p,mul_nonneg (show 0 ≤ q-280 by omega) (sq_nonneg q),hq,sq_nonneg q]
  let s := q/(r+1)
  have rp : 0 < r+1 := by omega
  have left : s*(r+1) ≤ q := Int.ediv_mul_le _ rp.ne'
  have right : q < (s+1)*(r+1) := Int.lt_ediv_add_one_mul_self _ rp
  have hs : 7 ≤ s := (Int.le_ediv_iff_mul_le rp).mpr size
  have rel : 3*s^2 ≤ 4*(r+1) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos rp)
    linarith only [hi,pow_le_pow_left₀ (show 0 ≤ s*(r+1) by positivity) left 2]
  have range : 2*s+2 ≤ r := by nlinarith only [hs,rel,sq_nonneg (s-7)]
  exact ⟨by omega,by omega,range,by omega,largeGap (by omega) hr size lo hi left right⟩

theorem valid (hq : 17 ≤ q) :
    Valid q (cubicRoot q) (tangentChoice q (cubicRoot q)) := by
  rcases lt_or_ge q 280 with h|h
  · exact validSmall hq h
  obtain ⟨hr,lo,hi⟩ := cubicRoot_spec (show 1 ≤ q by omega)
  rw [tangentChoice,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact validLarge h hr lo hi

theorem boundary (hq : 17 ≤ q) :
    Upper (side q (cubicRoot q)) (bound q (cubicRoot q) q) := by
  obtain ⟨hs,hr,hc,small,hg⟩ := valid hq
  exact criterion (by omega) hs hr hc small hg

end Cubic

theorem Forces.mono {m n : ℤ} (f : Forces q m) (le : m ≤ n) : Forces q n := by
  let e := Fin.castLE (show m.toNat ≤ n.toNat by omega)
  intro c
  obtain ⟨i,k,j,l,ik,jl,a,b,d⟩ := f (fun x y => c (e x) (e y))
  exact ⟨e i,e k,e j,e l,fun h => ik (Fin.ext (congrArg (@Fin.val n.toNat) h)),
    fun h => jl (Fin.ext (congrArg (@Fin.val n.toNat) h)),a,b,d⟩

/-- Every q-colouring forces a rectangle at side q²+q+1−⌊(3q²/4)^(1/3)⌋. -/
theorem ramseyCubic (hq : 7 ≤ q) : Forces q (q^2+q+1-cubicRoot q) := by
  by_cases h : 17 ≤ q
  · have small := (Cubic.valid h).2.2.2.1
    change Forces q (side q (cubicRoot q))
    apply pigeonhole (by omega) (by unfold side; linarith [sq_nonneg q]) (Cubic.boundary h)
    unfold bound side
    linarith only [sq_nonneg (cubicRoot q-1),hq]
  obtain ⟨hr,lo,_⟩ := cubicRoot_spec (show 1 ≤ q by omega)
  by_cases h10 : 10 ≤ q
  · have lt : cubicRoot q < 6 := by
      by_contra! h6
      linarith only [lo,pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 6) h6 3,
        pow_le_pow_left₀ (by omega : 0 ≤ q) (by omega : q ≤ 16) 2]
    exact (ramsey10 h10).mono (by omega)
  · have lt : cubicRoot q < 5 := by
      by_contra! h5
      linarith only [lo,pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 5) h5 3,
        pow_le_pow_left₀ (by omega : 0 ≤ q) (by omega : q ≤ 9) 2]
    exact (ramsey7 hq).mono (by omega)

end ZarRamsey
