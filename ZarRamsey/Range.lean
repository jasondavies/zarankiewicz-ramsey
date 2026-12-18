module

public import ZarRamsey.Families
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! The real parameter s need not be integral. We scale both displacements
by q, so a heavy count h has the form a + q*u. -/
noncomputable section
namespace ZarRamsey.Uniform

set_option maxHeartbeats 900000

structure Params (q s r n a : ℝ) : Prop where
  hs : 5/2 ≤ s
  hq : s*(s+1)^2 ≤ q
  hr : r = s^2+s+1
  hn : n = q^2+q+1-r
  ha : a = (q-s)*(q-s^2)

structure Axis (q a h u P D E I J : ℝ) : Prop where
  count : h = a+q*u
  pos : 0 ≤ h
  excess : 0 ≤ P
  defpos : 0 ≤ D
  cost : D ≤ E
  light : 0 ≤ I
  heavy : 0 ≤ J

def Gap (q r a h k X : ℝ) := (2*q-r)*(h+k)-2*(q-1)*a-2*X

def pair (q s r n h k X u P : ℝ) :=
  (2*(q-s^2+u)-1)*((q+1)*h+P)-n*(q-s^2+u)^2-h*(h-1)-
  2*s*X+(2*s*(q+1-r+u)+s^2)*k

/-- Statistics from heavy rows, including the residuals on both sides.
D,E,J,I refer to rows and D',E',J',I' to columns. -/
structure Count (q s r n a e X h k u v P D E J I D' E' J' I' : ℝ) : Prop extends
    Axis q a h u P D E I J where
  total : e = q*n+h+P-D
  cross : (q-1)*((q+1)*h+P)+X-q*D'+E' ≤ (n-1)*h
  cs : ((q+1)*h+P)^2-n*((q+1)*h+P) ≤ n*h*(h-1)
  pairs : pair q s r n h k X u P + J' + I' ≤ 0
  charge : u ≤ s → h*(2*(s-1)*(s^2-u)*v-(s-1)^2*v^2) +
    2*(s-1)*(s^2-u-(s-1)*v)*(X-h*(q+1-r+v)) ≤
    q*(J+I'+2*(s-1)*E')

variable {q s r n a e X h k u v P Q D E I J D' E' I' J' : ℝ}

theorem Params.basic (g : Params q s r n a) :
    0 < s ∧ s^3 ≤ q ∧ 1 < q ∧ 2 ≤ r ∧ r < q ∧ 0 < n ∧ s*r ≤ q := by
  obtain ⟨hs,hq,rfl,rfl,rfl⟩ := g
  have sp : 0 < s := by linarith
  have sq : s < s^2 := by nlinarith
  have c := pow_pos sp 3
  refine ⟨sp,by linarith,by linarith,by linarith,by linarith,?_,by linarith⟩
  linarith [sq_nonneg q]

theorem Count.top (g : Params q s r n a)
    (c : Count q s r n a e X h k u v P D E J I D' E' J' I') :
    (q+r)*h ≤ n*q := by
  obtain ⟨_,_,hq,_,hr,hn,_⟩ := g.basic
  have hq' : 0 < q := by linarith
  by_contra! bad
  have hp : 0 < h := lt_of_not_ge fun t => by
    have := g.basic.2.2.2.1
    linarith only [bad,mul_pos hn hq',mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ q+r by linarith) t]
  have b : n < 2*(q+1)*h := by
    apply lt_of_mul_lt_mul_left _ hq'.le
    linarith only [bad,mul_pos (show 0 < 2*q*(q+1)-(q+r) by nlinarith) hp]
  have w := mul_nonneg (sub_nonneg.mpr b.le) c.excess
  have z := mul_lt_mul_of_pos_left bad hp
  have cs := c.cs
  rw [g.hn] at cs w z
  linarith only [cs,w,z,sq_nonneg P]

theorem Params.delta (g : Params q s r n a) :
    n*q-(q+r)*a = s^2*r*(q-s) := by
  rw [g.hn,g.ha,g.hr]; ring

theorem Params.bounds (g : Params q s r n a) :
    5*n ≤ 7*a ∧ (s+1)*(n-a) ≤ n ∧
    (s+2)*q*(n*q-(q+r)*a) ≤ s^2*n*(q+r) := by
  obtain ⟨hs,hq,rfl,rfl,rfl⟩ := g
  have qs : 0 < q-s := by nlinarith [pow_pos (show 0 < s by linarith) 3]
  have hp : 0 < s := by linarith
  have hq' : 0 < q := by linarith
  have rel := mul_nonneg qs.le (sub_nonneg.mpr hq)
  have rel' := mul_nonneg (show 0 ≤ s-5/2 by linarith)
    (mul_nonneg qs.le (show 0 ≤ s^2+s+1 by positivity))
  refine ⟨by linarith only [rel,rel'],by linarith only [rel],?_⟩
  have w := mul_nonneg (mul_nonneg (sq_nonneg s) qs.le)
    (show 0 ≤ q*(q-s*(s+1)^2)+(s^2+s+1)*(s+1) from
      add_nonneg (mul_nonneg hq'.le (sub_nonneg.mpr hq)) (by positivity))
  linarith only [w]

theorem Params.lower (g : Params q s r n a)
    (hk : 2*(q-1)*a ≤ (2*q-r)*(h+k)) (top : (q+r)*k ≤ n*q) : n ≤ q*h := by
  obtain ⟨sp,_,hq,hr,_,hn,_⟩ := g.basic
  obtain ⟨a5,_,diff⟩ := g.bounds
  have hs := g.hs
  have poly : 14*(s+2) ≤ 5*(r-2)*(s+2)-14*s^2 := by
    rw [g.hr]
    linarith only [hs,sq_nonneg (s-5/2),pow_nonneg (show 0 ≤ s-5/2 by linarith) 3]
  have b : (s+2)*q*(k-a) ≤ s^2*n := by
    apply le_of_mul_le_mul_right _ (show 0 < q+r by linarith)
    linarith only [diff,mul_le_mul_of_nonneg_left top (show 0 ≤ (s+2)*q by positivity)]
  have p : 0 ≤ (r-2)*a := mul_nonneg (by linarith) (by linarith)
  have t : 0 ≤ h+k-a := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*q-r by linarith [g.basic.2.2.2.2.1])
    linarith only [hk,p]
  apply le_of_mul_le_mul_left _ (show 0 < s+2 by positivity)
  linarith only [b,mul_le_mul_of_nonneg_right poly hn.le,
    mul_le_mul_of_nonneg_left a5 (mul_nonneg (show 0 ≤ r-2 by linarith)
      (show 0 ≤ s+2 by positivity)),
    mul_nonneg (show 0 ≤ (s+2)*r by positivity) t,
    mul_le_mul_of_nonneg_left hk (show 0 ≤ s+2 by positivity)]

theorem Count.range (g : Params q s r n a)
    (c : Count q s r n a e X h k u v P D E J I D' E' J' I')
    (lo : n ≤ q*h) (marks : q*n+a ≤ e) :
    -2*s ≤ u ∧ u ≤ s ∧ h ≤ q^2 := by
  obtain ⟨sp,_,hq,hr,_,hn,sr⟩ := g.basic
  have hs := g.hs
  have qp : 0 < q := by linarith
  have hp : 0 < h := pos_of_mul_pos_right (hn.trans_le lo) qp.le
  have top : u ≤ s := by
    apply le_of_mul_le_mul_left _ (show 0 < (q+r)*q by positivity)
    have t := c.top g
    rw [c.count] at t
    linarith only [t,g.delta,mul_le_mul_of_nonneg_right sr (mul_nonneg sp.le qp.le),
      show 0 ≤ s^3*r by positivity,show 0 ≤ s*q*r by positivity]
  refine ⟨?_,top,?_⟩
  · by_contra! bad
    have ah : 2*s*q < a-h := by linarith only [c.count,mul_lt_mul_of_pos_left bad qp]
    have ap : 0 < a-h := by linarith [show 0 < 2*s*q by positivity]
    have pa : a-h ≤ P := by linarith only [c.total,marks,c.defpos]
    have bound : ((q+1-r)*h-(n-a))*(a-h) ≤ h*(n*q-(q+r)*a) := by
      have cs := c.cs
      have w := mul_nonneg (sub_nonneg.mpr pa)
        (show 0 ≤ 2*(q+1)*h+P+(a-h)-n by linarith only [hp,hn,lo,ap,pa])
      rw [g.hn] at w cs ⊢
      linarith only [w,cs]
    rw [g.delta] at bound
    have factor : (s-1)*q*h ≤ (s+1)*((q+1-r)*h-(n-a)) := by
      have z : (s+1)*(r-1) ≤ q := by rw [g.hr]; linarith only [g.hq]
      linarith only [g.bounds.2.1,lo,mul_le_mul_of_nonneg_right z hp.le]
    have z : s*r*(s+1) ≤ 2*(s-1)*q := by
      have w : r ≤ 2*(s^2-1) := by rw [g.hr]; nlinarith
      linarith only [mul_le_mul_of_nonneg_left w (show 0 ≤ s*(s+1) by positivity),
        mul_le_mul_of_nonneg_left g.hq (show 0 ≤ s-1 by linarith)]
    linarith only [mul_le_mul_of_nonneg_right factor ap.le,
      mul_lt_mul_of_pos_left ah (show 0 < (s-1)*q*h from mul_pos (mul_pos (by linarith) qp) hp),
      mul_le_mul_of_nonneg_left bound (show 0 ≤ s+1 by positivity),
      mul_le_mul_of_nonneg_right z (show 0 ≤ s*q*h by positivity),
      show 0 ≤ (s+1)*h*s^3*r by positivity]
  · rw [c.count,g.ha]
    linarith only [mul_le_mul_of_nonneg_left top qp.le,
      mul_nonneg (sq_nonneg s) (show 0 ≤ q-s by linarith [g.hr,g.basic.2.2.2.2.1,sq_nonneg s])]

end ZarRamsey.Uniform
