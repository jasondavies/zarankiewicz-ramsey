module

public import ZarRamsey.Families

@[expose] public section

/-! A version of the first-crossing argument which retains the quadratic
term and imposes no sign condition on the linear coefficient. -/
namespace ZarRamsey
variable {q r s n a e h k H X L : ℤ}

theorem Counts.quadratic (g : Counts q r n a e h k H X)
    (hq : 3 ≤ q) (ha : q ≤ a) (hs : 1 ≤ s) (hl : 0 < L) (hl' : 2*L ≤ 2*q-r)
    (el : L = q+1-r+s) (stop : D q s a (a+s*q) < 0) :
    ∃ x : ℤ, 0 < x ∧ x ≤ a+s*q ∧
      (base q n a s L + slope q a s L * (x-a))*x + ((q-1)^2-x)*(x-a)^2 ≤ 0 := by
  let m := min h (a+s*q)
  have mh : m ≤ h := min_le_left _ _
  have mb : m ≤ a+s*q := min_le_right _ _
  have h0 := g.pos
  by_cases hd : D q s a m < 0
  · obtain ⟨p,⟨pa,ph,pd,pd'⟩|ma⟩ := crossing (by omega) (by omega) hs hd
    · have p0 : 0 < p := by omega
      refine ⟨p,p0,ph.trans mb,?_⟩
      have v := mul_le_mul_of_nonneg_right (g.cut p L p0.le (ph.trans mh) hl.le) p0.le
      have z := mul_nonpos_of_nonpos_of_nonneg pd'.le (show 0 ≤ p+D q s a p by omega)
      linarith only [v,z,expand q n a s L p]
    · exfalso
      have mp : 0 < m := lt_min h0 (add_pos (by omega) (by positivity))
      unfold D at hd
      exact (not_lt.mpr (sub_nonneg.mpr
        ((mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ q-1) (by omega : m-a ≤ 0)).trans
          (mul_nonneg (by omega) mp.le)))) hd
  have eq : m = h := min_eq_left (by
    by_contra! ho
    exact hd (by rw [show m = a+s*q from min_eq_right ho.le]; exact stop))
  rw [eq] at hd mb
  refine ⟨h,h0,mb,?_⟩
  have c := g.cs L _ (le_of_not_gt hd) (g.residual hl' el)
  have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g.big hl.le) h0.le
  linarith only [c,z,expand q n a s L h]

namespace Cubic

def excess (q r : ℤ) := q^2+(2-r)*q+2-2*r
def linear (q r s : ℤ) := -q+2*r+s^2+5*s
def gap (q r s : ℤ) :=
  4*(r-s-4)*base q (side q r) (excess q r) s (q+1-r+s) - q*linear q r s^2

/-- The sign of the discriminant forces a positive quadratic on the whole line. -/
theorem positive {b c d u : ℤ} (hq : 0 < q) (hd : 0 < d)
    (hg : 0 < 4*d*b-q*c^2) : 0 < q*(b+c*u)+d*u^2 := by
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*d by omega)
  linarith only [sq_nonneg (q*c+2*d*u), mul_pos hq hg]

theorem criterion (hq : 3 ≤ q) (hs : 1 ≤ s) (hr : s+4 < r)
    (hc : 2*s+2 ≤ r) (small : 2*r ≤ q) (hg : 0 < gap q r s) :
    Upper (side q r) (bound q r q) := by
  let a := excess q r
  let L := q+1-r+s
  have ha : q ≤ a := by
    unfold a excess
    linarith only [mul_nonneg (show 0 ≤ q-r by omega) (show 0 ≤ q by omega),small]
  have id : bound q r q = q*side q r+a-1 := by unfold bound side a excess; ring
  rw [id]
  apply upperOf (q := q) (r := r) (by omega) rfl (by omega)
  intro e h k H X g
  have stop : D q s a (a+s*q) < 0 := by
    have neg : a-q*(q-1-s) < 0 := by
      unfold a excess
      linarith only [mul_pos (show 0 < r-s-3 by omega) (show 0 < q by omega),hr,hs]
    unfold D; linarith only [mul_neg_of_pos_of_neg (show 0 < s by omega) neg]
  obtain ⟨x,hx,xb,le⟩ := g.quadratic (L := L) hq ha hs (by unfold L; omega)
    (by unfold L; omega) rfl stop
  let d := r-s-4
  have hd : 0 < d := by unfold d; omega
  have lb : d*q ≤ (q-1)^2-x := by
    unfold d
    unfold a excess at xb
    linarith only [xb,hs,hr]
  have xq : x ≤ q^2 := by linarith only [lb,mul_pos hd (show 0 < q by omega),hq]
  have coeff : d*x ≤ q*((q-1)^2-x) := by
    linarith only [mul_le_mul_of_nonneg_left lb (show 0 ≤ q by omega),
      mul_le_mul_of_nonneg_left xq hd.le]
  have eC : slope q a s L = linear q r s := by unfold slope a excess L linear; ring
  rw [eC] at le
  have pos := positive (u := x-a) (b := base q (side q r) a s L)
    (c := linear q r s) (show 0 < q by omega) hd hg
  unfold side at pos
  linarith only [mul_pos pos hx, mul_le_mul_of_nonneg_left le (show 0 ≤ q by omega),
    mul_le_mul_of_nonneg_right coeff (sq_nonneg (x-a))]

end Cubic
end ZarRamsey
