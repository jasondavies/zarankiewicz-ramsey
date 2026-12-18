module

public import ZarRamsey.Transfer

@[expose] public section

namespace ZarRamsey
variable {q r n a e h k H X L s b : ℤ}

def side (q r : ℤ) := q^2+q+1-r
def bound (q r z : ℤ) := (q+1)*(q^2+q+1-2*r)+z
def threshold (s : ℤ) := 2*s^3+s^2-3*s-2
def planeSize (s : ℤ) := s^2+s+1
def subBound (q s : ℤ) := bound q (planeSize s) (planeSize s * (s+1))

theorem transfer (hq : 3 ≤ q) (hr : 4 ≤ r)
    (ha : 0 < a) (hs : 1 ≤ s) (hl : 0 < L) (hl' : 2*L ≤ 2*q-r)
    (el : L = q+1-r+s) (bs : 0 < base q (side q r) a s L)
    (cl : 0 ≤ slope q a s L) (cu : slope q a s L ≤ 2*L) :
    Upper (side q r) (q*side q r+a-1) := by
  apply upperOf (q := q) (r := r) (by omega) rfl (by omega)
  intro e h k H X g
  exact bs.ne' (g.rigid hq hr ha hs hl hl' el bs.le (Or.inl cl) cu).1

theorem threshold_large (hs : 2 ≤ s) : 2*s^2 ≤ threshold s := by
  unfold threshold
  linarith only [mul_nonneg (sq_nonneg (s-2)) (show 0 ≤ 2*s+7 by omega),hs]

theorem subparams (hs : 2 ≤ s) (hq : threshold s ≤ q) :
    let r := planeSize s
    let a := (q-s)*(q-s^2)
    let L := q-s^2
    3 ≤ q ∧ 4 ≤ r ∧ q ≤ a ∧ 0 < L ∧ 2*L ≤ 2*q-r ∧ L = q+1-r+s ∧
    base q (side q r) a s L = 0 ∧ 0 ≤ slope q a s L ∧ slope q a s L ≤ 2*L := by
  have ht := threshold_large hs
  have h2 := ht.trans hq
  have h3 : 2*s ≤ s^2 := by nlinarith
  have he : slope q ((q-s)*(q-s^2)) s (q-s^2) = q-threshold s := by
    unfold slope threshold; ring
  dsimp only [planeSize]
  rw [he]
  refine ⟨by omega,by omega,?_,by omega,by omega,by ring,?_,by omega,by omega⟩
  · linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ q-s by omega)
      (show 0 ≤ q-s^2 by omega),h2]
  · unfold base side; ring

/-- The subplane bound from the integer certificate at the original threshold. -/
theorem subplane_upper (hs : 2 ≤ s) (hq : threshold s ≤ q) :
    Upper (side q (planeSize s)) (subBound q s) := by
  intro α β M A B f na nb
  obtain ⟨h3,hr,ha,hl,hl',el,bz,cl,cu⟩ := subparams hs hq
  have id : subBound q s = q*side q (planeSize s)+(q-s)*(q-s^2) := by
    unfold subBound bound side planeSize; ring
  rw [id]
  by_contra! h
  obtain ⟨_,_,_,_,g⟩ := orient f (q := q) (r := planeSize s) (by omega) rfl
    (show 0 < (q-s)*(q-s^2) by omega) na nb h.le
  exact h.ne' (g.rigid h3 hr (by omega) (by omega) hl hl' el bz.ge (Or.inl cl) cu).2.2.2.1

theorem Counts.tangents (g : Counts q r n a e h k H X)
    (hb : b ≤ L) (hl : 0 ≤ L) (hs : b+L+1 ≤ 2*q-r) :
    let Y := (2*q-r)*h-(q-1)*a
    2*b*Y-h*b*(b+1)+2*L*((q+1)*h-Y)-(n-h)*L*(L+1) ≤ h*(h-1) := by
  dsimp only
  linarith only [g.lines b L,
    mul_le_mul_of_nonneg_left g.overlap (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left g.big hl,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hs))
      (sub_nonneg.mpr g.order)]

theorem Counts.small (g : Counts q r n a e h k H X)
    (hq : 3 ≤ q) (hr : 4 ≤ r) (hs : 1 ≤ s) (hl : 0 ≤ L) (hl' : 2*L ≤ 2*q-r)
    (el : L = q+1-r+s) (bs : 0 < base q n a s L) (cu : slope q a s L ≤ 2*L) :
    a < h := by
  by_contra! hh
  exact bs.not_ge (g.low (g.limit hq hr) hl hl' el hs hh cu (by omega))

theorem Counts.cutoff (g : Counts q r n a e h k H X) {j : ℤ} (hj : 0 ≤ j)
    (hm : 0 ≤ a+2*q-4)
    (ex : 0 < 2*j*(q+1)*(a+2*q-4)-n*j*(j+1)-(a+2*q-4)*(a+2*q-5)) :
    h-a ≤ 2*q-5 := by
  by_contra! hh
  linarith only [g.cut _ j hm (by omega) hj, ex]

set_option maxHeartbeats 1000000

theorem four (hq : 2 ≤ q) : Upper (side q 4) (bound q 4 9) := by
  let a := q^2-3*q+3
  have ha : 0 < a := by unfold a; nlinarith
  have id : bound q 4 9 = q*side q 4 + a - 1 := by unfold bound side a; ring
  rw [id]
  apply upperOf (q := q) (r := 4) (by omega) rfl ha
  intro e h k H X g
  by_cases h2 : q = 2
  · subst q; unfold a at g; linarith only [g.overlap,g.nonneg]
  have h3 : 3 ≤ q := by omega
  have low := g.small (s := 1) (L := q-2) h3 (by decide) (by decide)
    (by omega) (by omega) (by ring) (by unfold base a; linarith) (by unfold slope a; linarith)
  have hi := g.cutoff (j := q-2) (by omega) (by omega)
    (by unfold a; linarith only [sq_pos_of_ne_zero (show q-2 ≠ 0 by omega)])
  have t := g.tangents (b := q-3) (L := q-2) (by omega) (by omega) (by omega)
  have p := mul_nonneg (show 0 ≤ h-a by omega) (show 0 ≤ 2*q-5-(h-a) by omega)
  unfold a at t
  unfold a at p
  linarith only [t,p,h3]

theorem five (hq : 2 ≤ q) : Upper (side q 5) (bound q 5 12) := by
  by_cases h2 : q = 2
  · subst q
    intro α β M A B f na nb
    have p := (tangent B (deg (Function.swap M) A) 1).trans (f.cross B (Finset.Subset.refl A))
    rw [na,nb] at p
    rw [turn]
    unfold mass bound
    unfold side at p
    linarith
  have h3 : 3 ≤ q := by omega
  let a := (q-2)^2
  have ha : 0 < a := sq_pos_of_ne_zero (by omega)
  have id : bound q 5 12 = q*side q 5 + a - 1 := by unfold bound side a; ring
  rw [id]
  apply upperOf (q := q) (r := 5) (by omega) rfl ha
  intro e h k H X g
  have low := g.small (s := 1) (L := q-3) h3 (by decide) (by decide)
    (by omega) (by omega) (by ring) (by unfold base a; linarith) (by unfold slope a; linarith)
  have hi := g.cutoff (j := q-2) (by omega) (by omega)
    (by unfold a; linarith only [sq_pos_of_ne_zero (show q-2 ≠ 0 by omega)])
  have t := g.tangents (b := q-4) (L := q-2) (by omega) (by omega) (by omega)
  have p := mul_nonneg (show 0 ≤ h-a-1 by omega) (show 0 ≤ 2*q-2-(h-a) by omega)
  unfold a at t
  unfold a at p
  linarith only [t,p]

end ZarRamsey
