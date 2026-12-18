module

public import ZarRamsey.Families

@[expose] public section

namespace ZarRamsey
variable {q r n a e h k H X : ℤ}

theorem sixLarge (hq : 5 ≤ q) : Upper (side q 6) (bound q 6 16) := by
  let a := (q-2)*(q-3)
  have ha : 0 < a := mul_pos (by omega) (by omega)
  have id : bound q 6 16 = q*side q 6 + a - 1 := by unfold bound side a; ring
  rw [id]
  apply upperOf (q := q) (r := 6) (by omega) rfl ha
  intro e h k H X g
  have low := g.small (s := 1) (L := q-4) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by ring) (by unfold base a; linarith) (by unfold slope a; linarith)
  have hi := g.cutoff (j := q-3) (by omega) (by omega)
    (by unfold a; linarith only [mul_pos (show 0 < q-2 by omega) (show 0 < q-4 by omega)])
  by_cases h1 : h-a ≤ q-3
  · have t := g.tangents (b := q-5) (L := q-3) (by omega) (by omega) (by omega)
    have p := mul_pos (show 0 < h-a by omega) (show 0 < 2*q-7-(h-a) by omega)
    unfold a at t p
    linarith only [t,p]
  · have t := g.tangents (b := q-4) (L := q-3) (by omega) (by omega) (by omega)
    have p := mul_nonneg (show 0 ≤ h-a-(q-2) by omega) (show 0 ≤ 2*q-5-(h-a) by omega)
    have p' := mul_nonneg (show 0 ≤ h-a-(q-2) by omega) (show 0 ≤ q-4 by omega)
    unfold a at t p p' ha
    linarith only [t,p,p',ha]

theorem seven (hq : 4 ≤ q) : Upper (side q 7) (bound q 7 21) := by
  let a := (q-3)^2
  have ha : 0 < a := sq_pos_of_ne_zero (by omega)
  have id : bound q 7 21 = q*side q 7 + a - 1 := by unfold bound side a; ring
  rw [id]
  apply upperOf (q := q) (r := 7) (by omega) rfl ha
  intro e h k H X g
  have low := g.small (s := 2) (L := q-4) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by ring) (by unfold base a; linarith) (by unfold slope a; linarith)
  have hi := g.cutoff (j := q-3) (by omega) (by omega) (by unfold a; linarith)
  rcases lt_trichotomy (h-a) (q-3) with h1|h1|h1
  · have t := g.tangents (b := q-6) (L := q-4) (by omega) (by omega) (by omega)
    have p := mul_nonneg (show 0 ≤ h-a-1 by omega) (show 0 ≤ q-4-(h-a) by omega)
    have w := sq_nonneg (h-a-1)
    unfold a at t p w
    -- Express the quadratic in distances to the left and right endpoints.
    have l := show 0 ≤ h-a-1 by omega
    have d := show 0 ≤ q-4-(h-a) by omega
    unfold a at l d
    linarith only [t,p,w,l,d]
  · have t := g.tangents (b := q-5) (L := q-4) (by omega) (by omega) (by omega)
    by_cases e4 : q = 4
    · subst q; unfold a at *
      linarith only [g.overlap,g.nonneg,g.order,h1]
    have he : h = a+(q-3) := by omega
    rw [he] at t
    unfold a at t
    linarith only [t,mul_pos (show 0 < q-3 by omega) (show 0 < q-4 by omega)]
  · have t := g.tangents (b := q-5) (L := q-3) (by omega) (by omega) (by omega)
    have p := mul_nonneg (show 0 ≤ h-a-(q-2) by omega) (show 0 ≤ 2*q-5-(h-a) by omega)
    have p' := mul_nonneg (show 0 ≤ h-a-(q-2) by omega) (show 0 ≤ q-2 by omega)
    unfold a at t p p'
    linarith only [t,p,p',sq_nonneg (2*q-7)]

theorem upper8 (hq : 20 ≤ q) : Upper (side q 8) (bound q 8 25) := by
  let a := side q 8-8*(q+1)+26
  have id : bound q 8 25 = q*side q 8 + a - 1 := by unfold bound a side; ring
  rw [id]
  exact transfer (q := q) (r := 8) (a := a) (s := 2) (L := q+3-8) (by omega) (by decide)
    (by unfold a side; nlinarith) (by decide) (by omega) (by omega) (by ring)
    (by unfold base a side; linarith) (by unfold slope a side; linarith)
    (by unfold slope a side; linarith)

theorem upper9 (hq : 26 ≤ q) : Upper (side q 9) (bound q 9 29) := by
  let a := side q 9-9*(q+1)+30
  have id : bound q 9 29 = q*side q 9 + a - 1 := by unfold bound a side; ring
  rw [id]
  exact transfer (q := q) (r := 9) (a := a) (s := 2) (L := q+3-9) (by omega) (by decide)
    (by unfold a side; nlinarith) (by decide) (by omega) (by omega) (by ring)
    (by unfold base a side; linarith) (by unfold slope a side; linarith)
    (by unfold slope a side; linarith)

theorem upper10 (hq : 34 ≤ q) : Upper (side q 10) (bound q 10 34) := by
  let a := side q 10-10*(q+1)+35
  have id : bound q 10 34 = q*side q 10 + a - 1 := by unfold bound a side; ring
  rw [id]
  exact transfer (q := q) (r := 10) (a := a) (s := 2) (L := q+3-10) (by omega) (by decide)
    (by unfold a side; nlinarith) (by decide) (by omega) (by omega) (by ring)
    (by unfold base a side; linarith) (by unfold slope a side; linarith)
    (by unfold slope a side; linarith)

theorem upper11 (hq : 44 ≤ q) : Upper (side q 11) (bound q 11 40) := by
  let a := side q 11-11*(q+1)+41
  have id : bound q 11 40 = q*side q 11 + a - 1 := by unfold bound a side; ring
  rw [id]
  exact transfer (q := q) (r := 11) (a := a) (s := 2) (L := q+3-11) (by omega) (by decide)
    (by unfold a side; nlinarith) (by decide) (by omega) (by omega) (by ring)
    (by unfold base a side; linarith) (by unfold slope a side; linarith)
    (by unfold slope a side; linarith)

theorem upper12 (hq : 52 ≤ q) : Upper (side q 12) (bound q 12 45) := by
  let a := side q 12-12*(q+1)+46
  have id : bound q 12 45 = q*side q 12 + a - 1 := by unfold bound a side; ring
  rw [id]
  exact transfer (q := q) (r := 12) (a := a) (s := 2) (L := q+3-12) (by omega) (by decide)
    (by unfold a side; nlinarith) (by decide) (by omega) (by omega) (by ring)
    (by unfold base a side; linarith) (by unfold slope a side; linarith)
    (by unfold slope a side; linarith)

end ZarRamsey
