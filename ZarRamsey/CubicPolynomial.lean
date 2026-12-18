module

public import ZarRamsey.Discriminant

@[expose] public section

/-! The large-order calculation uses x = q/(r+1) and z = x − ⌊x⌋.
We separate the polynomial into multiples of 1, z, z−z², z−z³ and z−z⁴. -/
namespace ZarRamsey.Cubic

private def P₀ (x r : ℚ) :=
  4*r^4 + r^3*(4*x-32) + r^2*(-2*x^4+2*x^3+40*x^2+48*x+76)
    - r*(x^5+22*x^4+85*x^3+40*x^2+12*x+48) - x^5-20*x^4-95*x^3-128*x^2-64*x
private def P₁ (x r : ℚ) :=
  r^3*(4*x+12) - r^2*(32*x^2+24*x+40) + r*(4*x^4+48*x^3+60*x^2-20*x+4)
    + 4*x^4+48*x^3+116*x^2+80*x+24
private def P₂ (x r : ℚ) :=
  4*r^3*x-r^2*(6*x^2+24*x+4)+r*(6*x^3+42*x^2+21*x-24)+6*x^3+48*x^2+73*x+28
private def P₃ (x r : ℚ) :=
  4*r^2*x+r*(-4*x^2-10*x+4)-4*x^2-14*x-4

set_option maxHeartbeats 2200000 in
private theorem coefficients {x r : ℚ} (hx : 7 ≤ x) (hr : 3*x^2 ≤ 4*(r+1)) :
    0 < P₀ x r ∧ 0 < P₁ x r ∧ 0 < P₂ x r ∧ 0 < P₃ x r := by
  obtain ⟨t,ht,ex⟩ : ∃ t : ℚ, 0 ≤ t ∧ x = 7+t := ⟨x-7,by linarith,by ring⟩
  obtain ⟨u,hu,er⟩ : ∃ u : ℚ, 0 ≤ u ∧ r = (3*x^2+u-4)/4 :=
    ⟨4*(r+1)-3*x^2,by linarith,by ring⟩
  rw [er,ex]
  unfold P₀ P₁ P₂ P₃
  refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

private def poly (q r s : ℚ) :=
  let n := q^2+q+1-r
  let a := q^2+(2-r)*q+2-2*r
  let L := q+1-r+s
  let B := 2*L*(q+1)*a-n*L*(L+1)+s*(s+1)*a-a*(a-1)
  4*(r-s-4)*B-q*(-q+2*r+s^2+5*s)^2

set_option maxHeartbeats 1800000 in
private theorem identity (x r z : ℚ) :
    let q := (r+1)*x
    poly q r (x-z) - q*(3*q^2-4*r^3) =
      P₀ x r + z*P₁ x r + (z-z^2)*P₂ x r + (z-z^3)*P₃ x r + (z-z^4)*q := by
  unfold poly P₀ P₁ P₂ P₃
  ring

private theorem poly_pos {q r s x : ℚ} (hx : 7 ≤ x) (eq : q = (r+1)*x)
    (hq : 0 < q) (lo : 4*r^3 ≤ 3*q^2) (hi : 3*q^2 < 4*(r+1)^3)
    (left : s ≤ x) (right : x < s+1) : 0 < poly q r s := by
  have rp : 0 < r+1 := pos_of_mul_pos_left (eq ▸ hq : 0 < (r+1)*x) (by linarith)
  have hr : 3*x^2 ≤ 4*(r+1) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos rp)
    rw [eq] at hi; linarith only [hi]
  obtain ⟨a,b,c,d⟩ := coefficients hx hr
  let z := x-s
  have hz : 0 ≤ z := sub_nonneg.mpr left
  have hz1 : z ≤ 1 := by unfold z; linarith
  have pos (i : ℕ) : 0 ≤ z-z^(i+1) := by
    rw [pow_succ]
    exact sub_nonneg.mpr (mul_le_of_le_one_left hz (pow_le_one₀ hz hz1))
  have id := identity x r z
  dsimp only at id
  rw [←eq,show x-z = s by unfold z; ring] at id
  have aux : 0 < poly q r s - q*(3*q^2-4*r^3) := by
    rw [id]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg a (mul_nonneg hz b.le))
        (mul_nonneg (pos 1) c.le)) (mul_nonneg (pos 2) d.le)) (mul_nonneg (pos 3) hq.le)
  exact lt_of_le_of_lt (mul_nonneg hq.le (sub_nonneg.mpr lo)) (sub_pos.mp aux)

theorem largeGap {q r s : ℤ} (hq : 0 < q) (hr : 0 ≤ r) (size : 7*(r+1) ≤ q)
    (lo : 4*r^3 ≤ 3*q^2) (hi : 3*q^2 < 4*(r+1)^3)
    (left : s*(r+1) ≤ q) (right : q < (s+1)*(r+1)) : 0 < gap q r s := by
  have rp : 0 < (r:ℚ)+1 := by positivity
  let x := (q:ℚ)/(r+1)
  have hx : 7 ≤ x := (le_div_iff₀ rp).mpr (by exact_mod_cast size)
  have p : 0 < poly (q:ℚ) r s := poly_pos hx (by unfold x; rw [mul_div_cancel₀ _ rp.ne'])
    (by exact_mod_cast hq) (by exact_mod_cast lo) (by exact_mod_cast hi)
    ((le_div_iff₀ rp).mpr (by exact_mod_cast left)) ((div_lt_iff₀ rp).mpr (by exact_mod_cast right))
  have eq : (gap q r s : ℚ) = poly q r s := by
    unfold gap base side excess linear poly; push_cast; rfl
  rw [←eq] at p; exact_mod_cast p

end ZarRamsey.Cubic
