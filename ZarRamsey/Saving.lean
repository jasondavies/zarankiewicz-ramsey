module

public import ZarRamsey.Uniform
public import ZarRamsey.Cubic

@[expose] public section
open Finset
namespace ZarRamsey
set_option maxHeartbeats 900000
variable {q d : ℤ}

/-- Largest nonnegative d with d³ + qd < q², for positive q. -/
def saving (q : ℤ) : ℤ :=
  Nat.findGreatest (fun i : ℕ => i^3+q.toNat*i < q.toNat^2) q.toNat

theorem saving_spec (hp : 0 < q) :
    0 ≤ saving q ∧ saving q ^ 3 + q*saving q < q^2 ∧
    q^2 ≤ (saving q + 1)^3+q*(saving q+1) := by
  let p (i : ℕ) := i^3+q.toNat*i < q.toNat^2
  let r := Nat.findGreatest p q.toNat
  have hn : 0 < q.toNat := by omega
  have lo : p r := Nat.findGreatest_spec (Nat.zero_le _) (by simp [p,hn])
  have less : r < q.toNat := by
    have le : r ≤ q.toNat := Nat.findGreatest_le _
    by_contra! h
    rw [show r = q.toNat by omega] at lo
    unfold p at lo
    linarith [pow_pos hn 3]
  have hi : ¬ p (r+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self _) less
  unfold p at lo hi
  rw [← show (q.toNat : ℤ) = q by omega]
  simp only [Int.toNat_natCast,saving]
  exact ⟨Int.natCast_nonneg _,by exact_mod_cast lo,by exact_mod_cast le_of_not_gt hi⟩

theorem saving_max (hp : 0 < q) (gap : d^3+q*d < q^2) : d ≤ saving q := by
  obtain ⟨h,_,hi⟩ := saving_spec hp
  by_contra! bad
  have le : saving q+1 ≤ d := by omega
  linarith only [gap,hi,pow_le_pow_left₀ (by omega) le 3,mul_le_mul_of_nonneg_left le hp.le]

theorem largeSaving (hp : 0 < q) (hd : 9 ≤ d) (gap : d^3+q*d < q^2) :
    Forces q (q^2+q-d) := by
  let s := orderOfSize (d+1)
  obtain ⟨hs,hr⟩ := orderOfSize_spec (r := d+1) (by omega)
  change 5/2 ≤ s at hs
  change ((d+1:ℤ):ℝ) = s^2+s+1 at hr
  push_cast at hr
  have sp : 0 < s := by linarith
  have qp : (0:ℝ) < q := by exact_mod_cast hp
  have cond : s*(s+1)^2 < q := by
    have t : (d:ℝ)^3+q*d < (q:ℝ)^2 := by exact_mod_cast gap
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (q:ℝ)+s^2*(s+1) by positivity)
    rw [show (d:ℝ) = s^2+s by linarith] at t
    linarith only [t]
  have eq : q^2+q-d = side q (d+1) := by unfold side; ring
  rw [eq]
  have ng := (uniformParams (q := q) (r := d+1) hs (by push_cast; exact hr) cond.le).basic
  apply pigeonhole hp.le (by exact_mod_cast ng.2.2.2.2.2.1.le)
    (uniformUpper (r := d+1) (by omega) cond.le)
  have top : (recovery (d+1) : ℝ) ≤ ((d:ℝ)+1)*(s+1) := by
    rw [←Int.cast_one (R := ℝ),←Int.cast_add,Int.cast_one]
    exact Int.floor_le _
  have pos : s < q := by linarith only [cond,pow_pos sp 3,sq_nonneg s]
  have h : (q:ℝ)*bound q (d+1) (recovery (d+1)) < (side q (d+1):ℝ)^2 := by
    have w := mul_le_mul_of_nonneg_left top qp.le
    unfold bound side
    push_cast
    rw [show (d:ℝ) = s^2+s by linarith] at w ⊢
    linarith only [w,mul_pos (sub_pos.mpr pos) (sub_pos.mpr cond)]
  exact_mod_cast h

theorem smallSaving (hq : 7 ≤ q) (hd : 0 ≤ d) (le : d ≤ 8)
    (gap : d^3+q*d < q^2) : Forces q (q^2+q-d) := by
  by_cases h : d ≤ 3
  · exact (ramsey7 hq).mono (by omega)
  have l : 4 ≤ d := by omega
  interval_cases d
  · exact ramsey10 (by nlinarith)
  · exact ramsey14 (by nlinarith)
  · exact ramsey19 (by nlinarith)
  · exact ramsey22 (by nlinarith)
  · exact ramsey26 (by nlinarith)

theorem ramseySaving (hq : 7 ≤ q) : Forces q (q^2+q-saving q) := by
  have hp : 0 < q := by omega
  obtain ⟨lo,gap,_⟩ := saving_spec hp
  by_cases h : 9 ≤ saving q
  · exact largeSaving hp h gap
  exact smallSaving hq lo (by omega) gap

theorem savingFloor (hq : 7 ≤ q) {x : ℝ} (hx : 1 ≤ x) (eq : x^3 = q) :
    ⌊x^2-x/3⌋ ≤ saving q := by
  have hp : 0 < q := by omega
  have qr : (0:ℝ) < q := by exact_mod_cast hp
  let y := x^2-x/3
  have py : 0 ≤ y := by unfold y; nlinarith
  have ly : (0:ℝ) ≤ (⌊y⌋:ℝ) := by exact_mod_cast Int.floor_nonneg.mpr py
  have t : y^3+q*y < (q:ℝ)^2 := by
    rw [←eq] at qr ⊢
    unfold y
    linarith only [qr]
  have h := lt_of_le_of_lt (add_le_add (pow_le_pow_left₀ ly (Int.floor_le y) 3)
    (mul_le_mul_of_nonneg_left (Int.floor_le y) qr.le)) t
  apply saving_max hp
  exact_mod_cast h

theorem ramseyFloor (hq : 7 ≤ q) :
    ∃ x : ℝ, 1 ≤ x ∧ x^3 = q ∧ Forces q (q^2+q-⌊x^2-x/3⌋) := by
  have qp : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have cube : (q:ℝ) ≤ (q:ℝ)^3 := by
    linarith [pow_le_pow_right₀ qp (by decide : 1 ≤ 3)]
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc qp
    (f := fun t : ℝ => t^3) (continuous_id.pow 3).continuousOn
    (show (q:ℝ) ∈ Set.Icc ((1:ℝ)^3) ((q:ℝ)^3) from ⟨by simpa, cube⟩)
  exact ⟨x,hx.1,eq,(ramseySaving hq).mono (sub_le_sub_left (savingFloor hq hx.1 eq) _)⟩

/-- At a cube the floor in the Ramsey bound is exactly the largest saving
permitted by the cubic inequality. -/
theorem savingCube {s : ℤ} (hs : 2 ≤ s) : saving (s^3) = s^2-(s+2)/3 := by
  let q := s^3
  let u := 3*s^2-s
  have hp : 0 < q := pow_pos (by omega) 3
  have pos : 0 ≤ u := by unfold u; nlinarith
  have step : u^3+9*q*u = 27*q^2-q := by unfold u q; ring
  have d : 0 ≤ s^2-(s+2)/3 := by omega
  apply le_antisymm
  · by_contra! large
    have lo : u+1 ≤ 3*saving q := by unfold q u; omega
    linarith only [(saving_spec hp).2.1,step,hp,mul_le_mul_of_nonneg_left lo hp.le,
      pow_le_pow_left₀ pos (show u ≤ 3*saving q by omega) 3]
  · apply saving_max hp
    have hi : 3*(s^2-(s+2)/3) ≤ u := by unfold u; omega
    linarith only [step,hp,mul_le_mul_of_nonneg_left hi hp.le,
      pow_le_pow_left₀ (show 0 ≤ 3*(s^2-(s+2)/3) by omega) hi 3]

end ZarRamsey
