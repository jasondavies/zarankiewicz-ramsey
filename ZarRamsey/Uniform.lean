module

public import ZarRamsey.UniformCounts
public import ZarRamsey.Plane

@[expose] public section
noncomputable section
open Finset Function
namespace ZarRamsey

set_option maxHeartbeats 900000
variable {α β : Type} {M : α → β → ℤ} {A : Finset α} {B : Finset β}
  {q r : ℤ} {s : ℝ}

/-- The positive solution of r = s²+s+1 for r ≥ 2. -/
def orderOfSize (r : ℤ) : ℝ := (Real.sqrt (4*r-3)-1)/2

def recovery (r : ℤ) : ℤ := ⌊(r:ℝ)*(orderOfSize r+1)⌋

theorem orderOfSize_spec (hr : 10 ≤ r) :
    5/2 ≤ orderOfSize r ∧ (r:ℝ) = orderOfSize r^2+orderOfSize r+1 := by
  have h : (10:ℝ) ≤ r := by exact_mod_cast hr
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 4*r-3 by linarith)
  have pos := Real.sqrt_nonneg ((4:ℝ)*r-3)
  unfold orderOfSize
  constructor
  · nlinarith
  · linarith

theorem uniformParams (hs : 5/2 ≤ s) (hr : (r:ℝ) = s^2+s+1)
    (hq : s*(s+1)^2 ≤ q) :
    Uniform.Params q s r (side q r) (((q:ℝ)-s)*(q-s^2)) :=
  ⟨hs,hq,hr,by unfold side; push_cast; rfl,rfl⟩

theorem Uniform.identity (q : ℤ) (hr : (r:ℝ) = s^2+s+1) :
    (q:ℝ)*side q r+(q-s)*(q-s^2) = (bound q r 0 : ℝ)+r*(s+1) := by
  unfold side bound; push_cast; rw [hr]; ring

theorem realUpper (hs : 5/2 ≤ s) (hr : (r:ℝ) = s^2+s+1)
    (hq : s*(s+1)^2 ≤ q) (f : Free M)
    (na : (A.card : ℤ) = side q r) (nb : (B.card : ℤ) = side q r) :
    (mass M A B : ℝ) ≤ (bound q r 0 : ℝ)+r*(s+1) := by
  rw [← Uniform.identity q hr]
  by_contra! he
  exact he.ne (Uniform.equality f (uniformParams hs hr hq)
    (by exact_mod_cast na) (by exact_mod_cast nb) he.le).1.symm

/-- Transfer of the classical pair bound, with no plane existence assumption. -/
theorem uniformUpper (hr : 10 ≤ r) (hq : orderOfSize r*(orderOfSize r+1)^2 ≤ q) :
    Upper (side q r) (bound q r (recovery r)) := by
  intro α β M A B f na nb
  obtain ⟨hs,eq⟩ := orderOfSize_spec hr
  have h := realUpper hs eq hq f na nb
  have w : mass M A B - bound q r 0 ≤ recovery r := by
    apply Int.le_floor.mpr
    rw [Int.cast_sub]
    linarith only [h]
  unfold bound at *
  linarith

/-- Equality before rounding requires an integral subplane order. -/
theorem integralOrder (hs : 5/2 ≤ s) (hr : (r:ℝ) = s^2+s+1)
    (hq : s*(s+1)^2 ≤ q) (f : Free M)
    (na : (A.card : ℤ) = side q r) (nb : (B.card : ℤ) = side q r)
    (total : (mass M A B : ℝ) = (bound q r 0 : ℝ)+r*(s+1)) :
    ∃ t : ℤ, (t:ℝ) = s := by
  have g := uniformParams hs hr hq
  rw [←Uniform.identity q hr] at total
  obtain ⟨hc,_,low⟩ := Uniform.blocks f g (by exact_mod_cast na) (by exact_mod_cast nb) total.ge
  have h : ((heavy M A B q).card : ℝ)+(light M A B q).card = side q r := by
    exact_mod_cast (splitCard M A B q).trans na
  have lt : 0 < ((light M A B q).card : ℝ) := by
    rw [hc,g.hn] at h
    have rp := g.basic.2.2.2.1
    have qp : s < q := by linarith [g.basic.2.2.2.2.1,sq_nonneg s]
    rw [hr] at h rp
    linarith only [h,mul_pos (sub_pos.mpr qp) (show 0 < s^2+s+1 by linarith)]
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (light M A B q).card by exact_mod_cast lt)
  refine ⟨r-1-q+deg M (heavy (swap M) B A q) i,?_⟩
  push_cast
  linarith only [hr,(low i hi).2]

/-- Lowered threshold for the subplane deletion family. -/
theorem uniformSubplane {t : ℤ} (ht : 3 ≤ t) (hq : t*(t+1)^2 ≤ q) :
    Upper (side q (planeSize t)) (subBound q t) := by
  intro α β M A B f na nb
  have a : (3:ℝ) ≤ t := by exact_mod_cast ht
  have b : ((planeSize t):ℝ) = (t:ℝ)^2+t+1 := by unfold planeSize; push_cast; rfl
  have e := realUpper (by linarith : 5/2 ≤ (t:ℝ)) b (by exact_mod_cast hq) f na nb
  have eq : (subBound q t : ℝ) = (bound q (planeSize t) 0 : ℝ)+(planeSize t:ℝ)*(t+1) := by
    unfold subBound bound; push_cast; ring
  rw [←eq] at e
  exact_mod_cast e

theorem uniformSubplaneExact {t : ℤ} {P : Finset α} {T : Finset β}
    (ht : 3 ≤ t) (hq : t*(t+1)^2 ≤ q) (g : Plane q M A B) (small : Plane t M P T)
    (hp : P ⊆ A) (ht' : T ⊆ B) : Exact (side q (planeSize t)) (subBound q t) := by
  refine ⟨uniformSubplane ht hq,g.lower hp ht' small.rows small.cols ?_⟩
  unfold mass
  rw [sum_congr rfl small.row,sum_const,nsmul_eq_mul,small.rows]

end ZarRamsey
