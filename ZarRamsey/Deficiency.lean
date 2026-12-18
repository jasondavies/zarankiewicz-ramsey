module

public import ZarRamsey.UniformAlgebra

@[expose] public section
noncomputable section
open Finset Function
namespace ZarRamsey.Uniform

set_option maxHeartbeats 1000000
variable {α β : Type} {M : α → β → ℤ} {A : Finset α} {B : Finset β}
  {q : ℤ} {s r n a u v : ℝ}

/-- Combine costs at two nonnegative values of z by taking the smaller z.
This is the elementary core of the deficient-column estimate. -/
theorem combine (S : Finset β) (p l : ℝ) (d c : β → ℝ) (hp : 0 ≤ p) (hl : 0 ≤ l)
    (ok : ∀ j ∈ S, 0 ≤ d j ∧ ∃ z : ℝ, 0 ≤ z ∧ (p-z)^2+2*l*z*d j ≤ c j) :
    ∃ z : ℝ, 0 ≤ z ∧ (p-z)^2+2*l*z*(∑ j ∈ S, d j) ≤ ∑ j ∈ S, c j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨p,hp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨di,x,hx,cx⟩ := ok i (mem_insert_self _ _)
    have good := fun j (hj : j ∈ S) => ok j (mem_insert_of_mem hj)
    obtain ⟨y,hy,cy⟩ := ih good
    rw [sum_insert hi,sum_insert hi]
    rcases le_total x y with h|h
    · refine ⟨x,hx,?_⟩
      have dp := sum_nonneg (s := S) (f := d) fun j hj => (good j hj).1
      linarith only [cx,cy,sq_nonneg (p-y),
        mul_le_mul_of_nonneg_right h (mul_nonneg hl dp)]
    · exact ⟨y,hy,by linarith only [cx,cy,sq_nonneg (p-x),
        mul_le_mul_of_nonneg_right h (mul_nonneg hl di)]⟩

def deficit (M : α → β → ℤ) (A : Finset α) (B : Finset β) (q : ℤ) : ℤ :=
  ∑ i ∈ light M A B q, (q-deg M B i)

def loss (M : α → β → ℤ) (A : Finset α) (B : Finset β) (q : ℤ) : ℤ :=
  ∑ i ∈ light M A B q, (q-deg M (heavy (swap M) B A q) i)*(q-deg M B i)

def dev (M : α → β → ℤ) (U : Finset α) (T : Finset β) (b : ℝ) :=
  ∑ i ∈ U, ((deg M T i : ℝ)-b)^2

def Y (M : α → β → ℤ) (A : Finset α) (B : Finset β) (q : ℤ) (i : α) : ℤ :=
  ∑ j ∈ light (swap M) B A q, M i j*(q-deg (swap M) A j)

theorem costs (f : Free M) (A : Finset α) (B : Finset β) (q : ℤ) :
    0 ≤ deficit M A B q ∧ deficit M A B q ≤ loss M A B q := by
  refine ⟨sum_nonneg fun i hi => sub_nonneg.mpr (le_of_not_gt (mem_filter.mp hi).2),?_⟩
  apply sum_le_sum
  intro i hi
  have x : deg M (heavy (swap M) B A q) i ≤ deg M B i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => f.nonneg i j
  have := (mem_filter.mp hi).2
  by_cases h : deg M B i = q
  · simp [h]
  linarith only [mul_nonneg (show 0 ≤ q-deg M (heavy (swap M) B A q) i-1 by omega) (show 0 ≤ q-deg M B i by omega)]

theorem rowCost (f : Free M) {i : α} (hi : i ∈ A) (B : Finset β) (q : ℤ) :
    (q-1)*deg M B i + deg M (heavy (swap M) B A q) i - Y M A B q i ≤
    (A.card : ℤ)-1 := by
  refine le_trans ?_ (f.row B hi)
  rw [show deg M B i = ∑ j ∈ B, M i j from rfl]
  rw [← splitSum (swap M) B A q (M i),← splitSum (swap M) B A q
    (fun j => M i j*(deg (swap M) A j-1))] -- expand the row degree
  rw [show deg M (heavy (swap M) B A q) i = ∑ j ∈ heavy (swap M) B A q, M i j from rfl]
  simp only [Y,mul_add,mul_sum]
  rw [add_right_comm,←sum_add_distrib,add_sub_assoc,←sum_sub_distrib]
  apply add_le_add
  · apply sum_le_sum
    intro j hj
    have h := (mem_filter.mp hj).2
    linarith only [mul_nonneg (f.nonneg i j)
      (show 0 ≤ deg (swap M) A j-q-1 by omega)]
  · exact sum_le_sum fun _ _ => le_of_eq (by ring)

theorem crossing (f : Free M) (A : Finset α) (B : Finset β) (q : ℤ) :
    let S := heavy M A B q
    let T := heavy (swap M) B A q
    (q-1)*mass M S B + mass M S T - q*deficit (swap M) B A q + loss (swap M) B A q ≤
      ((A.card : ℤ)-1)*S.card := by
  intro S T
  have z := sum_le_sum (s := S) fun i hi => rowCost f (mem_filter.mp hi).1 B q
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at z
  have eq : ∑ i ∈ S, Y M A B q i = q*deficit (swap M) B A q-loss (swap M) B A q := by
    unfold Y loss deficit
    rw [sum_comm,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [←sum_mul]
    change _ = q*_-(q-∑ i ∈ S, M i j)*_
    ring
  rw [eq] at z
  unfold mass
  change (q-1)*(∑ i ∈ S, deg M B i) + (∑ i ∈ S, deg M T i) - _ ≤ _ at z
  linarith only [z]

theorem rowLower (f : Free M) (g : Params q s r n a)
    (na : (A.card : ℝ) = n) {i : α} (hi : i ∈ heavy M A B q) :
    (deg M (heavy (swap M) B A q) i : ℝ)-(q+1-r) ≤ Y M A B q i := by
  have z := rowCost f (mem_filter.mp hi).1 B q
  have z' : ((q:ℝ)-1)*deg M B i + deg M (heavy (swap M) B A q) i - Y M A B q i ≤
      (A.card : ℝ)-1 := by exact_mod_cast z
  rw [na,g.hn] at z'
  have d : (q:ℝ)+1 ≤ deg M B i := by
    exact_mod_cast (show q+1 ≤ deg M B i by have := (mem_filter.mp hi).2; omega)
  linarith only [z',mul_le_mul_of_nonneg_left d (sub_nonneg.mpr g.basic.2.2.1.le)]

def C (q x d : ℤ) (p l : ℝ) :=
  (p-((q:ℝ)-x))^2+2*l*((q:ℝ)-x)*((q:ℝ)-d)

theorem rowSquare (f : Free M) (g : Params q s r n a)
    (na : (A.card : ℝ) = n) {i : α} (hi : i ∈ heavy M A B q)
    (us : u ≤ s) (v : ℝ) :
    let S := heavy M A B q
    let T := heavy (swap M) B A q
    let y := (deg M T i : ℝ)-(q+1-r)
    let p := s^2-u
    let l := s-1
    (2*l*p*v-l^2*v^2)+2*l*(p-l*v)*(y-v) ≤
      q*(y-v)^2 + ∑ j ∈ light (swap M) B A q,
        (M i j : ℝ)*C q (deg (swap M) S j) (deg (swap M) A j) p l := by
  intro S T y p l
  have hs := g.hs
  have lp : 0 ≤ l := by unfold l; linarith
  have hp : 0 ≤ p := by unfold p; nlinarith
  have lq : l^2 ≤ q := by
    unfold l
    linarith only [g.hq,pow_pos g.basic.1 3,sq_nonneg s,hs]
  let d := fun j => (M i j : ℝ)*((q:ℝ)-deg (swap M) A j)
  let c := fun j => (M i j : ℝ)*C q (deg (swap M) S j) (deg (swap M) A j) p l
  let U := light (swap M) B A q
  have ok (j) (hj : j ∈ U) : 0 ≤ d j ∧ ∃ z : ℝ, 0 ≤ z ∧ (p-z)^2+2*l*z*d j ≤ c j := by
    have x : deg (swap M) S j ≤ deg (swap M) A j :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => f.nonneg i j
    have y : deg (swap M) A j ≤ q := le_of_not_gt (mem_filter.mp hj).2
    unfold d c C
    rcases f.bit i j with h|h
    · rw [h]; exact ⟨by simp,p,hp,by simp⟩
    · rw [h,Int.cast_one,one_mul,one_mul]
      exact ⟨sub_nonneg.mpr (by exact_mod_cast y),_,sub_nonneg.mpr (by exact_mod_cast x.trans y),le_rfl⟩
  obtain ⟨z,zp,cost⟩ := combine U p l d c hp lp ok
  have row : y ≤ ∑ j ∈ U, d j := by
    have t := rowLower f g na hi
    unfold Y at t
    push_cast at t
    exact t
  change _ ≤ _ + ∑ j ∈ U, c j
  linarith only [cost,mul_le_mul_of_nonneg_left row (mul_nonneg lp zp),
    sq_nonneg (z-(p-l*y)),mul_nonneg (sub_nonneg.mpr lq) (sq_nonneg (y-v))]

theorem charge (f : Free M) (g : Params q s r n a)
    (na : (A.card : ℝ) = n) (B : Finset β) (us : u ≤ s) (v : ℝ) :
    let S := heavy M A B q
    let T := heavy (swap M) B A q
    let U := light (swap M) B A q
    let X := (mass M S T : ℝ)
    let I' := dev (swap M) U S (q-s^2+u)
    let J := dev M S T (q+1-r+v)
    let E' := (loss (swap M) B A q : ℝ)
    (S.card : ℝ)*(2*(s-1)*(s^2-u)*v-(s-1)^2*v^2) +
      2*(s-1)*(s^2-u-(s-1)*v)*(X-S.card*(q+1-r+v)) ≤
      q*(J+I'+2*(s-1)*E') := by
  intro S T U X I' J E'
  let c := fun j => C q (deg (swap M) S j) (deg (swap M) A j) (s^2-u) (s-1)
  have t : ∑ i ∈ S, ∑ j ∈ U, (M i j : ℝ)*c j ≤
      (q:ℝ)*(I'+2*(s-1)*E') := by
    rw [sum_comm]
    have e : I'+2*(s-1)*E' = ∑ j ∈ U, c j := by
      unfold I' dev E' loss
      push_cast
      rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro j _
      change _ + _ * (((q:ℝ)-deg (swap M) S j)*_) = _
      unfold c C
      ring
    rw [e,mul_sum]
    apply sum_le_sum
    intro j hj
    have x : deg (swap M) S j ≤ deg (swap M) A j :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => f.nonneg i j
    have y : deg (swap M) A j ≤ q := le_of_not_gt (mem_filter.mp hj).2
    have xx : (deg (swap M) S j : ℝ) ≤ q := by exact_mod_cast x.trans y
    have yy : (deg (swap M) A j : ℝ) ≤ q := by exact_mod_cast y
    have hh : 0 ≤ s-1 := by linarith [g.hs]
    have cp : 0 ≤ c j := add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr xx)) (sub_nonneg.mpr yy))
    rw [←sum_mul]
    apply mul_le_mul_of_nonneg_right _ cp
    unfold deg at xx
    push_cast at xx
    exact xx
  let w := fun i => (deg M T i : ℝ)-(q+1-r+v)
  have sw : ∑ i ∈ S, w i = X-S.card*(q+1-r+v) := by
    unfold w X mass
    push_cast
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  have z : ∑ i ∈ S, ((2*(s-1)*(s^2-u)*v-(s-1)^2*v^2)+
      2*(s-1)*(s^2-u-(s-1)*v)*w i) ≤
      ∑ i ∈ S, ((q:ℝ)*w i^2+∑ j ∈ U, (M i j : ℝ)*c j) := by
    apply sum_le_sum
    intro i hi
    unfold w
    rw [←sub_sub]
    exact rowSquare f g na hi us v
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←mul_sum,sw] at z
  have ew : ∑ i ∈ S, w i^2 = J := rfl
  rw [ew] at z
  linarith only [t,z]

end ZarRamsey.Uniform
