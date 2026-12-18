module

public import ZarRamsey.Constructions
public import ZarRamsey.Ramsey

@[expose] public section

open Finset
namespace ZarRamsey

theorem exact53 : Exact 53 401 :=
  conjecture5 (q := 7) ((isPrimePow_nat_iff 7).mpr ⟨7,1,by decide,by decide,rfl⟩)

theorem exact69 : Exact 69 594 :=
  conjecture5 (q := 8) ((isPrimePow_nat_iff 8).mpr ⟨2,3,by decide,by decide,rfl⟩)

theorem coordSeven {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    Attains (side (Fintype.card F) 7)
      (bound (Fintype.card F) 7 (if (1:F) = -1 then 21 else 20)) := by
  obtain ⟨hp,ht,he⟩ := Coord.addCorner (F := F)
  exact Coord.plane.lower (subset_univ _) (subset_univ _) (by rw [hp]; decide)
    (by rw [ht]; decide) he

theorem sevenBinary {k : ℕ} (hk : 2 ≤ k) :
    Exact (side (2^k) 7) (bound (2^k) 7 21) := by
  classical
  let F := GaloisField 2 k
  let inst := Fintype.ofFinite F
  have hc : (Fintype.card F : ℤ) = 2^k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 k (by omega)]
    simp
  have eq : (1:F) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa [one_add_one_eq_two] using CharP.cast_eq_zero F 2
  have lo := coordSeven (F := F)
  rw [hc, ite_eq_left eq] at lo
  exact ⟨seven (show (2:ℤ)^2 ≤ 2^k from pow_le_pow_right₀ (by decide) hk),lo⟩

theorem sevenGap {q : ℕ} (hq : IsPrimePow q) (h : 4 ≤ q) :
    Upper (side q 7) (bound q 7 21) ∧
    (Attains (side q 7) (bound q 7 21) ∨ Attains (side q 7) (bound q 7 20)) := by
  classical
  obtain ⟨F,_,_,rfl⟩ := fieldOfPrimePower hq
  have lo := coordSeven (F := F)
  refine ⟨seven (by omega),?_⟩
  split at lo <;> tauto

variable {q r s : ℤ}

/-- Roman's bound, evaluated at an integer tangent j. -/
def roman (r j : ℤ) := (r*(r-1)+r*j*(j+1))/(2*j)

theorem romanUpper (_hr : 4 ≤ r) (hj : 1 ≤ s) : Upper r (roman r s) := by
  intro α β M A B f na nb
  have t := (tangent B (deg (Function.swap M) A) s).trans (f.cross B (Finset.Subset.refl A))
  rw [na,nb] at t
  rw [turn]
  unfold mass roman
  apply (Int.le_ediv_iff_mul_le (by omega : 0 < 2*s)).mpr
  linarith only [t]

theorem romanMin (hr : 4 ≤ r) :
    ∃ j : ℤ, 2 ≤ j ∧ 2*j ≤ r ∧ ∀ i : ℤ, 0 < i → roman r j ≤ roman r i := by
  have ex : ∃ i : ℕ, r-1 ≤ (i:ℤ)*(i+1) := by
    refine ⟨r.toNat,?_⟩
    rw [show (r.toNat : ℤ) = r by omega]; nlinarith
  classical
  let j : ℤ := Nat.find ex
  have hj : r-1 ≤ j*(j+1) := Nat.find_spec ex
  have nj : 0 ≤ j := Int.natCast_nonneg _
  have j2 : 2 ≤ j := by
    by_contra! h
    interval_cases j <;> norm_num at hj <;> omega
  have prev := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by unfold j at j2; omega)
  rw [show ((Nat.find ex - 1 : ℕ) : ℤ) = j-1 by unfold j at *; omega] at prev
  have j3 : 2*j ≤ r := by nlinarith
  refine ⟨j,j2,j3,?_⟩
  intro i hi
  have nn : 0 ≤ (i-j)*(i*j-(r-1)) := by
    rcases lt_trichotomy i j with h|h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by nlinarith)
    · rw [h,sub_self,zero_mul]
    · exact mul_nonneg (by omega) (by nlinarith)
  have e := Int.ediv_mul_le (r*(r-1)+r*j*(j+1)) (show 2*j ≠ 0 by omega)
  unfold roman
  apply (Int.le_ediv_iff_mul_le (show 0 < 2*i by omega)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < j by omega)
  linarith only [mul_nonneg (show 0 ≤ r by omega) nn,
    mul_le_mul_of_nonneg_right e hi.le]

/-- The fixed-deletion result, with the minimisation and eventual quantifier. -/
theorem fixedDeletion (hr : 4 ≤ r) :
    ∃ P : ℤ, (∃ j : ℤ, 0 < j ∧ P = roman r j) ∧
      (∀ i : ℤ, 0 < i → P ≤ roman r i) ∧
      ∃ q₀ : ℤ, ∀ q : ℤ, q₀ ≤ q → Upper (side q r) (bound q r P) := by
  obtain ⟨j,hj,lj,mn⟩ := romanMin hr
  let w := roman r j+1
  let a := fun x : ℤ => side x r-r*(x+1)+w
  let L := fun x : ℤ => x+j-r
  let B := fun x : ℤ => base x (side x r) (a x) (j-1) (L x)
  have pos : 1 ≤ 2*j*w-r*(r+(j-1)^2+3*(j-1)+1) := by
    have t := Int.lt_ediv_add_one_mul_self (r*(r-1)+r*j*(j+1)) (show 0 < 2*j by omega)
    unfold w roman
    have hh := Int.add_one_le_iff.mpr t
    linarith only [hh]
  refine ⟨roman r j,⟨j,by omega,rfl⟩,mn,?_,?_⟩
  · exact max (max (r+1) (1-B 0)) (max (2*r-w+1)
      (max (2*w-2*r-(j-1)^2-5*(j-1)-2) (4*r-2*w+(j-1)^2+5*(j-1)+2)))
  intro q hq
  simp only [max_le_iff] at hq
  have id : bound q r (roman r j) = q*side q r+a q-1 := by unfold bound a w side; ring
  rw [id]
  have coef : slope q (a q) (j-1) (L q) = q+2*r+(j-1)^2+5*(j-1)+2-2*w := by
    unfold slope a L side; ring
  apply transfer (q := q) (r := r) (a := a q) (s := j-1) (L := L q)
    (by omega) hr _ (by omega) (by unfold L; omega) (by unfold L; omega) (by unfold L; ring)
    _ (by rw [coef]; omega) (by rw [coef]; unfold L; omega)
  · unfold a side
    have z := mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ q-r-1 by omega)
    linarith only [z,hq.2.1,show 0 < q by omega]
  · have eq : B q = B 0 + (2*j*w-r*(r+(j-1)^2+3*(j-1)+1))*q := by
      unfold B base a L side; ring
    change 0 < B q
    linarith only [eq,hq.1.2,mul_le_mul_of_nonneg_right pos (show 0 ≤ q by omega)]

end ZarRamsey
