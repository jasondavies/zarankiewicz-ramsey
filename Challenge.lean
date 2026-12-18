module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
# Zarankiewicz numbers near projective planes and bipartite Ramsey bounds for C₄

We count marks in square arrays without a rectangle and then bound the number of
colours needed to avoid a monochromatic rectangle. The classification of the two
extremisers at side 50 uses external results. Only the unconditional value z(50)
is compared here.

This module states the selected results independently of the proof library.
Each theorem has a deliberate placeholder. Solution imports the proofs of the
same declarations, and comparator.json specifies the claims to compare.
-/

/-! ## Incidence arrays -/

open Finset Function
noncomputable section

namespace ZarRamsey

section
variable {α β : Type*}

/-- A zero–one array in which two different rows share at most one marked column. -/
structure Free (M : α → β → ℤ) : Prop where
  bit : ∀ i j, M i j = 0 ∨ M i j = 1
  rect : ∀ {i i' j j'}, i ≠ i' → M i j = 1 → M i' j = 1 → M i j' = 1 → M i' j' = 1 → j = j'

/-- Number of marks of row i in the columns B. -/
def deg (M : α → β → ℤ) (B : Finset β) (i : α) := ∑ j ∈ B, M i j

/-- Number of marks in the subarray on A and B. -/
def mass (M : α → β → ℤ) (A : Finset α) (B : Finset β) := ∑ i ∈ A, deg M B i
end

/-- Every rectangle-free square of side n has at most z marks. -/
def Upper (n z : ℤ) : Prop :=
  ∀ ⦃α β : Type⦄ (M : α → β → ℤ) (A : Finset α) (B : Finset β), Free M →
    (A.card : ℤ) = n → (B.card : ℤ) = n → mass M A B ≤ z

/-- Some rectangle-free square of side n has exactly e marks. -/
def Attains (n e : ℤ) : Prop :=
  ∃ (α β : Type) (M : α → β → ℤ) (A : Finset α) (B : Finset β),
    Free M ∧ (A.card : ℤ) = n ∧ (B.card : ℤ) = n ∧ mass M A B = e

/-- The square Zarankiewicz number z(n,n;2,2) equals e. -/
def Exact (n e : ℤ) := Upper n e ∧ Attains n e

/-- Number of points, or lines, in a plane of order s. -/
def planeSize (s : ℤ) := s^2 + s + 1

/-- Number of rows left after r deletions. -/
def side (q r : ℤ) := q^2 + q + 1 - r

/-- Marks left after deleting r points and r lines with z mutual incidences. -/
def bound (q r z : ℤ) := (q + 1) * (q^2 + q + 1 - 2*r) + z

/-- A plane on A and B in incidence form. The sizes and degrees force each pair of
distinct rows to meet exactly once, and the same holds for the columns. -/
structure Plane {α β : Type} (q : ℤ) (M : α → β → ℤ) (A : Finset α) (B : Finset β) : Prop where
  free : Free M
  rows : (A.card : ℤ) = planeSize q
  cols : (B.card : ℤ) = planeSize q
  row : ∀ i ∈ A, deg M B i = q + 1
  col : ∀ j ∈ B, deg (swap M) A j = q + 1

/-- A projective plane of order q exists. -/
def HasPlane (q : ℤ) : Prop :=
  ∃ (α β : Type) (M : α → β → ℤ) (A : Finset α) (B : Finset β), Plane q M A B

/-- Some plane of order q contains a subplane of order s. -/
def ContainsPlane (q s : ℤ) : Prop :=
  ∃ (α β : Type) (M : α → β → ℤ) (A C : Finset α) (B D : Finset β),
    Plane q M A B ∧ Plane s M C D ∧ C ⊆ A ∧ D ⊆ B

namespace Recovery
open scoped Classical

/-- A completion embeds row and column labels in a plane and preserves every mark.
It may add marks even in old cells. -/
structure IntoPlane {α β γ δ : Type} [Fintype γ] [Fintype δ]
    (q : ℤ) (M : α → β → ℤ) (N : γ → δ → ℤ) (f : α ↪ γ) (g : β ↪ δ) : Prop where
  plane : Plane q N univ univ
  keeps : ∀ i j, M i j = 1 → N (f i) (g j) = 1

/-- There is a completion and a unique isomorphism to each other completion
fixing the original labels. The two equivalences point in opposite directions. -/
def UniqueCompletion {α β : Type} (q : ℤ) (M : α → β → ℤ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (L : A → B → ℤ) (u : α ↪ A) (v : β ↪ B),
    IntoPlane q M L u v ∧
      ∀ {γ δ : Type} [Fintype γ] [Fintype δ] (N : γ → δ → ℤ) (f : α ↪ γ) (g : β ↪ δ),
        IntoPlane q M N f g → ∃! e : (γ ≃ A) × (B ≃ δ),
          (∀ i, e.1 (f i) = u i) ∧ (∀ j, e.2 (v j) = g j) ∧
            ∀ a b, N a (e.2 b) = L (e.1 a) b

/-- The new labels in the target, outside the image of f. -/
def outside {α : Type} [Fintype α] {γ : Type} [Fintype γ] (f : α ↪ γ) := univ \ univ.image f


/-- Three points on a line and one off it, with the line and the joins to the last point. -/
def NearPencil {α β : Type} (M : α → β → ℤ) (A : Finset α) (B : Finset β) : Prop :=
  ∃ p ∈ A, ∃ j ∈ B, M p j = 0 ∧
    (∀ i ∈ A, i ≠ p → M i j = 1) ∧
    ∀ k ∈ B, k ≠ j → M p k = 1 ∧ ∃! i, i ∈ A ∧ i ≠ p ∧ M i k = 1

end Recovery

/-! ## Four to seven deletions (Theorem 1)

The upper bounds hold at integer orders. For the exact values we supply both
the upper bound and an attaining example. The four-deletion result resolves
Conjecture 5 of Dybizbański, Dzido and Radziszowski.
-/

theorem four {q : ℤ} (hq : 2 ≤ q) : Upper (side q 4) (bound q 4 9) := by sorry

theorem five {q : ℤ} (hq : 2 ≤ q) : Upper (side q 5) (bound q 5 12) := by sorry

theorem six {q : ℤ} (hq : 4 ≤ q) : Upper (side q 6) (bound q 6 16) := by sorry

theorem seven {q : ℤ} (hq : 4 ≤ q) : Upper (side q 7) (bound q 7 21) := by sorry

theorem conjecture5 {q : ℕ} (hq : IsPrimePow q) : Exact (side q 4) (bound q 4 9) := by sorry

theorem exactFive {q : ℕ} (hq : IsPrimePow q) : Exact (side q 5) (bound q 5 12) := by sorry

theorem exactSix {q : ℕ} (hq : IsPrimePow q) (h : 4 ≤ q) :
    Exact (side q 6) (bound q 6 16) := by sorry

theorem sevenGap {q : ℕ} (hq : IsPrimePow q) (h : 4 ≤ q) :
    Upper (side q 7) (bound q 7 21) ∧
    (Attains (side q 7) (bound q 7 21) ∨ Attains (side q 7) (bound q 7 20)) := by sorry

theorem sevenBinary {k : ℕ} (hk : 2 ≤ k) :
    Exact (side (2^k) 7) (bound (2^k) 7 21) := by sorry

theorem sevenOddSquare {t : ℕ} (ht : IsPrimePow t) (odd : t % 2 ≠ 0) :
    Exact (side ((t:ℤ)^2) 7) (bound ((t:ℤ)^2) 7 21) := by sorry

theorem exact50 : Exact 50 365 := by sorry

theorem exact53 : Exact 53 401 := by sorry

theorem exact69 : Exact 69 594 := by sorry

/-! ## Fixed and growing deletion sizes (Corollary 3 and Theorem 4) -/

/-- The integer bound from counting ordered pairs with parameter j. -/
def roman (r j : ℤ) := (r*(r-1) + r*j*(j+1)) / (2*j)

theorem fixedDeletion {r : ℤ} (hr : 4 ≤ r) :
    ∃ P : ℤ, (∃ j : ℤ, 0 < j ∧ P = roman r j) ∧
      (∀ i : ℤ, 0 < i → P ≤ roman r i) ∧
      ∃ q₀ : ℤ, ∀ q : ℤ, q₀ ≤ q → Upper (side q r) (bound q r P) := by sorry

theorem powersThree {k : ℕ} (hk : 0 < k) :
    (26 ≤ (3:ℤ)^k → Exact (side (3^k) 9) (bound (3^k) 9 29)) ∧
    (34 ≤ (3:ℤ)^k → Exact (side (3^k) 10) (bound (3^k) 10 34)) ∧
    (52 ≤ (3:ℤ)^k → Exact (side (3^k) 12) (bound (3^k) 12 45)) := by sorry

/-- The positive real solution of r = s² + s + 1 for r ≥ 2. -/
def orderOfSize (r : ℤ) : ℝ := (Real.sqrt (4*r-3)-1)/2

/-- The allowed excess over the deletion baseline. -/
def recovery (r : ℤ) : ℤ := ⌊(r:ℝ) * (orderOfSize r + 1)⌋

theorem uniformUpper {q r : ℤ} (hr : 10 ≤ r)
    (hq : orderOfSize r * (orderOfSize r + 1)^2 ≤ q) :
    Upper (side q r) (bound q r (recovery r)) := by sorry

/-- Equality before rounding forces s to be integral. -/
theorem integralOrder {α β : Type} {M : α → β → ℤ} {A : Finset α} {B : Finset β}
    {q r : ℤ} {s : ℝ} (hs : 5/2 ≤ s) (hr : (r:ℝ) = s^2 + s + 1)
    (hq : s*(s+1)^2 ≤ q) (f : Free M)
    (na : (A.card : ℤ) = side q r) (nb : (B.card : ℤ) = side q r)
    (total : (mass M A B : ℝ) = (bound q r 0 : ℝ) + r*(s+1)) :
    ∃ t : ℤ, (t:ℝ) = s := by sorry

/-! ## Recovering the plane (Theorem 5) -/

namespace Recovery

theorem fourDeletion {q : ℤ} {α β : Type} {M : α → β → ℤ} [Fintype α] [Fintype β]
    (hq : 2 ≤ q) (free : Free M)
    (rows : (Fintype.card α : ℤ) = side q 4) (cols : (Fintype.card β : ℤ) = side q 4)
    (total : bound q 4 9 ≤ mass M univ univ) :
    UniqueCompletion q M ∧
    ∀ {γ δ : Type} [Fintype γ] [Fintype δ] {N : γ → δ → ℤ} {f : α ↪ γ} {g : β ↪ δ},
      IntoPlane q M N f g → (∀ i j, N (f i) (g j) = M i j) ∧
        NearPencil N (outside f) (outside g) := by sorry

theorem fourIffPlane {q : ℤ} (hq : 2 ≤ q) :
    Exact (side q 4) (bound q 4 9) ↔ HasPlane q := by sorry

end Recovery

/-- Incidences left after deleting a subplane of order s. -/
def subBound (q s : ℤ) := bound q (planeSize s) (planeSize s * (s+1))

/-- Lower bound on q used in the degree argument. -/
def degreeOrder (s : ℤ) := if s = 2 then 6 else s*(s+1)^2

/-- The reconstruction threshold is 8 for s = 2 and s(s+1)² for s ≥ 3. -/
def rebuildOrder (s : ℤ) := max 8 (degreeOrder s)

theorem uniformSubplane {q t : ℤ} (ht : 3 ≤ t) (hq : t*(t+1)^2 ≤ q) :
    Upper (side q (planeSize t)) (subBound q t) := by sorry

theorem exact_iff_subplane {s q : ℤ} (hs : 2 ≤ s) (hq : rebuildOrder s ≤ q) :
    Exact (side q (planeSize s)) (subBound q s) ↔ ContainsPlane q s := by sorry

theorem sevenDichotomy {q : ℕ} (hp : IsPrimePow q) (hq : 8 ≤ q) :
    (Exact (side q 7) (bound q 7 21) ↔ ContainsPlane q 2) ∧
    (¬ContainsPlane q 2 → Exact (side q 7) (bound q 7 20)) := by sorry

/-! ## Colourings (Corollary 6) and the colour-class bound (Proposition 7) -/

/-- Every q-colouring of an n by n grid contains a monochromatic rectangle. -/
def Forces (q n : ℤ) : Prop :=
  ∀ c : Fin n.toNat → Fin n.toNat → Fin q.toNat,
    ∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧ c i j = c i' j ∧ c i j = c i j' ∧ c i j = c i' j'

theorem noSevenColouring (c : Fin 53 → Fin 53 → Fin 7) :
    ∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧ c i j = c i' j ∧ c i j = c i j' ∧ c i j = c i' j' := by sorry

/-- For positive q, the greatest nonnegative d satisfying d³ + qd < q². -/
def saving (q : ℤ) : ℤ :=
  Nat.findGreatest (fun i : ℕ => i^3 + q.toNat*i < q.toNat^2) q.toNat

theorem saving_spec {q : ℤ} (hp : 0 < q) :
    0 ≤ saving q ∧ saving q ^ 3 + q*saving q < q^2 ∧
    q^2 ≤ (saving q + 1)^3 + q*(saving q+1) := by sorry

theorem savingCube {s : ℤ} (hs : 2 ≤ s) : saving (s^3) = s^2 - (s+2)/3 := by sorry

theorem ramseySaving {q : ℤ} (hq : 7 ≤ q) : Forces q (q^2 + q - saving q) := by sorry

theorem ramseyFloor {q : ℤ} (hq : 7 ≤ q) :
    ∃ x : ℝ, 1 ≤ x ∧ x^3 = q ∧ Forces q (q^2 + q - ⌊x^2 - x/3⌋) := by sorry

/-- At cube orders even a single colour class can exceed density 1/q up to this size. -/
theorem subfieldDensity {s : ℕ} (hs : IsPrimePow s) {m : ℤ} (hm : 0 < m)
    (le : m ≤ ((s:ℤ)^3)^2 + (s:ℤ)^3 - (s:ℤ)^2) :
    ∃ z, Attains m z ∧ m^2 < (s:ℤ)^3*z := by sorry

theorem Recovery.nestedDensity {t : ℕ} (ht : IsPrimePow t) {m : ℤ} (hm : 0 < m)
    (le : m ≤ ((t:ℤ)^6)^2 + (t:ℤ)^6 - ((t:ℤ)^4 - ((t:ℤ)-1)/2)) :
    ∃ z, Attains m z ∧ m^2 < (t:ℤ)^6*z := by sorry

/-- The order-six supplement rules out 224 marks on 36 by 36. -/
theorem upper36 : Upper 36 223 := by sorry

end ZarRamsey
