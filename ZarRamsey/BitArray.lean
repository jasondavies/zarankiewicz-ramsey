module

public import ZarRamsey.Differences

@[expose] public section

/-! Kernel checks on finite arrays given by a Boolean function on natural numbers. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey

namespace BitArray

def matrix (n : ℕ) (f : ℕ → ℕ → Bool) (i j : Fin n) : ℤ := if f i j then 1 else 0

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

private theorem form (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range n, (f i:ℤ) = (total f n:ℤ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [sum_range_succ,ih,total,Nat.cast_add]

variable (n : ℕ) (f : ℕ → ℕ → Bool)
def common (i k : ℕ) := total (fun j => (f i j && f k j).toNat) n
def count (i : ℕ) := total (fun j => (f i j).toNat) n

theorem intersections (i k : Fin n) : hit (matrix n f) i k = common n f i k := by
  unfold common
  rw [←form,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  unfold matrix
  cases f i j <;> cases f k j <;> decide

theorem free (pairs : ∀ i k : Fin n, i = k ∨ common n f i k ≤ 1) : Free (matrix n f) := by
  refine ⟨fun i j => by unfold matrix; split <;> simp,?_⟩
  intro i k j l ne a b c d
  by_contra e
  have v : hit (matrix n f) i k ≤ 1 := by
    rw [intersections]; exact_mod_cast (pairs i k).resolve_left ne
  have pos (x : Fin n) : 0 ≤ matrix n f i x * matrix n f k x := by
    unfold matrix; split_ifs <;> decide
  have u : ∑ x ∈ ({j,l} : Finset (Fin n)), matrix n f i x * matrix n f k x ≤
      hit (matrix n f) i k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => pos x
  rw [sum_pair e,a,b,c,d] at u
  omega

theorem row (i : Fin n) : deg (matrix n f) univ i = count n f i := by
  unfold count
  rw [←form,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  unfold matrix
  cases f i j <;> decide

theorem col (j : Fin n) : deg (swap (matrix n f)) univ j = count n (flip f) j :=
  row n (flip f) j

theorem size : mass (matrix n f) univ univ = total (count n f) n := by
  rw [mass,sum_congr rfl (fun i _ => row n f i),
    Fin.sum_univ_eq_sum_range (fun i => (count n f i:ℤ)),form]

end BitArray
end ZarRamsey
