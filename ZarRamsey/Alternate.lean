module

public import ZarRamsey.Hoffman

@[expose] public section

/-! The second array of side fifty. The two representatives cannot be
identified even if transposition is allowed. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey

namespace Fifty
open BitArray Recovery

/- The first 15 labels are the even translates of the binary Fano plane.
Then come the 35 triples on seven letters, in lexicographic order.
Each triple is encoded by its characteristic bits, each Fano plane by
the bits for its seven triples. The data are reproduced in scripts/check50.py. -/
def triple (i : ℕ) : ℕ :=
  [7,11,19,35,67,13,21,37,69,25,41,73,49,81,97,14,22,38,70,26,42,74,50,
    82,98,28,44,76,52,84,100,56,88,104,112].getD i 0

def lines (i : ℕ) : ℕ :=
  [412107265,1113596929,621287425,4366549058,2298552450,8632013058,
   2686599204,17214736516,4580214020,8859164712,3229648968,17249141512,
   5369827376,17314743376,9131033232].getD i 0

/-- The distinguished letter is the low bit. A column containing it
uses the star on the other two letters, avoiding the distinguished one. -/
def marked (i j : ℕ) : Bool :=
  if i < 15 then
    if j < 15 then i == j else (lines i).testBit (j-15)
  else if j < 15 then (lines j).testBit (i-15)
  else
    let x := triple (i-15)
    let t := triple (j-15)
    if t.testBit 0 then (!x.testBit 0) && ((x &&& t) == t-1)
    else (x &&& t) == 0

def alternate := matrix 50 marked

set_option maxHeartbeats 24000000 in
theorem free : Free alternate := BitArray.free 50 marked (by decide +kernel)

theorem size : mass alternate univ univ = 365 := by
  rw [alternate,BitArray.size]; decide +kernel

/-- The row 123 misses both 456 and 457. They meet on the column 145. -/
theorem noCompletion {γ δ : Type} [Fintype γ] [Fintype δ] {N : γ → δ → ℤ}
    {f : Fin 50 ↪ γ} {g : Fin 50 ↪ δ} (p : IntoPlane 7 alternate N f g) : False := by
  refine obstruction free size 15 46 47 24 ?_ (by decide) (by decide) (by decide)
    ?_ ?_ (by decide +kernel) (by decide +kernel) p
  · rw [alternate,BitArray.row]; decide +kernel
  all_goals rw [alternate,BitArray.intersections]; decide +kernel

/-- For every ordinary column there is a row missing all the ordinary
rows on it. This statement uses only incidence and degrees. -/
def allTops {α β : Type} [Fintype α] [Fintype β] (M : α → β → ℤ) : Prop :=
  ∀ j, deg (swap M) univ j = 7 → ∃ i, ∀ x, deg M univ x = 7 → M x j = 1 → hit M i x = 0

theorem transfer {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {M : α → β → ℤ} {N : γ → δ → ℤ} (e : α ≃ γ) (f : β ≃ δ)
    (a : ∀ i j, M i j = N (e i) (f j)) (h : allTops N) : allTops M := by
  intro j hj
  have v : deg (swap N) univ (f j) = 7 := by
    rw [deg,←Equiv.sum_comp e]
    simpa only [deg,swap,a] using hj
  obtain ⟨i,u⟩ := h (f j) v
  refine ⟨e.symm i,?_⟩
  intro x hx m
  have t : deg N univ (e x) = 7 := by
    rw [deg,←Equiv.sum_comp f]
    simpa only [deg,a] using hx
  have r := u (e x) t ((a x j).symm.trans m)
  rw [hit,←Equiv.sum_comp f] at r
  simp only [hit,a,Equiv.apply_symm_apply]
  exact r

set_option maxHeartbeats 3000000 in
theorem allHoffman : allTops Hoffman.array := by
  have z : ∀ j x : Fin 50, count 50 (flip Hoffman.marked) j = 7 →
      count 50 Hoffman.marked x = 7 → Hoffman.marked x j = true →
      common 50 Hoffman.marked j x = 0 := by decide +kernel
  intro j hj
  refine ⟨j,?_⟩
  intro x hx m
  rw [Hoffman.array,BitArray.col] at hj
  rw [Hoffman.array,BitArray.row] at hx
  rw [Hoffman.array,BitArray.intersections]
  have h : Hoffman.marked x j = true := by
    simpa [Hoffman.array,BitArray.matrix] using m
  rw [z j x (by omega) (by omega) h,Nat.cast_zero]

theorem missingTop : ¬allTops alternate := by
  have z : ∀ i : Fin 50, ∃ x : Fin 50, count 50 marked x = 7 ∧ marked x 15 = true ∧
      common 50 marked i x ≠ 0 := by decide +kernel
  intro h
  obtain ⟨i,r⟩ := h 15 (by rw [alternate,BitArray.col]; decide +kernel)
  obtain ⟨x,d,w,k⟩ := z i
  have a : alternate x 15 = 1 := ite_eq_left w
  have b := r x (by rw [alternate,BitArray.row,d]; rfl) a
  rw [alternate,BitArray.intersections] at b
  exact k (by omega)

theorem inequivalent (e f : Equiv.Perm (Fin 50)) :
    (¬∀ i j, alternate i j = Hoffman.array (e i) (f j)) ∧
    (¬∀ i j, alternate i j = Hoffman.array (f j) (e i)) := by
  refine ⟨fun a => missingTop (transfer e f a allHoffman),?_⟩
  intro a
  exact missingTop (transfer e f (fun i j => (a i j).trans (Hoffman.symmetric _ _)) allHoffman)

end Fifty
end ZarRamsey
