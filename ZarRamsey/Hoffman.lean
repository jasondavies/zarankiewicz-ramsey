module

public import ZarRamsey.BitArray

@[expose] public section

/-! The Hoffman–Singleton graph in the coordinates of Hafner (2004).
Put diagonal marks at the five points of a parabola and its ten passants. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey

namespace Hoffman

def special (i : ℕ) : Bool :=
  let x := i/5%5
  let y := i%5
  let r := (y+25-x*x)%5
  if i < 25 then r == 0 else r == 2 || r == 3

def marked (i j : ℕ) : Bool :=
  let x := i/5%5
  let y := i%5
  let m := j/5%5
  let c := j%5
  let r := (y+5-c)%5
  if i == j then special i
  else if i < 25 then
    if j < 25 then x == m && (r == 1 || r == 4)
    else y == (m*x+c)%5
  else if j < 25 then c == (x*m+y)%5
  else x == m && (r == 2 || r == 3)

def array := BitArray.matrix 50 marked

set_option maxHeartbeats 16000000 in
theorem free : Free array := BitArray.free 50 marked (by decide +kernel)

theorem size : mass array univ univ = 365 := by
  rw [array,BitArray.size]
  decide +kernel

theorem symmetric (i j : Fin 50) : array i j = array j i := by
  have h : ∀ x y : Fin 50, marked x y = marked y x := by decide +kernel
  simp only [array,BitArray.matrix,h i j]

end Hoffman

theorem exact50 : Exact 50 365 := by
  refine ⟨seven (q := 7) (by decide),Fin 50,Fin 50,Hoffman.array,univ,univ,
    Hoffman.free,by simp,by simp,Hoffman.size⟩

namespace Fifty
open Recovery OneSide
variable {M : Fin 50 → Fin 50 → ℤ} {γ δ : Type} [Fintype γ] [Fintype δ] {N : γ → δ → ℤ} {f : Fin 50 ↪ γ} {g : Fin 50 ↪ δ}

/-- The old 50 by 50 array is extremal, so a plane cannot add any mark there. -/
private theorem old (free : Free M) (size : mass M univ univ = 365)
    (p : IntoPlane 7 M N f g) (i j : Fin 50) :
    N (f i) (g j) = M i j := by
  let R := fun a b => N (f a) (g b)
  have l : Free R := by
    refine ⟨fun a b => p.plane.free.bit _ _,?_⟩
    intro x y a b ne w e u v
    exact g.injective (p.plane.free.rect (f.injective.ne ne) w e u v)
  have le (a b) (_ : b ∈ univ) : M a b ≤ R a b := by
    rcases free.bit a b with h|h
    · rw [h]; exact l.nonneg a b
    exact h.le.trans (p.keeps a b h).symm.le
  have d (a) (_ : a ∈ univ) : deg M univ a ≤ deg R univ a := sum_le_sum (le a)
  have v : mass M univ univ = mass R univ univ :=
    le_antisymm (sum_le_sum d) (by rw [size]; exact exact50.1 R univ univ l (by simp) (by simp))
  have t := (sum_eq_sum_iff_of_le d).mp v i (mem_univ _)
  exact ((sum_eq_sum_iff_of_le (le i)).mp t j (mem_univ _)).symm

/-- A degree-seven row misses two rows that already meet. Its unique
new column would force them to meet for a second time. -/
theorem obstruction (free : Free M) (size : mass M univ univ = 365)
    (i x y j : Fin 50) (hi : deg M univ i = 7) (ne : x ≠ y)
    (a : i ≠ x) (b : i ≠ y) (u : hit M i x = 0) (v : hit M i y = 0)
    (c : M x j = 1) (d : M y j = 1) (p : IntoPlane 7 M N f g) : False := by
  have h := p.extra free i
  rw [loss,hi] at h
  obtain ⟨z,hz⟩ := card_eq_one.mp
    (show (marks N (f i) \ (marks M i).image g).card = 1 by omega)
  have force (k : Fin 50) (nk : i ≠ k) (miss : hit M i k = 0) :
      N (f k) z = 1 ∧ z ≠ g j := by
    obtain ⟨t,_,s,r⟩ := p.plane.join (mem_univ _) (mem_univ _) (f.injective.ne nk)
    have out (l : Fin 50) : t ≠ g l := by
      intro eq
      rw [eq,old free size p] at s r
      have e := (meet_iff free 7 nk).mpr ⟨l,s,r⟩
      rw [W,ite_eq_right nk,miss] at e
      norm_num at e
    have e : t = z := by
      rw [←mem_singleton,←hz]
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,s⟩,?_⟩
      intro l
      obtain ⟨a,_,e⟩ := mem_image.mp l
      exact out a e.symm
    exact e ▸ (show N (f k) t = 1 ∧ t ≠ g j from ⟨r,out j⟩)
  obtain ⟨w,hz⟩ := force x a u
  exact hz (p.plane.free.rect (f.injective.ne ne) w (force y b v).1
    (p.keeps x j c) (p.keeps y j d))

end Fifty

namespace Hoffman
open Recovery
variable {γ δ : Type} [Fintype γ] [Fintype δ] {N : γ → δ → ℤ} {f : Fin 50 ↪ γ} {g : Fin 50 ↪ δ}

/-- Row 1 misses rows 2 and 26, which already meet in column 1. -/
theorem noCompletion (p : IntoPlane 7 array N f g) : False := by
  refine Fifty.obstruction free size 1 2 26 1 ?_ (by decide) (by decide) (by decide)
    ?_ ?_ (by decide) (by decide) p
  · rw [array,BitArray.row]; decide +kernel
  all_goals rw [array,BitArray.intersections]; decide +kernel

end Hoffman
end ZarRamsey
