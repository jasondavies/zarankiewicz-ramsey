module

public import ZarRamsey.Pencils

@[expose] public section

/-! Marks of a row and the corresponding family of lines. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey.OneSide
variable {α β : Type} [Fintype β] {M : α → β → ℤ} {q b t : ℤ}

def marks (M : α → β → ℤ) (i : α) := univ.filter fun x => M i x = 1

theorem marksSize (f : Free M) (i : α) : ((marks M i).card : ℤ) = deg M univ i := by
  rw [marks,←sum_boole,deg]
  exact sum_congr rfl fun x _ => by rcases f.bit i x with e|e <;> simp [e]

theorem overlap (f : Free M) {i j : α} (ne : i ≠ j) :
    (marks M i ∩ marks M j).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  simp only [marks,mem_inter,mem_filter,mem_univ,true_and] at hx hy
  exact f.rect ne hx.1 hx.2 hy.1 hy.2

theorem linesLinear (f : Free M) (A : Finset α) : Linear (A.image (marks M)) := by
  intro L hl K hk ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hl
  obtain ⟨j,_,rfl⟩ := mem_image.mp hk
  exact overlap f (fun h => ne (congrArg _ h))

theorem distinct (f : Free M) (A : Finset α) (a : ∀ i ∈ A, 1 < (marks M i).card) :
    Set.InjOn (marks M) A := by
  intro i hi j _ e
  by_contra ne
  have b := overlap f ne
  rw [←e,inter_self] at b
  exact (a i hi).not_ge b

end ZarRamsey.OneSide
