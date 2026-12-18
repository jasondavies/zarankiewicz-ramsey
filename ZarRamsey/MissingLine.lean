module

public import ZarRamsey.Pencils

@[expose] public section

/-! A point of defect one determines the missing line. -/
open Finset
open scoped Classical
noncomputable section
namespace ZarRamsey.OneSide

variable {β : Type} [Fintype β] {F : Finset (Finset β)} {L K : Finset β}
  {x y : β} {q r : ℤ}

def forced (F : Finset (Finset β)) (x : β) := univ \ covered F x

theorem mem_forced (F : Finset (Finset β)) (x : β) : x ∈ forced F x :=
  mem_sdiff.mpr ⟨mem_univ _,missSelf _ _⟩

theorem not_joined (h : y ∈ forced F x) (hl : L ∈ F) (hx : x ∈ L) (hy : y ∈ L) :
    y = x := by
  by_contra ne
  exact (mem_sdiff.mp h).2 (mem_biUnion.mpr
    ⟨L,mem_filter.mpr ⟨hl,hx⟩,mem_erase.mpr ⟨ne,hy⟩⟩)

theorem forced_symm (h : y ∈ forced F x) : x ∈ forced F y := by
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro a
  obtain ⟨L,hl,hx⟩ := mem_biUnion.mp a
  obtain ⟨b,c⟩ := mem_filter.mp hl
  exact (mem_erase.mp hx).1 (not_joined h b (mem_erase.mp hx).2 c).symm

namespace Core
variable (g : Core q r F)
include g

theorem outside (x : β) : ((forced F x).card : ℤ) = q*defect q F x+1 := by
  have c := g.linear.coverSize x
  rw [sum_congr rfl (g := fun _ => q) (fun L hl => by
    rw [g.length _ (mem_filter.mp hl).1]; ring),sum_const,nsmul_eq_mul] at c
  rw [forced,card_sdiff_of_subset (subset_univ _),Nat.cast_sub (card_le_card (subset_univ _)),
    card_univ,g.points,planeSize,defect]
  linarith only [c]

theorem forcedSize (a : defect q F x = 1) : ((forced F x).card : ℤ) = q+1 := by
  rw [g.outside,a,mul_one]

end Core
end ZarRamsey.OneSide
