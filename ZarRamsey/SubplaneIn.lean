module

public import ZarRamsey.Unique
public import ZarRamsey.Subfield
public import ZarRamsey.Recognition

@[expose] public section

/-! A completion at the subplane bound forces an embedded subplane,
even at q = 7 where the counting argument alone does not force a completion. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey

open Sum (inl inr)
open Recovery
variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  {M : α → β → ℤ} {N : γ → δ → ℤ} {f : α ↪ γ} {g : β ↪ δ} {q s : ℤ}

private def splitOld (e : α ↪ γ) : α ⊕ {x // x ∉ Set.range e} ≃ γ :=
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range e))

theorem insertedPlane {R : α ⊕ γ → β ⊕ δ → ℤ} (p : Plane q R univ univ)
    (t : Plane s (fun x y => R (inr x) (inr y)) univ univ) : ContainsPlane q s := by
  let a : γ → α ⊕ γ := inr
  let b : δ → β ⊕ δ := inr
  have ia : Injective a := fun _ _ h => Sum.inr.inj h
  have ib : Injective b := fun _ _ h => Sum.inr.inj h
  refine ⟨_,_,_,_,univ.image a,_,univ.image b,p,?_,subset_univ _,subset_univ _⟩
  refine ⟨p.free,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ ia]; exact t.rows
  · rw [card_image_of_injective _ ib]; exact t.cols
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [deg,sum_image ib.injOn]; exact t.row x hx
  · intro j hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    rw [deg,sum_image ia.injOn]; exact t.col y hy

theorem Tight.contains (h : Tight M q s) (p : IntoPlane q M N f g) : ContainsPlane q s := by
  let X := {x // x ∉ Set.range f}
  let Y := {y // y ∉ Set.range g}
  let i : α ⊕ X ≃ γ := splitOld f
  let j : β ⊕ Y ≃ δ := splitOld g
  let L : γ → β ⊕ Y → ℤ := fun x y => N x (j y)
  let v : β ↪ β ⊕ Y := ⟨inl,fun _ _ e => Sum.inl.inj e⟩
  have k : IntoPlane q M L f v := ⟨p.permute j,fun x y e => p.keeps x y e⟩
  have z : Plane q (fun x y => N (i x) (j y)) univ univ := (k.flip.permute i).flip
  exact insertedPlane z (h.forcedSubplane z (fun x y e => p.keeps x y e)).sub

end ZarRamsey
