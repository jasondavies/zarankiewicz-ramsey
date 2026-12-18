module

public import ZarRamsey.PlaneBlocks

@[expose] public section

/-! Equality after embedding in a projective plane. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey.Recovery
open OneSide
variable {q b c t K : ℤ}
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {i x : α} {j : β}

open Sum (inl inr)
variable {γ δ : Type} [Fintype γ] [Fintype δ]
  {N : γ → δ → ℤ} {f : α ↪ γ} {g : β ↪ δ}

variable {e : ℤ}

def outside (f : α ↪ γ) := univ \ univ.image f

theorem outsideCard (f : α ↪ γ) (sz : (Fintype.card γ : ℤ) = planeSize q)
    (a : (Fintype.card α : ℤ) = side q b) : ((outside f).card : ℤ) = b := by
  have t := card_le_card (subset_univ (univ.image f))
  rw [card_image_of_injective _ f.injective,card_univ,card_univ] at t
  rw [outside,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ f.injective,
    card_univ,card_univ,Nat.cast_sub t,sz,a]
  unfold side planeSize; ring

namespace IntoPlane
variable (p : IntoPlane q M N f g)
include p

theorem block (a : (Fintype.card α : ℤ) = side q b) (v : (Fintype.card β : ℤ) = side q c) :
    Block q b c (mass N (outside f) (outside g)) :=
  ⟨γ,δ,N,univ,_,univ,_,p.plane,subset_univ _,subset_univ _,
    outsideCard f (by simpa using p.plane.rows) a, outsideCard g (by simpa using p.plane.cols) v,rfl⟩

theorem cost (a : (Fintype.card α : ℤ) = side q b) (v : (Fintype.card β : ℤ) = side q c) :
    ∑ i, ∑ j, (N (f i) (g j)-M i j) =
      baseline q b c + mass N (outside f) (outside g) - mass M univ univ := by
  have h := countRemainder p.plane (subset_univ (outside f)) (subset_univ (outside g))
    (outsideCard f (by simpa using p.plane.rows) a)
    (outsideCard g (by simpa using p.plane.cols) v)
  have z {A : Type} [Fintype A] (T : Finset A) : univ \ (univ \ T) = T := by ext; simp
  rw [outside,outside,z,z,mass,sum_image f.injective.injOn] at h
  simp only [deg,sum_image g.injective.injOn] at h
  simp only [sum_sub_distrib,h]
  rfl

omit [Fintype α] [Fintype β] in
theorem monotone (u : Free M) (i : α) (j : β) : 0 ≤ N (f i) (g j)-M i j := by
  rcases u.bit i j with h|h
  · rw [h,sub_zero]; exact p.plane.free.nonneg _ _
  rw [p.keeps i j h,h,sub_self]

theorem dense (u : Free M) (a : (Fintype.card α : ℤ) = side q b)
    (v : (Fintype.card β : ℤ) = side q c) :
    mass M univ univ ≤ baseline q b c + mass N (outside f) (outside g) := by
  rw [←sub_nonneg,←p.cost a v]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => p.monotone u i j

theorem exact (u : Free M) (a : (Fintype.card α : ℤ) = side q b)
    (v : (Fintype.card β : ℤ) = side q c) (h : Best q b c e)
    (eq : mass M univ univ = baseline q b c+e) :
    mass N (outside f) (outside g) = e ∧ ∀ i j, N (f i) (g j) = M i j := by
  have w : mass N (outside f) (outside g) = e := by
    have := h.2 _ (p.block a v)
    have := p.dense u a v
    omega
  have z := p.cost a v
  rw [eq,w,sub_self] at z
  refine ⟨w,fun i j => sub_eq_zero.mp ?_⟩
  have t := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ =>
    sum_nonneg (s := univ) (fun j _ => p.monotone u i j))).mp z i (mem_univ i)
  exact (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ =>
    p.monotone u i j)).mp t j (mem_univ j)

end IntoPlane

end ZarRamsey.Recovery
