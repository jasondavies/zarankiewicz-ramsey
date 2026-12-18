module

public import ZarRamsey.Recognition

@[expose] public section

/-! Four deletions at order two leave the edges of a triangle. Append
three distinct private columns and one column avoiding all old rows. -/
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

structure Triangle (M : α → β → ℤ) : Prop where
  free : Free M
  rows : Fintype.card α = 3
  cols : Fintype.card β = 3
  total : 6 ≤ mass M univ univ

namespace Triangle

abbrev Labels (α β : Type) := Option (β ⊕ α)

def add (M : α → β → ℤ) (i : α) : Labels α β → ℤ
  | some (inl j) => M i j
  | some (inr x) => if i = x then 1 else 0
  | none => 0

local instance : DecidableEq (Labels α β) := Classical.typeDecidableEq _

variable (h : Triangle M)
include h

theorem flip : Triangle (swap M) :=
  ⟨h.free.flip,h.cols,h.rows,by rw [←turn M]; exact h.total⟩

theorem degree (i : α) : deg M univ i = 2 := by
  have w := h.free.flip.cross univ (Subset.refl univ)
  have t : ∑ i, (deg M univ i-2)^2 ≤ 0 := by
    have e (d : ℤ) : (d-2)^2 = d*(d-1)-3*d+4 := by ring
    simp only [e,sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,
      card_univ,h.rows]
    rw [←mass]
    rw [card_univ,h.cols,show swap (swap M) = M by rfl] at w
    norm_num at w ⊢
    linarith only [h.total,w]
  have v := le_antisymm t (sum_nonneg fun _ _ => sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp v i (mem_univ _)))

theorem meet (i x : α) : ∃ j, M i j = 1 ∧ M x j = 1 := by
  have d := card_union_add_card_inter (marks M i) (marks M x)
  have e := card_le_univ (marks M i ∪ marks M x)
  have a := (marksSize h.free i).trans (h.degree i)
  have b := (marksSize h.free x).trans (h.degree x)
  have := h.cols
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (marks M i ∩ marks M x).card by omega)
  exact ⟨j,(mem_filter.mp (mem_inter.mp hj).1).2,(mem_filter.mp (mem_inter.mp hj).2).2⟩

omit h [Fintype α] [Fintype β] in
theorem shared (ne : i ≠ x) (y : Labels α β) (a : add M i y = 1) (b : add M x y = 1) :
    ∃ j, y = some (inl j) := by
  rcases y with _|j|u
  · simp [add] at a
  · exact ⟨j,rfl⟩
  · simp [add] at a b
    exact (ne (a.trans b.symm)).elim

theorem linear : Free (add M) := by
  refine ⟨?_,?_⟩
  · rintro i (_|j|x)
    · exact Or.inl rfl
    · exact h.free.bit i _
    · simp [add]; tauto
  intro i x y z ne a b u v
  obtain ⟨j,rfl⟩ := shared ne y a b
  obtain ⟨k,rfl⟩ := shared ne z u v
  exact congrArg (fun j => some (inl j)) (h.free.rect (j := j) (j' := k) ne a b u v)

theorem three (i) : (marks (add M) i).card = 3 := by
  have e := marksSize h.linear i
  rw [deg,Fintype.sum_option,Fintype.sum_sum_type] at e
  simp only [add,sum_ite_eq,mem_univ,ite_true] at e
  rw [←deg,h.degree] at e
  omega

theorem inj : Set.InjOn (marks (add M)) ↑(univ : Finset α) :=
  distinct h.linear univ (fun i _ => by rw [h.three]; decide)

def lines (M : α → β → ℤ) := univ.image (marks (add M))

theorem retained : Retained 2 4 (add M) univ := by
  refine ⟨h.linear,⟨by decide,?_,?_,?_,linesLinear h.linear _⟩,?_,by simp,?_⟩
  · rw [Fintype.card_option,Fintype.card_sum,h.rows,h.cols]; decide
  · have e := card_image_of_injOn h.inj
    rw [card_univ,h.rows] at e
    exact (congrArg (fun n : ℕ => (n : ℤ)) e).trans (by decide)
  · intro L hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    rw [h.three]; decide
  · intro i; rw [h.three]; decide
  intro i x _
  rw [h.three,h.three]; decide

theorem intersects : Intersecting (lines M) := by
  intro L hl K hk d
  obtain ⟨i,_,rfl⟩ := mem_image.mp hl
  obtain ⟨x,_,rfl⟩ := mem_image.mp hk
  obtain ⟨j,a,b⟩ := h.meet i x
  exact disjoint_left.mp d (mem_filter.mpr ⟨mem_univ (some (inl j)),a⟩)
    (mem_filter.mpr ⟨mem_univ _,b⟩)

theorem point (j : β) : defect 2 (lines M) (some (inl j)) = 1 := by
  have eq : ((pencil (lines M) (some (inl j))).card : ℤ) = deg (swap M) univ j := by
    rw [pencil,←sum_boole,lines,sum_image h.inj]
    apply sum_congr rfl
    intro i _
    have v : some (inl j) ∈ marks (add M) i ↔ M i j = 1 :=
      ⟨fun a => (mem_filter.mp a).2,fun a => mem_filter.mpr ⟨mem_univ _,a⟩⟩
    rcases h.free.bit i j with z|z
    · exact (ite_eq_right (fun a => zero_ne_one (z.symm.trans (v.mp a)))).trans z.symm
    exact (ite_eq_left (v.mpr z)).trans z.symm
  rw [defect,eq,h.flip.degree]; decide

theorem complete : ∃! T, Core 2 0 T ∧ lines M ⊆ T := by
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card β by rw [h.cols]; decide)
  have p : Core 2 4 (lines M) := h.retained.core
  obtain ⟨g,t⟩ := p.addLine h.intersects (h.point j)
  obtain ⟨T,⟨v,s⟩,u⟩ := g.intersectingCompletion (by decide) (by decide) t
  refine ⟨T,⟨v,Subset.trans (subset_insert _ _) s⟩,?_⟩
  rintro U ⟨w,k⟩
  exact u U ⟨w,insert_subset (p.forcedMem (h.point j) w k) k⟩

theorem fixed (p : IntoPlane 2 M N f g) (a : N (f i) (g j) = 1) : M i j = 1 := by
  obtain ⟨x,_,z⟩ := exists_ne_zero_of_sum_ne_zero ((h.flip.degree j).trans_ne (by decide))
  have b := (h.free.bit x j).resolve_left z
  by_cases ne : x = i
  · exact ne ▸ b
  obtain ⟨k,u,v⟩ := h.meet x i
  have eq := g.injective (p.plane.free.rect (f.injective.ne ne)
    (p.keeps x j b) a (p.keeps x k u) (p.keeps i k v))
  exact eq.symm ▸ v

theorem privateColumn (p : IntoPlane 2 M N f g) (i : α) :
    ∃ y, (∀ j, y ≠ g j) ∧ N (f i) y = 1 ∧
      ∀ z, (∀ j, z ≠ g j) → N (f i) z = 1 → z = y := by
  have e := p.extra h.free i
  rw [loss,h.degree] at e
  obtain ⟨y,eq⟩ := card_eq_one.mp (show (marks N (f i) \ (marks M i).image g).card = 1 by omega)
  have hy := mem_sdiff.mp (show y ∈ marks N (f i) \ (marks M i).image g by simp [eq])
  have a := (mem_filter.mp hy.1).2
  refine ⟨y,?_,a,?_⟩
  · intro j
    rintro rfl
    exact hy.2 (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h.fixed p a⟩))
  intro z out b
  rw [←mem_singleton,←eq]
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,b⟩,?_⟩
  rintro c
  obtain ⟨j,_,e⟩ := mem_image.mp c
  exact out j e.symm

omit h [Fintype α] [Fintype β] in
theorem lastColumn {S : Type} [Fintype S] (r : S → δ) (u : Injective r)
    (sz : Fintype.card δ = Fintype.card S + 1) :
    ∃! τ : Option S ≃ δ, ∀ x, τ (some x) = r x := by
  let C := univ \ univ.image r
  have n : C.card = 1 := by
    unfold C
    rw [card_sdiff_of_subset (subset_univ _),
      card_image_of_injective _ u,card_univ,card_univ,sz]
    omega
  obtain ⟨z,eq⟩ := card_eq_one.mp n
  have out (y) : z ≠ r y := by
    intro a
    have t : z ∈ C := by simp [eq]
    exact (mem_sdiff.mp t).2 (mem_image.mpr ⟨y,mem_univ _,a.symm⟩)
  let τ := fun x : Option S => x.elim z r
  have bij : Bijective τ := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by rw [Fintype.card_option,sz]⟩
    rintro (_|x) (_|y) e
    · rfl
    · exact (out y e).elim
    · exact (out x e.symm).elim
    exact congrArg some (u e)
  refine ⟨Equiv.ofBijective τ bij,fun _ => rfl,?_⟩
  rintro σ h
  apply Equiv.ext
  rintro (_|x)
  · change σ none = z
    rw [←mem_singleton,←eq]
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rintro t
    obtain ⟨x,_,a⟩ := mem_image.mp t
    rw [←h] at a
    cases σ.injective a
  exact h x

theorem align (p : IntoPlane 2 M N f g) :
    ∃! τ : Labels α β ≃ δ, (∀ j, τ (some (inl j)) = g j) ∧
      ∀ i y, add M i y = 1 → N (f i) (τ y) = 1 := by
  choose col out mark uniq using h.privateColumn p
  let r : β ⊕ α → δ := Sum.elim g col
  have u : Injective r := by
    rintro (j|i) (k|x) e
    · exact congrArg inl (g.injective e)
    · exact (out x j e.symm).elim
    · exact (out i k e).elim
    change col i = col x at e
    by_cases ne : i = x
    · exact congrArg inr ne
    obtain ⟨z,a,b⟩ := h.meet i x
    exact (out i z (p.plane.free.rect (f.injective.ne ne) (mark i) (e.symm ▸ mark x)
      (p.keeps i z a) (p.keeps x z b))).elim
  have sz : Fintype.card δ = Fintype.card (β ⊕ α)+1 := by
    have n := p.plane.cols
    rw [card_univ,planeSize] at n
    rw [Fintype.card_sum,h.rows,h.cols]; omega
  obtain ⟨τ,a,b⟩ := lastColumn r u sz
  refine ⟨τ,⟨fun j => a (inl j),?_⟩,?_⟩
  · rintro i (_|j|x) e
    · simp [add] at e
    · rw [a]; exact p.keeps i j e
    · simp [add] at e
      subst x; rw [a]; exact mark i
  · rintro σ ⟨s,t⟩
    apply b
    rintro (j|i)
    · exact s j
    exact uniq i _ (fun j e => by rw [←s j] at e; cases σ.injective e)
      (t i (some (inr i)) (by simp [add]))

theorem unique : UniqueCompletion 2 M :=
  recogniseColumns (R := add M) ⟨fun j => some (inl j),fun _ _ e => Sum.inl.inj (Option.some.inj e)⟩
    (fun _ _ e => e) (fun _ _ _ p => h.align p) h.retained h.complete

end Triangle
end ZarRamsey.Recovery
