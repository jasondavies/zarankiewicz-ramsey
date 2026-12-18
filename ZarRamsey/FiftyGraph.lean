module

public import ZarRamsey.FiftyRows

@[expose] public section

/-! The Moore graph recovered from an extremal array at order seven. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey

namespace Fifty

open Recovery OneSide
open Sum (inl inr)

/-- A Moore graph of degree seven and diameter two. -/
structure Moore {V : Type} [Fintype V] (E : V → V → Prop) : Prop where
  order : Fintype.card V = 50
  symm : ∀ x y, E x y → E y x
  loopless : ∀ x, ¬E x x
  degree : ∀ x, (univ.filter (E x)).card = 7
  reach : ∀ x y, x ≠ y → ¬E x y → ∃ z, E x z ∧ E y z

variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ}
abbrev O (M : α → β → ℤ) := ↥(low M 7)
abbrev F (M : α → β → ℤ) := ↥(high M 7)
abbrev V (M : α → β → ℤ) := O M ⊕ F (swap M)

def edge (M : α → β → ℤ) : V M → V M → Prop
  | inl i, inl k => i.val ≠ k.val ∧ k.val ∈ part M 7 i.val
  | inl i, inr j => M i.val j.val = 1
  | inr j, inl i => M i.val j.val = 1
  | inr _, inr _ => False

theorem symm (x y : V M) (e : edge M x y) : edge M y x := by
  cases x <;> cases y <;> simp only [edge] at e ⊢
  · exact ⟨Ne.symm e.1,symPart e.2⟩
  all_goals exact e

variable (h : Tight M 7 2)
include h

theorem fullCard : Fintype.card (F M) = 15 := by
  have v := h.cardH
  norm_num at v
  rw [Fintype.card_coe]; exact_mod_cast v

theorem ordCard : Fintype.card (O M) = 35 := by
  rw [Fintype.card_coe]
  have v := splitCard M univ univ 7
  have u := h.cardH
  have w := h.na
  unfold low high at *
  norm_num [planeSize,side] at u v w
  omega

omit h [Fintype α] [Fintype β] in
private theorem countIn {S : Finset α} (p : ↥S → Prop) (r : α → Prop) [DecidablePred r]
    (l : ∀ i, p i ↔ r i.val) :
    ∑ i : ↥S, (if p i then 1 else 0 : ℕ) = (S.filter r).card := by
  rw [card_filter,←sum_attach S]
  apply sum_congr rfl
  intro i _
  simp only [l]

private theorem valence (x : V M) : (univ.filter (edge M x)).card = 7 := by
  rw [card_filter,Fintype.sum_sum_type]
  cases x with
  | inl i =>
    have a : ∑ k : O M, (if edge M (inl i) (inl k) then 1 else 0 : ℕ) =
        ((part M 7 i.val).erase i.val).card := by
      rw [countIn (fun k : O M => edge M (inl i) (inl k)) (fun x => i.val ≠ x ∧ x ∈ part M 7 i.val) (fun _ => Iff.rfl)]
      congr 1
      ext k
      simp only [mem_erase,mem_filter]
      exact ⟨fun t => ⟨Ne.symm t.2.1,t.2.2⟩,fun t => ⟨h.partLow t.2,Ne.symm t.1,t.2⟩⟩
    have b : ∑ j : F (swap M), (if edge M (inl i) (inr j) then 1 else 0 : ℕ) = 3 := by
      rw [countIn (fun j : F (swap M) => edge M (inl i) (inr j)) (fun j => M i.val j = 1) (fun _ => Iff.rfl)]
      have t := h.fullThrough i.property
      norm_num at t
      exact_mod_cast t
    rw [a,b,card_erase_of_mem (h.partSelf i.property),partFive h i.property]
  | inr j =>
    have a : ∑ i : O M, (if edge M (inr j) (inl i) then 1 else 0 : ℕ) = 7 := by
      rw [countIn (fun i : O M => edge M (inr j) (inl i)) (fun i => M i j.val = 1) (fun _ => Iff.rfl)]
      have b : (((low M 7).filter fun i => M i j.val = 1).card:ℤ) =
          deg (swap M) (low M 7) j.val := by
        rw [←sum_boole]
        exact sum_congr rfl fun i _ => by rcases h.free.bit i j.val with r|r <;> simp [swap,r]
      have c := splitSum M univ univ 7 (swap M j.val)
      change deg (swap M) (high M 7) j.val + deg (swap M) (low M 7) j.val =
        deg (swap M) univ j.val at c
      rw [h.flip.degrees,h.block,flag1 j.property] at c
      omega
    rw [a]
    simp [edge]

theorem paired (i : F M) : ∃! j : F (swap M), M i.val j.val = 1 := by
  let J := (high (swap M) 7).filter fun j => M i.val j = 1
  have eq : (J.card : ℤ) = (1:ℤ) := by
    have a : deg M (high (swap M) 7) i.val = 1 := by
      have b := h.flip.block i.val
      rw [show swap (swap M) = M from rfl,flag1 i.property] at b
      exact b
    unfold J
    refine Eq.trans ?_ a
    rw [←sum_boole]
    exact sum_congr rfl fun j _ => by rcases h.free.bit i.val j with r|r <;> simp [r]
  obtain ⟨j,t⟩ := card_eq_one.mp (show J.card = 1 by omega)
  obtain ⟨a,b⟩ := mem_filter.mp (show j ∈ J by simp [t])
  refine ⟨⟨j,a⟩,b,fun k e => Subtype.ext ?_⟩
  exact mem_singleton.mp (t ▸ (show k.val ∈ J from mem_filter.mpr ⟨k.property,e⟩))

private theorem cross (i : O M) (j : F (swap M)) (m : ¬M i.val j.val = 1) :
    ∃ z, edge M (inl i) z ∧ edge M (inr j) z := by
  obtain ⟨x,⟨t,b⟩,_⟩ := (h.fullTest j.property).unique h.free (h.ordinaryLow i.property)
  exact ⟨inl ⟨x,h.partLow t⟩,⟨by rintro e; exact m (e.symm ▸ b),t⟩,b⟩

theorem recovered (ban : ¬ContainsPlane 7 2) : Moore (edge M) := by
  refine ⟨?_,symm,?_,valence h,?_⟩
  · unfold V; rw [Fintype.card_sum,ordCard h,fullCard h.flip]
  · rintro (i|j)
    · exact fun e => e.1 rfl
    · exact id
  rintro (i|j) (k|l) ne off
  · have d : i.val ≠ k.val := fun e => ne (congrArg inl (Subtype.ext e))
    have notIn : k.val ∉ part M 7 i.val := fun e => off ⟨d,e⟩
    have w : W M 7 i.val k.val = 0 :=
      (h.wbit _ _).resolve_right fun e => notIn (memPart.mpr e)
    obtain ⟨j,a,b⟩ := (meet_iff h.free 7 d).mp w
    by_cases m : 7 < deg (swap M) univ j
    · exact ⟨inr ⟨j,mem_filter.mpr ⟨mem_univ _,m⟩⟩,a,b⟩
    have t := lightPair h i.property (noCluster h ban i.property) k.property
      (Ne.symm d) (mem_filter.mpr ⟨mem_univ _,m⟩) a b
    obtain ⟨x,hx⟩ := (mem_filter.mp t).2
    obtain ⟨u,v⟩ := mem_inter.mp hx
    refine ⟨inl ⟨x,h.partLow u⟩,⟨?_,u⟩,⟨?_,v⟩⟩
    · rintro rfl; exact notIn (symPart v)
    · rintro rfl; exact notIn u
  · exact cross h i l off
  · obtain ⟨z,a,b⟩ := cross h k j off
    exact ⟨z,b,a⟩
  · have d : j.val ≠ l.val := fun e => ne (congrArg inr (Subtype.ext e))
    obtain ⟨x,a,b⟩ := (meet_iff h.free.flip 7 d).mp (h.flip.wzero _ _ (flag1 j.property))
    have lo : x ∈ low M 7 := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro v
      exact ne (congrArg inr ((paired h ⟨x,mem_filter.mpr ⟨mem_univ _,v⟩⟩).unique
        (y₁ := j) (y₂ := l) a b))
    exact ⟨inl ⟨x,lo⟩,a,b⟩

end Fifty
end ZarRamsey
