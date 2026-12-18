module

public import ZarRamsey.Johnson

@[expose] public section

/-! Coordinatising the recovered graph. The only graph theorem needed
as an input is given as a proposition on arbitrary Moore graphs. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey

namespace Fifty
open Johnson Recovery
open Sum (inl inr)

def letters (p : Equiv.Perm Letter) : Equiv.Perm Triple :=
  p.finsetCongr.subtypeEquiv fun x => by
    change x.card = 3 ↔ (x.map p.toEmbedding).card = 3
    rw [card_map]

/-- A model for the graph with its distinguished independent set.
H records just the incidences between triples and the independent set. -/
structure Tags {X Y : Type} (G : X ⊕ Y → X ⊕ Y → Prop) (H : Triple → Fin 15 → Prop) where
  row : X ≃ Triple
  col : Y ≃ Fin 15
  pair : ∀ x y, G (inl x) (inl y) ↔ Disjoint (row x).val (row y).val
  cross : ∀ x y, G (inl x) (inr y) ↔ H (row x) (col y)

/-- The classical facts of Hoffman–Singleton and Brouwer used in Appendix A.
All Moore graphs with a specified 15-coclique have the same triple model,
and the stabiliser acts transitively on the seven letters. -/
def MooreLabelling : Prop :=
  ∃ H : Triple → Fin 15 → Prop,
    (∀ {X Y : Type} [Fintype X] [Fintype Y] {G : X ⊕ Y → X ⊕ Y → Prop},
      Moore G → Fintype.card Y = 15 → (∀ y z, ¬G (inr y) (inr z)) → Nonempty (Tags G H)) ∧
    ∀ z : Letter, ∃ (p : Equiv.Perm Letter) (v : Equiv.Perm (Fin 15)),
      p z = 0 ∧ ∀ a j, H a j ↔ H (letters p a) (v j)

variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {H : Triple → Fin 15 → Prop}

def Tags.change {X Y : Type} {G : X ⊕ Y → X ⊕ Y → Prop}
    (l : Tags G H) (p : Equiv.Perm Letter) (v : Equiv.Perm (Fin 15))
    (inv : ∀ a j, H a j ↔ H (letters p a) (v j)) : Tags G H where
  row := l.row.trans (letters p)
  col := l.col.trans v
  pair := fun x y => (l.pair x y).trans (disjoint_map p.toEmbedding).symm
  cross := fun i j => (l.cross i j).trans (inv _ _)

abbrev Columns (M : α → β → ℤ) := O (swap M)
abbrev Labels (M : α → β → ℤ) (H : Triple → Fin 15 → Prop) := Tags (edge M) H

def block (l : Labels M H) (j : Columns M) : Block :=
  (univ.filter fun i : O M => M i.val j.val = 1).image fun i => (l.row i).val

theorem inBlock (l : Labels M H) (j : Columns M) (i : O M) :
    (l.row i).val ∈ block l j ↔ M i.val j.val = 1 := by
  constructor
  · intro h
    obtain ⟨x,u,e⟩ := mem_image.mp h
    have eq := l.row.injective (Subtype.ext e)
    exact eq ▸ (mem_filter.mp u).2
  · exact fun h => mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem isTriple {l : Labels M H} {j : Columns M} {t} (m : t ∈ block l j) :
    t.card = 3 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp m
  exact (l.row x).property

private theorem two {a b c : Set7} (ca : a.card = 3) (cb : b.card = 3)
    (cc : c.card = 3) (ne : a ≠ b) (u : Disjoint a c) (v : Disjoint b c) :
    (a ∩ b).card = 2 := by
  have sub : a ∪ b ⊆ cᶜ := by
    intro x hx
    exact mem_compl.mpr ((mem_union.mp hx).elim
      (fun m => disjoint_left.mp u m) (fun m => disjoint_left.mp v m))
  have hi := card_le_card sub
  rw [card_compl,Fintype.card_fin] at hi
  have lo : (a ∩ b).card < a.card := card_lt_card
    ⟨inter_subset_left,fun h => ne (eq_of_subset_of_card_le
      (Subset.trans h inter_subset_right) (by omega))⟩
  have := card_union_add_card_inter a b
  omega

variable (h : Tight M 7 2)
include h

theorem blockSize (l : Labels M H) (j : Columns M) : (block l j).card = 4 := by
  have inj : Injective (fun i => (l.row i).val) :=
    fun _ _ e => l.row.injective (Subtype.ext e)
  have t : deg (swap M) (low M 7) j.val = 4 := h.lightdeg _ (flag0 j.property)
  rw [block,card_image_of_injective _ inj,card_filter]
  change ∑ x ∈ (low M 7).attach, (if M x.val j.val = 1 then 1 else 0 : ℕ) = _
  rw [sum_attach _ (fun i => if M i j.val = 1 then 1 else 0)]
  have w : (∑ i ∈ low M 7, (if M i j.val = 1 then 1 else 0 : ℤ)) = 4 := by
    exact Eq.trans (sum_congr rfl fun i _ => by
      rcases h.free.bit i j.val with r|r <;> simp [swap,r]) t
  exact_mod_cast w

theorem partition (ban : ¬ContainsPlane 7 2) (l : Labels M H) : Partition (block l) := by
  refine ⟨blockSize h l,fun _ _ m => isTriple m,?_,?_⟩
  · intro j a u b v ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp u
    obtain ⟨y,hy,rfl⟩ := mem_image.mp v
    have d : y.val ≠ i.val := fun e => ne (congrArg (fun i => (l.row i).val)
      (Subtype.ext e.symm))
    have t := lightPair h i.property (noCluster h ban i.property) y.property d j.property
      (mem_filter.mp hi).2 (mem_filter.mp hy).2
    obtain ⟨x,hx⟩ := (mem_filter.mp t).2
    obtain ⟨p,q⟩ := mem_inter.mp hx
    let z : O M := ⟨x,h.partLow p⟩
    have off := (mem_sdiff.mp (mem_filter.mp t).1).2
    refine two (l.row i).property (l.row y).property (l.row z).property ne
      ((l.pair i z).mp ⟨?_,p⟩) ((l.pair y z).mp ⟨?_,q⟩)
    · exact fun r => off (symPart (r.symm ▸ q : i.val ∈ part M 7 y.val))
    · exact fun r => off (r.symm ▸ p)
  · intro a b ca cb two
    obtain ⟨i,ei⟩ := l.row.surjective ⟨a,ca⟩
    obtain ⟨y,ey⟩ := l.row.surjective ⟨b,cb⟩
    have ne : i.val ≠ y.val := by
      intro e
      have r : a = b := congrArg Subtype.val (ei.symm.trans
        ((congrArg l.row (Subtype.ext e)).trans ey))
      rw [r,inter_self,cb] at two
      contradiction
    have size : (a ∪ b)ᶜ.card = 3 := by
      rw [card_compl,Fintype.card_fin]
      have := card_union_add_card_inter a b
      omega
    obtain ⟨x,ex⟩ := l.row.surjective ⟨(a ∪ b)ᶜ,size⟩
    have dis : Disjoint (a ∪ b) (a ∪ b)ᶜ := disjoint_left.mpr fun _ t m => mem_compl.mp m t
    obtain ⟨u,v⟩ := disjoint_union_left.mp dis
    have ax := (l.pair i x).mpr (by rw [ei,ex]; exact u)
    have bx := (l.pair y x).mpr (by rw [ey,ex]; exact v)
    have off : y.val ∉ part M 7 i.val := by
      intro m
      have d := (l.pair i y).mp ⟨ne,m⟩
      rw [ei,ey] at d
      have e : a ∩ b = ∅ := disjoint_iff_inter_eq_empty.mp d
      rw [e,card_empty] at two
      contradiction
    obtain ⟨j,hj,s,t⟩ := h.targetMeets (i := i.val) (y := y.val)
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨y.property,off⟩,⟨x.val,mem_inter.mpr ⟨ax.2,bx.2⟩⟩⟩)
    have q (k : Columns M) : (a ∈ block l k ∧ b ∈ block l k) ↔
        M i.val k.val = 1 ∧ M y.val k.val = 1 := by
      rw [←inBlock l k i,←inBlock l k y,ei,ey]
    exact ⟨⟨j,hj⟩,(q _).mpr ⟨s,t⟩,fun k m => Subtype.ext
      (h.free.rect ne ((q k).mp m).1 ((q k).mp m).2 s t)⟩

theorem topIff (l : Labels M H) (j : Columns M) {d : Set7} (sz : d.card = 4) :
    block l j = top d ↔ ∀ i : O M, M i.val j.val = 1 → (l.row i).val ⊆ d := by
  constructor
  · intro a i m
    have z := (inBlock l j i).mpr m
    rw [a] at z
    exact (mem_powersetCard.mp z).1
  · intro u
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact mem_powersetCard.mpr ⟨u i (mem_filter.mp hi).2,(l.row i).property⟩
    rw [blockSize h,top,card_powersetCard,sz]; decide

omit h in
def normal (l : Labels M H) (second : Bool) :=
  ∀ d : Set7, d.card = 4 → ((∀ j, block l j ≠ top d) ↔ second = true ∧ (0:Letter) ∉ d)

/-- Only one letter needs to be normalised in the second case. -/
theorem normalise (ban : ¬ContainsPlane 7 2) (l : Labels M H)
    (move : ∀ z : Letter, ∃ (p : Equiv.Perm Letter) (v : Equiv.Perm (Fin 15)),
      p z = 0 ∧ ∀ a j, H a j ↔ H (letters p a) (v j)) :
    ∃ (l' : Labels M H) (b : Bool), normal l' b := by
  rcases (partition h ban l).dichotomy with all|⟨z,bad⟩
  · refine ⟨l,false,?_⟩
    intro d sd
    obtain ⟨j,e⟩ := all d sd
    exact iff_of_false (fun u => u j e) (by simp)
  obtain ⟨p,v,u,w⟩ := move z
  let L := l.change p v w
  refine ⟨L,true,?_⟩
  intro t st
  obtain ⟨d,rfl⟩ := p.finsetCongr.surjective t
  change (d.map p.toEmbedding).card = 4 at st
  have sd : d.card = 4 := (card_map _).symm.trans st
  have eq (j) : block L j = top (d.map p.toEmbedding) ↔ block l j = top d := by
    rw [topIff h L j st,topIff h l j sd]
    exact forall_congr' (fun i => imp_congr_right (fun _ => map_subset_map))
  change (∀ j, block L j ≠ top (d.map p.toEmbedding)) ↔ _
  have mem : (0:Letter) ∈ p.finsetCongr d ↔ z ∈ d := by
    change (0:Letter) ∈ d.map p.toEmbedding ↔ _
    rw [←u]
    exact Finset.mem_map' p.toEmbedding
  simp only [ne_eq,eq,mem,true_and,bad d sd]

end Fifty
end ZarRamsey
