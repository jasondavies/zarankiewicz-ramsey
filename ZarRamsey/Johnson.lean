module

public import ZarRamsey.FiftyGraph

@[expose] public section

/-! Edge partitions of J(7,3) into four-cliques. Every part is either
the set of triples in a four-set, or four triples through a pair. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey

namespace Johnson

abbrev Letter := Fin 7
abbrev Set7 := Finset Letter
abbrev Block := Finset Set7
abbrev Triple := {a : Set7 // a.card = 3}

def top (d : Set7) := d.powersetCard 3
def cone (p d : Set7) := (d \ p).image (fun t => insert t p)
def star (p : Set7) (z : Letter) := cone p (univ.erase z)

variable {p d a b : Set7} {z : Letter}

private theorem adds (p d : Set7) :
    Set.InjOn (fun t => insert t p) ↑(d \ p) := by
  intro t ht u _ e
  change insert t p = insert u p at e
  have w : t ∈ insert u p := e ▸ (mem_insert_self t p)
  exact (mem_insert.mp w).resolve_right (mem_sdiff.mp ht).2

theorem coneSize (sub : p ⊆ d) : (cone p d).card = d.card - p.card := by
  rw [cone,card_image_of_injOn (adds p d),card_sdiff_of_subset sub]

theorem memCone (sz : p.card = 2) (sub : p ⊆ d) :
    a ∈ cone p d ↔ p ⊆ a ∧ a ⊆ d ∧ a.card = 3 := by
  constructor
  · intro m
    obtain ⟨t,h,rfl⟩ := mem_image.mp m
    obtain ⟨u,v⟩ := mem_sdiff.mp h
    exact ⟨subset_insert _ _,insert_subset u sub,by rw [card_insert_of_notMem v,sz]⟩
  · rintro ⟨x,y,c⟩
    obtain ⟨t,e⟩ := card_eq_one.mp (show (a \ p).card = 1 by
      rw [card_sdiff_of_subset x,c,sz])
    obtain ⟨t1,t2⟩ := mem_sdiff.mp (show t ∈ a \ p by simp [e])
    refine mem_image.mpr ⟨t,mem_sdiff.mpr ⟨y t1,t2⟩,?_⟩
    exact eq_of_subset_of_card_le (insert_subset t1 x) (by rw [card_insert_of_notMem t2,c,sz])

theorem inStar (sz : p.card = 2) (out : z ∉ p) :
    a ∈ star p z ↔ p ⊆ a ∧ z ∉ a ∧ a.card = 3 := by
  have sub (x : Set7) : x ⊆ univ.erase z ↔ z ∉ x := by
    simp [subset_iff]
  rw [star,memCone sz ((sub p).mpr out),sub]

/-- Four triples containing a given pair omit exactly one of the five
possible third elements. -/
theorem isStar {S : Block} (size : S.card = 4) (sz : p.card = 2)
    (all : ∀ a ∈ S, p ⊆ a ∧ a.card = 3) : ∃ z ∉ p, S = star p z := by
  let T := cone p univ
  have inc : S ⊆ T := by
    intro x hx
    exact (memCone sz (subset_univ _)).mpr ⟨(all x hx).1,subset_univ _,(all x hx).2⟩
  have n : T.card = 5 := by simp [T,coneSize (subset_univ _),sz]
  obtain ⟨m,e⟩ := card_eq_one.mp
    (show (T \ S).card = 1 by rw [card_sdiff_of_subset inc,n,size])
  have mt : m ∈ T := (mem_sdiff.mp (show m ∈ T \ S by simp [e])).1
  obtain ⟨z,hz,rfl⟩ := mem_image.mp mt
  have out := (mem_sdiff.mp hz).2
  refine ⟨z,out,?_⟩
  have sub : p ⊆ univ.erase z := by
    intro x hx
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩
  symm
  apply eq_of_subset_of_card_le _ (by rw [size,star,coneSize sub,sz,card_erase_of_mem (mem_univ _)]; decide)
  intro a ha
  obtain ⟨pa,za,ca⟩ := (inStar sz out).mp ha
  by_contra no
  have aT : a ∈ T := (memCone sz (subset_univ _)).mpr ⟨pa,subset_univ _,ca⟩
  have r := mem_singleton.mp (e ▸ (show a ∈ T \ S from mem_sdiff.mpr ⟨aT,no⟩))
  exact za (r.symm ▸ mem_insert_self z p)

/-- In a clique with two members a and b, a member outside their
union meets that union in exactly a ∩ b. -/
theorem outside {x : Set7} (cx : x.card = 3) (ca : (x ∩ a).card = 2)
    (cb : (x ∩ b).card = 2) (cab : (a ∩ b).card = 2)
    (no : ¬x ⊆ a ∪ b) : x ∩ (a ∪ b) = a ∩ b := by
  have v := card_union_add_card_inter (x ∩ a) (x ∩ b)
  rw [←inter_union_distrib_left,show x ∩ a ∩ (x ∩ b) = x ∩ (a ∩ b) by
    ext; simp; tauto] at v
  have u : (x ∩ (a ∪ b)).card < x.card :=
    card_lt_card ⟨inter_subset_left,fun h => no (Subset.trans h inter_subset_right)⟩
  have eq := eq_of_subset_of_card_le (inter_subset_right (s₁ := x) (s₂ := a ∩ b)) (by omega)
  have sub : a ∩ b ⊆ x ∩ (a ∪ b) := by
    rw [←eq]
    exact inter_subset_inter_left (Subset.trans inter_subset_left subset_union_left)
  exact (eq_of_subset_of_card_le sub (by omega)).symm

/-- The columns of a partition, indexed independently of the triples. -/
structure Partition {J : Type} (C : J → Block) : Prop where
  size : ∀ j, (C j).card = 4
  triples : ∀ j, ∀ a ∈ C j, a.card = 3
  common : ∀ j, ∀ a ∈ C j, ∀ b ∈ C j, a ≠ b → (a ∩ b).card = 2
  covers : ∀ a b : Set7, a.card = 3 → b.card = 3 → (a ∩ b).card = 2 →
    ∃! j, a ∈ C j ∧ b ∈ C j

namespace Partition
variable {J : Type} {C : J → Block} (h : Partition C) {j : J}
include h

theorem shape (u : a ∈ C j) (v : b ∈ C j) (ne : a ≠ b) :
    C j = top (a ∪ b) ∨ ∃ z ∉ a ∩ b, C j = star (a ∩ b) z := by
  have cab := h.common j a u b v ne
  have sz : (a ∪ b).card = 4 := by
    have := card_union_add_card_inter a b
    rw [h.triples j a u,h.triples j b v,cab] at this
    omega
  by_cases all : ∀ x ∈ C j, x ⊆ a ∪ b
  · left
    exact eq_of_subset_of_card_le
      (fun x hx => mem_powersetCard.mpr ⟨all x hx,h.triples j x hx⟩)
      (by rw [top,card_powersetCard,sz,h.size]; decide)
  push Not at all
  obtain ⟨x,hx,out⟩ := all
  have na : x ≠ a := by rintro rfl; exact out subset_union_left
  have nb : x ≠ b := by rintro rfl; exact out subset_union_right
  have eq := outside (h.triples j x hx) (h.common j x hx a u na)
    (h.common j x hx b v nb) cab out
  right
  apply isStar (h.size j) cab
  intro y hy
  refine ⟨?_,h.triples j y hy⟩
  by_cases inc : y ⊆ a ∪ b
  · have d : y ≠ x := by rintro rfl; contradiction
    have sub : x ∩ y ⊆ a ∩ b := by rw [←eq]; exact inter_subset_inter_left inc
    have e := eq_of_subset_of_card_le sub (by rw [cab,h.common j x hx y hy (Ne.symm d)])
    rw [←e]
    exact inter_subset_right
  have d : y ≠ a := by rintro rfl; exact inc subset_union_left
  have e : y ≠ b := by rintro rfl; exact inc subset_union_right
  rw [←outside (h.triples j y hy) (h.common j y hy a u d) (h.common j y hy b v e) cab inc]
  exact inter_subset_left

theorem pinned {k : J} (u : a ∈ C j) (v : b ∈ C j) (ne : a ≠ b)
    (r : a ∈ C k) (s : b ∈ C k) : j = k :=
  (h.covers a b (h.triples j a u) (h.triples j b v) (h.common j a u b v ne)).unique
    ⟨u,v⟩ ⟨r,s⟩

theorem starUnique {k : J} {w : Letter} (sz : p.card = 2)
    (m : z ∉ p) (n : w ∉ p) (e : C j = star p z) (f : C k = star p w) :
    j = k ∧ z = w := by
  have sub : C j ∪ C k ⊆ cone p univ := by
    intro a ha
    rw [memCone sz (subset_univ _)]
    rcases mem_union.mp ha with u|u
    · rw [e,inStar sz m] at u
      exact ⟨u.1,subset_univ _,u.2.2⟩
    rw [f,inStar sz n] at u
    exact ⟨u.1,subset_univ _,u.2.2⟩
  have many : 1 < (C j ∩ C k).card := by
    have r := card_le_card sub
    rw [coneSize (subset_univ _),sz] at r
    have s := card_union_add_card_inter (C j) (C k)
    rw [h.size,h.size] at s
    simp only [card_univ,Fintype.card_fin] at r
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp many
  obtain ⟨u,v⟩ := mem_inter.mp hx
  obtain ⟨r,s⟩ := mem_inter.mp hy
  have eq := h.pinned u r ne v s
  refine ⟨eq,?_⟩
  by_contra off
  have t : insert z p ∈ C k := by
    rw [f,inStar sz n]
    exact ⟨subset_insert _ _,by simp [Ne.symm off,n],by rw [card_insert_of_notMem m,sz]⟩
  rw [←eq,e,inStar sz m] at t
  exact t.2.1 (mem_insert_self _ _)

omit h in
theorem edgeOf (sz : p.card = 2) (sd : d.card = 4) (sub : p ⊆ d) :
    ∃ a b : Set7, a.card = 3 ∧ b.card = 3 ∧ a ≠ b ∧ a ∩ b = p ∧ a ∪ b = d := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp
    (show 1 < (cone p d).card by rw [coneSize sub,sz,sd]; decide)
  obtain ⟨pa,ad,ca⟩ := (memCone sz sub).mp ha
  obtain ⟨pb,bd,cb⟩ := (memCone sz sub).mp hb
  have v := card_union_add_card_inter a b
  have t : (a ∩ b).card < a.card := by
    apply card_lt_card
    exact ⟨inter_subset_left,fun h => ne (eq_of_subset_of_card_le
      (Subset.trans h inter_subset_right) (by omega))⟩
  have s : p ⊆ a ∩ b := subset_inter pa pb
  exact ⟨a,b,ca,cb,ne,(eq_of_subset_of_card_le s (by omega)).symm,
    eq_of_subset_of_card_le (union_subset ad bd) (by omega)⟩

/-- Each pair in an absent top is the centre of a star. -/
theorem fromAbsent (sz : p.card = 2) (sd : d.card = 4) (sub : p ⊆ d)
    (lost : ∀ k, C k ≠ top d) : ∃ j z, z ∉ d ∧ C j = star p z := by
  obtain ⟨a,b,ca,cb,ne,rfl,rfl⟩ := edgeOf sz sd sub
  obtain ⟨j,⟨x,y⟩,_⟩ := h.covers a b ca cb sz
  obtain ⟨z,out,e⟩ := (h.shape x y ne).resolve_left (lost j)
  rw [e,inStar sz out] at x y
  exact ⟨j,z,fun q => (mem_union.mp q).elim x.2.1 y.2.1,e⟩

theorem lost (sz : p.card = 2) (sd : d.card = 4) (sub : p ⊆ d)
    (e : C j = star p z) (out : z ∉ d) : ∀ k, C k ≠ top d := by
  intro k t
  have no : z ∉ p := fun u => out (sub u)
  have m (a) (u : a ∈ cone p d) : a ∈ C j ∧ a ∈ C k := by
    obtain ⟨pa,ad,ca⟩ := (memCone sz sub).mp u
    rw [e,t,inStar sz no,top,mem_powersetCard]
    exact ⟨⟨pa,fun u => out (ad u),ca⟩,ad,ca⟩
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp
    (show 1 < (cone p d).card by rw [coneSize sub,sz,sd]; decide)
  have eq := h.pinned (m _ ha).1 (m _ hb).1 ne (m _ ha).2 (m _ hb).2
  have r : C j ⊆ cone p d := by
    intro x hx
    apply (memCone sz sub).mpr
    have y := hx
    rw [e,inStar sz no] at hx
    rw [eq,t,top,mem_powersetCard] at y
    exact ⟨hx.1,y⟩
  have w := card_le_card r
  rw [h.size,coneSize sub,sz,sd] at w
  contradiction

theorem absentIff (sz : p.card = 2) (sd : d.card = 4) (sub : p ⊆ d)
    (e : C j = star p z) (out : z ∉ p) : (∀ k, C k ≠ top d) ↔ z ∉ d := by
  refine ⟨fun l => ?_, h.lost sz sd sub e⟩
  obtain ⟨k,w,wd,f⟩ := h.fromAbsent sz sd sub l
  rw [(h.starUnique sz out (fun a => wd (sub a)) e f).2]
  exact wd

omit h in
theorem extend {u : Set7} (small : u.card ≤ 4) (no : z ∉ u) :
    ∃ d : Set7, u ⊆ d ∧ d.card = 4 ∧ z ∉ d := by
  have sub : u ⊆ univ.erase z := fun x hx =>
    mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩
  obtain ⟨d,a,b,t⟩ := exists_subsuperset_card_eq sub small
    (by rw [card_erase_of_mem (mem_univ _)]; decide)
  exact ⟨d,a,t,fun m => notMem_erase _ _ (b m)⟩

/-- A star forces stars omitting the same letter through all pairs meeting
its centre and avoiding that letter. -/
theorem step {q : Set7} (sz : p.card = 2) (out : z ∉ p) (e : C j = star p z)
    (sq : q.card = 2) (nq : z ∉ q) (meet : (p ∩ q).Nonempty) :
    ∃ k, C k = star q z := by
  have s : (p ∪ q).card ≤ 3 := by
    have := card_union_add_card_inter p q
    have := card_pos.mpr meet
    omega
  have n : z ∉ p ∪ q := fun t => (mem_union.mp t).elim out nq
  obtain ⟨d,sub,sd,r⟩ := extend (le_trans s (by decide : 3 ≤ 4)) n
  have a := Subset.trans subset_union_left sub
  have b := Subset.trans subset_union_right sub
  obtain ⟨k,w,wd,t⟩ := h.fromAbsent sq sd b (h.lost sz sd a e r)
  refine ⟨k,?_⟩
  by_cases eq : z = w
  · rwa [eq]
  obtain ⟨f,sub',sf,nf⟩ := extend
    (show (insert w (p ∪ q)).card ≤ 4 by have := card_insert_le w (p ∪ q); omega)
    (show z ∉ insert w (p ∪ q) by simp [eq,n])
  have pq := Subset.trans (subset_insert _ _) sub'
  have l := h.lost sz sf (Subset.trans subset_union_left pq) e nf
  exact ((h.absentIff sq sf (Subset.trans subset_union_right pq)
    t (fun a => wd (b a))).mp l (sub' (mem_insert_self _ _))).elim

theorem propagate {q : Set7} (sz : p.card = 2) (out : z ∉ p) (e : C j = star p z)
    (sq : q.card = 2) (nq : z ∉ q) : ∃ k, C k = star q z := by
  by_cases adj : (p ∩ q).Nonempty
  · exact h.step sz out e sq nq adj
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < p.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < q.card by omega)
  have d : x ≠ y := by rintro rfl; exact adj ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
  have n : z ∉ ({x,y} : Set7) := by
    simp [show z ≠ x by rintro rfl; contradiction, show z ≠ y by rintro rfl; contradiction]
  obtain ⟨k,f⟩ := h.step sz out e (card_pair d) n ⟨x,mem_inter.mpr ⟨hx,by simp⟩⟩
  exact h.step (card_pair d) n f sq nq ⟨y,mem_inter.mpr ⟨by simp,hy⟩⟩

theorem traceOfStar (sz : p.card = 2) (out : z ∉ p) (e : C j = star p z)
    (sd : d.card = 4) : (∀ k, C k ≠ top d) ↔ z ∉ d := by
  have v : 1 < (d.erase z).card := by
    by_cases m : z ∈ d
    · rw [card_erase_of_mem m]; omega
    rw [erase_eq_of_notMem m]; omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp v
  have sub : ({x,y} : Set7) ⊆ d.erase z := by simp [insert_subset_iff,hx,hy]
  have n : z ∉ ({x,y} : Set7) := fun t => notMem_erase _ _ (sub t)
  obtain ⟨k,f⟩ := h.propagate sz out e (card_pair ne) n
  exact h.absentIff (card_pair ne) sd (Subset.trans sub (erase_subset _ _)) f n

/-- The eight possibilities on labelled triples. Either no top is
missing, or the missing tops are all four-sets avoiding one letter. -/
theorem dichotomy :
    (∀ d : Set7, d.card = 4 → ∃ j, C j = top d) ∨
    ∃ z : Letter, ∀ d : Set7, d.card = 4 → ((∀ j, C j ≠ top d) ↔ z ∉ d) := by
  by_cases e : ∀ d : Set7, d.card = 4 → ∃ j, C j = top d
  · exact Or.inl e
  push Not at e
  obtain ⟨d,sd,lost⟩ := e
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < d.card by omega)
  have sub : ({x,y} : Set7) ⊆ d := by simp [insert_subset_iff,hx,hy]
  obtain ⟨j,z,n,e⟩ := h.fromAbsent (card_pair ne) sd sub lost
  exact Or.inr ⟨z,fun _ sd => h.traceOfStar (card_pair ne) (fun t => n (sub t)) e sd⟩

/-- Once the set of absent tops is known, each column is determined. -/
theorem sameBlocks {K : Type} {D : K → Block} (g : Partition D)
    (same : ∀ d : Set7, d.card = 4 → ((∀ k, C k ≠ top d) ↔ ∀ l, D l ≠ top d)) (j : J) :
    ∃ k, C j = D k := by
  obtain ⟨a,u,b,v,ne⟩ := one_lt_card.mp (show 1 < (C j).card by rw [h.size]; decide)
  have sz := h.common j a u b v ne
  rcases h.shape u v ne with t|⟨z,n,e⟩
  · have ca := h.triples j a u
    have cb := h.triples j b v
    have s : (a ∪ b).card = 4 := by have := card_union_add_card_inter a b; omega
    by_contra! m
    exact (same _ s).mpr (fun l q => m l (t.trans q.symm)) j t
  obtain ⟨d,sub,sd,nd⟩ := extend (show (a ∩ b).card ≤ 4 by omega) n
  obtain ⟨k,w,m,f⟩ := g.fromAbsent sz sd sub ((same _ sd).mp (h.lost sz sd sub e nd))
  have nw : w ∉ a ∩ b := fun l => m (sub l)
  have eq : z = w := by
    by_contra off
    obtain ⟨r,t,s,o⟩ := extend
      (show (insert w (a ∩ b)).card ≤ 4 by rw [card_insert_of_notMem nw,sz]; decide)
      (show z ∉ insert w (a ∩ b) by simp [off,n])
    have l := (same _ s).mp ((h.traceOfStar sz n e s).mpr o)
    exact (g.traceOfStar sz nw f s).mp l (t (mem_insert_self _ _))
  exact ⟨k,by rw [e,f,eq]⟩

end Partition
end Johnson
end ZarRamsey
