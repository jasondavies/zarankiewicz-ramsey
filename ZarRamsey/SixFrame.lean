module

public import ZarRamsey.SixFactors
public import ZarRamsey.Positive

@[expose] public section

/-! A light column splits the eight heavy columns into four pairs. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey

namespace ThirtySix
open Recovery
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ}
  {x y : α} {j o : β}
set_option maxHeartbeats 700000

abbrev F (M : α → β → ℤ) (i : α) := (high (swap M) 6).filter fun j => M i j = 1
abbrev O (M : α → β → ℤ) (i : α) := (low (swap M) 6).filter fun j => M i j = 1

variable (h : Tight M 6 2)
include h

theorem noHeavy (hx : x ∈ high M 6) (hj : j ∈ high (swap M) 6) (e : M x j = 1) :
    False := by
  have z := h.block j
  rw [flag1 hj] at z
  have le : M x j ≤ deg (swap M) (high M 6) j :=
    single_le_sum (fun i _ => h.free.nonneg i j) hx
  omega

theorem intoLow (hx : x ∈ high M 6) (e : M x j = 1) : j ∈ low (swap M) 6 :=
  mem_filter.mpr ⟨mem_univ _,fun d => noHeavy h hx (mem_filter.mpr ⟨mem_univ _,d⟩) e⟩

omit h in
theorem separate (hx : x ∈ high M 6) (hy : y ∈ low M 6) : x ≠ y := by
  rintro rfl
  exact (mem_filter.mp hy).2 (mem_filter.mp hx).2

theorem meet (hx : x ∈ high M 6) (ne : x ≠ y) :
    ∃ j, M x j = 1 ∧ M y j = 1 :=
  (meet_iff h.free 6 ne).mp (h.wzero x y (flag1 hx))

theorem two (hx : x ∈ low M 6) : (F M x).card = 2 := by
  have v := h.fullThrough hx
  norm_num at v
  exact_mod_cast v

theorem four (hx : x ∈ low M 6) : (O M x).card = 4 := by
  have a : ((O M x).card:ℤ) = deg M (low (swap M) 6) x := by
    rw [←sum_boole]
    apply sum_congr rfl
    intro j _
    rcases h.free.bit x j with v|v <;> simp [v]
  have b : deg M (low (swap M) 6) x = 2^2 := h.flip.lightdeg x (flag0 hx)
  omega

theorem pick : (low M 6).Nonempty := by
  have a := h.cardH
  have b := splitCard M univ univ 6
  have c := h.na
  apply card_pos.mp
  unfold low
  unfold high at a
  norm_num [side,planeSize] at a c b
  omega

omit h in
def Rel (M : α → β → ℤ) (v : ℕ → β) (j : β) (i k : ℕ) : Prop :=
  i < 8 ∧ k < 8 ∧ i ≠ k ∧ ∃ x, M x j = 1 ∧ M x (v i) = 1 ∧ M x (v k) = 1

structure Frame (M : α → β → ℤ) (o : β) where
  light : o ∈ low (swap M) 6
  v : ℕ → β
  full : ∀ {i}, i < 8 → v i ∈ high (swap M) 6
  inj : ∀ {i k}, i < 8 → k < 8 → v i = v k → i = k
  onto : ∀ j ∈ high (swap M) 6, ∃ i < 8, v i = j
  norm : ∀ {i k}, i < 8 → k < 8 → i ≠ k → i/2 = k/2 → Rel M v o i k

theorem frame (ho : o ∈ low (swap M) 6) : Nonempty (Frame M o) := by
  let A := O (swap M) o
  have ca : Fintype.card ↥A = 4 := (Fintype.card_coe _).trans (four h.flip ho)
  let r : Fin 4 ≃ ↥A := (Fintype.equivFinOfCardEq ca).symm
  have cr (x : A) : Fintype.card ↥(F M x.val) = 2 :=
    (Fintype.card_coe _).trans (two h (mem_filter.mp x.property).1)
  let endpoints (x : A) := (Fintype.equivFinOfCardEq (cr x)).symm
  let a (i : ℕ) : Fin 4 := ⟨(i/2)%4,by omega⟩
  let b (i : ℕ) : Fin 2 := ⟨i%2,by omega⟩
  let v (i : ℕ) := (endpoints (r (a i)) (b i)).val
  have av (i : ℕ) : M (r (a i)).val o = 1 := (mem_filter.mp (r (a i)).property).2
  have bv (i : ℕ) : v i ∈ F M (r (a i)).val := (endpoints (r (a i)) (b i)).property
  have iv {i k} (hi : i < 8) (hk : k < 8) (e : v i = v k) : i = k := by
    have same : a i = a k := by
      apply r.injective
      apply Subtype.ext
      refine h.free.flip.rect (i := o) (i' := v i)
        (separate (M := swap M) (mem_filter.mp (bv i)).1 ho).symm (av i)
        (mem_filter.mp (bv i)).2 (av k) ?_
      rw [e]; exact (mem_filter.mp (bv k)).2
    have t : b i = b k := by
      unfold v at e
      rw [same] at e
      exact (endpoints _).injective (Subtype.ext e)
    have h1 := congrArg Fin.val same
    have h2 := congrArg Fin.val t
    simp only [a,b] at h1 h2
    omega
  refine ⟨⟨ho,v,fun {i} _ => (mem_filter.mp (bv i)).1,iv,?_,?_⟩⟩
  · let f : Fin 8 → ↥(high (swap M) 6) := fun i =>
      ⟨v i,(mem_filter.mp (bv i)).1⟩
    have eq := h.flip.cardH
    have bij : Bijective f := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i k e => Fin.ext (iv i.isLt k.isLt (congrArg Subtype.val e)),by
        rw [Fintype.card_fin,Fintype.card_coe]; norm_num at eq; omega⟩
    intro j hj
    obtain ⟨i,e⟩ := bij.surjective ⟨j,hj⟩
    exact ⟨i,i.isLt,congrArg Subtype.val e⟩
  · intro i k hi hk ne same
    refine ⟨hi,hk,ne,(r (a i)).val,av i,(mem_filter.mp (bv i)).2,?_⟩
    have e : a i = a k := Fin.ext (by simp [a,same])
    rw [e]; exact (mem_filter.mp (bv k)).2

namespace Frame
variable (p : Frame M o) {i k l : ℕ}
include p

theorem both (hi : i < 8) (hk : k < 8) (ne : i ≠ k) (a : M x (p.v i) = 1)
    (b : M x (p.v k) = 1) : F M x = {p.v i,p.v k} := by
  have e : p.v i ≠ p.v k := fun t => ne (p.inj hi hk t)
  have u : x ∈ low M 6 := intoLow h.flip (p.full hi) a
  symm
  apply eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨p.full hi,a⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨p.full hk,b⟩)))
  rw [two h u,card_pair e]

theorem one (hi : i < 8) (hk : k < 8) (hl : l < 8)
    (ne : i ≠ k) (a : M x (p.v i) = 1) (b : M x (p.v k) = 1)
    (c : M x (p.v l) = 1) : i = l ∨ k = l := by
  have eq : p.v l ∈ F M x := mem_filter.mpr ⟨p.full hl,c⟩
  rw [both h p hi hk ne a b,mem_insert,mem_singleton] at eq
  exact eq.imp (fun e => p.inj hi hl e.symm) (fun e => p.inj hk hl e.symm)

theorem pairing (hj : j ∈ low (swap M) 6) : Pairing (Rel M p.v j) where
  sym := by
    rintro i k ⟨hi,hk,ne,x,a,b,c⟩
    exact ⟨hk,hi,ne.symm,x,a,c,b⟩
  diff := fun e => e.2.2.1
  uniq := by
    rintro i k l ⟨hi,hk,ne,x,a,b,c⟩ ⟨_,hl,nl,y,d,e,f⟩
    have eq : x = y := h.free.flip.rect (separate (p.full hi) hj) b a e d
    subst y
    exact (one h p hi hk hl ne b c f).resolve_left nl

theorem matching (hj : j ∈ low (swap M) 6) : ∃ m, Code (Rel M p.v j) m := by
  apply (pairing h p hj).code
  intro i hi
  obtain ⟨x,a,b⟩ := meet h.flip (p.full hi) (separate (p.full hi) hj)
  have hx : x ∈ low M 6 := intoLow h.flip (p.full hi) a
  obtain ⟨u,v,ne,w⟩ := card_eq_two.mp (two h hx)
  have e : ∃ j' ∈ F M x, p.v i ≠ j' := by
    rw [w]
    by_cases z : p.v i = u
    · exact ⟨v,by simp,z ▸ ne⟩
    · exact ⟨u,by simp,z⟩
  obtain ⟨j',hj',n⟩ := e
  obtain ⟨h1,h2⟩ := mem_filter.mp hj'
  obtain ⟨k,hk,rfl⟩ := p.onto _ h1
  exact ⟨k,hk,hi,hk,fun e => n (congrArg p.v e),x,b,a,h2⟩

theorem encodeAll : ∃ m : β → ℕ, ∀ j ∈ low (swap M) 6, Code (Rel M p.v j) (m j) := by
  have z (j : β) : ∃ n, j ∈ low (swap M) 6 → Code (Rel M p.v j) n := by
    by_cases e : j ∈ low (swap M) 6
    · obtain ⟨m,b⟩ := matching h p e
      exact ⟨m,fun _ => b⟩
    · exact ⟨0,fun k => False.elim (e k)⟩
  exact ⟨fun j => (z j).choose,fun j => (z j).choose_spec⟩

theorem standard (r : Rel M p.v o i k) : i/2 = k/2 := by
  have hi := r.1
  let l := if i%2 = 0 then i+1 else i-1
  have a : l < 8 ∧ i ≠ l ∧ i/2 = l/2 := by unfold l; split <;> omega
  exact ((pairing h p p.light).uniq r (p.norm hi a.1 a.2.1 a.2.2)).symm ▸ a.2.2

theorem canonical {m : ℕ} (c : Code (Rel M p.v o) m) : m = fixed := by
  apply Nat.eq_of_testBit_eq
  intro t
  apply Bool.eq_iff_iff.mpr
  simp only [c.bits,fixed,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,k,hk,r,rfl⟩
    have eq := standard h p r
    have ne := r.2.2.1
    unfold idx
    have ways : k/2 = 0 ∨ k/2 = 1 ∨ k/2 = 2 ∨ k/2 = 3 := by omega
    rcases ways with a|a|a|a <;> omega
  · rintro (((rfl|rfl)|rfl)|rfl)
    · exact ⟨0,by decide,1,by decide,p.norm (by decide) (by decide) (by decide) (by decide),rfl⟩
    · exact ⟨2,by decide,3,by decide,p.norm (by decide) (by decide) (by decide) (by decide),rfl⟩
    · exact ⟨4,by decide,5,by decide,p.norm (by decide) (by decide) (by decide) (by decide),rfl⟩
    · exact ⟨6,by decide,7,by decide,p.norm (by decide) (by decide) (by decide) (by decide),rfl⟩

variable {m n t : ℕ} {l' : β}

theorem common (a : Code (Rel M p.v j) m) (b : Code (Rel M p.v l') n)
    (hl : l' ∈ low (swap M) 6) (am : m.testBit t = true) (bn : n.testBit t = true) :
    ∃ x ∈ low M 6, M x j = 1 ∧ M x l' = 1 ∧
      ∃ i < 8, ∃ k < 8, i ≠ k ∧ M x (p.v i) = 1 ∧ M x (p.v k) = 1 ∧ t = idx i k := by
  obtain ⟨i,hi,k,hk,⟨_,_,ne,x,u,v,w⟩,rfl⟩ := (a.bits t).mp am
  obtain ⟨_,_,_,y,u',v',w'⟩ := (b.edge (pairing h p hl) hi hk).mp bn
  have sm : x = y := h.free.flip.rect (i := p.v i) (i' := p.v k)
    (fun e => ne (p.inj hi hk e)) v w v' w'
  subst y
  exact ⟨x,intoLow h.flip (p.full hi) v,u,u',i,hi,k,hk,ne,v,w,rfl⟩

theorem single (a : Code (Rel M p.v j) m) (b : Code (Rel M p.v l') n)
    (hl : l' ∈ low (swap M) 6) (ne : j ≠ l') : Single m n := by
  intro t u am bn cm dn
  obtain ⟨x,_,xj,xl,i,hi,k,hk,ik,v,w,rfl⟩ := common h p a b hl am bn
  obtain ⟨y,_,yj,yl,r,hr,s,hs,rs,q,z,rfl⟩ := common h p a b hl cm dn
  have e := h.free.flip.rect (i := j) (i' := l') ne xj xl yj yl
  change x = y at e
  subst y
  rcases one h p hi hk hr ik v w q with rfl|rfl <;>
    rcases one h p hi hk hs ik v w z with rfl|rfl
  · contradiction
  · rfl
  · exact idx_comm _ _
  · contradiction

theorem disjoint (a : Code (Rel M p.v j) m) (b : Code (Rel M p.v l') n)
    (hl : l' ∈ low (swap M) 6) (ne : j ≠ l') (hx : x ∈ high M 6)
    (u : M x j = 1) (v : M x l' = 1) : m &&& n = 0 := by
  apply zeroOf
  intro i am bn
  obtain ⟨y,hy,yj,yl,_⟩ := common h p a b hl am bn
  exact ne (h.free.rect (separate hx hy) u yj v yl)

end Frame
end ThirtySix
end ZarRamsey
