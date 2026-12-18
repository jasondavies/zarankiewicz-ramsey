module

public import ZarRamsey.SixFrame
public import ZarRamsey.PlaneBlocks

@[expose] public section

/-! An equality case at order six would produce two incompatible partitions. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey

namespace ThirtySix
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ}
    {o : β} {x y : α} {m : β → ℕ}
set_option maxHeartbeats 750000

/-- The masks in the triple represent light columns containing edge 01. -/
def Neighbour (M : α → β → ℤ) (m : β → ℕ) (z : ℕ) :=
  ∃ j ∈ low (swap M) 6, (m j).testBit 1 = true ∧ m j = z

variable (h : Tight M 6 2) (p : Frame M o)
    (code : ∀ j ∈ low (swap M) 6, Code (Rel M p.v j) (m j))
include h p code

theorem choose : ∃ t ∈ triples, ∀ z ∈ t, Neighbour M m z := by
  obtain ⟨_,_,_,i,io,a,b⟩ := p.norm (by decide : 0 < 8) (by decide : 1 < 8)
    (by decide) (by decide)
  have hi : i ∈ low M 6 := intoLow h.flip (p.full (by decide : 0 < 8)) a
  let L := (O M i).erase o
  have io' : o ∈ O M i := mem_filter.mpr ⟨p.light,io⟩
  have size : L.card = 3 := by unfold L; rw [card_erase_of_mem io',four h hi]
  have bit (j) (hj : j ∈ O M i) : (m j).testBit 1 = true := by
    obtain ⟨lo,x⟩ := mem_filter.mp hj
    exact ((code _ lo).partner (Frame.pairing h p lo) (by decide)).mpr
      ⟨by decide,by decide,by decide,i,x,a,b⟩
  have shared (j k) (hj : j ∈ O M i) (hk : k ∈ O M i) (ne : j ≠ k) : m j &&& m k = 2 := by
    have lj := (mem_filter.mp hj).1
    have lk := (mem_filter.mp hk).1
    exact (Frame.single h p (code j lj) (code k lk) lk ne).eq (bit j hj) (bit k hk)
  have ok (j) (hj : j ∈ L) : m j ∈ through ∧ Neighbour M m (m j) := by
    obtain ⟨ne,e⟩ := mem_erase.mp hj
    have lj := (mem_filter.mp e).1
    have v := shared j o e io' ne
    rw [Frame.canonical h p (code o p.light)] at v
    exact ⟨List.mem_filter.mpr ⟨(code _ lj).mem,beq_iff_eq.mpr v⟩,j,lj,bit j e,rfl⟩
  obtain ⟨j,k,l,jk,jl,kl,e⟩ := card_eq_three.mp size
  have j1 : j ∈ L := by simp [e]
  have k1 : k ∈ L := by simp [e]
  have l1 : l ∈ L := by simp [e]
  exact chooseTriple (ok j j1) (ok k k1) (ok l l1)
    (shared j k (mem_erase.mp j1).2 (mem_erase.mp k1).2 jk)
    (shared j l (mem_erase.mp j1).2 (mem_erase.mp l1).2 jl)
    (shared k l (mem_erase.mp k1).2 (mem_erase.mp l1).2 kl)

theorem partition {t : List ℕ} (ht : ∀ z ∈ t, Neighbour M m z)
    (hx : x ∈ high M 6) (a : M x o = 1) :
    ∃ c ∈ covers 6 (allowed t), ∀ y ∈ c, ∃ j, (M x j = 1 ∧ j ≠ o) ∧ m j = y := by
  apply coverOf m 6 (allowed t) (fun j => M x j = 1 ∧ j ≠ o)
  · rintro j ⟨b,ne⟩
    have hj := intoLow h hx b
    have e := Frame.disjoint h p (code j hj) (code o p.light) p.light ne hx b a
    rw [Frame.canonical h p (code o p.light)] at e
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨(code _ hj).mem,beq_iff_eq.mpr e⟩,
      List.all_eq_true.mpr ?_⟩
    intro z hz
    obtain ⟨k,hk,g,rfl⟩ := ht z hz
    have diff : j ≠ k := by
      rintro rfl
      have q := congrArg (fun w => Nat.testBit w 1) e
      change (m j &&& fixed).testBit 1 = (0:ℕ).testBit 1 at q
      rw [Nat.testBit_and,g] at q
      contradiction
    exact (Frame.single h p (code j hj) (code k hk) hk diff).ok
  · intro j k hj hk ne
    have v := intoLow h hx hk.1
    exact Frame.disjoint h p (code j (intoLow h hx hj.1)) (code k v) v ne hx hj.1 hk.1
  · intro j hj i k hi hk bi bk
    have v := intoLow h hx hj.1
    have r := Frame.pairing h p v
    exact r.uniq (((code j v).partner r (by omega)).mp bi) (((code j v).partner r (by omega)).mp bk)
  · intro k hk hk'
    have vk : k < 8 := by omega
    have f := p.full (by decide : 0 < 8)
    have ne : p.v 0 ≠ p.v k := fun e => (by omega : 0 ≠ k) (p.inj (by decide) vk e)
    obtain ⟨i,u,v⟩ := meet h.flip f ne
    have hi : i ∈ low M 6 := intoLow h.flip f u
    obtain ⟨j,b,c⟩ := meet h hx (separate hx hi)
    have hj := intoLow h hx b
    have r : Rel M p.v j 0 k := ⟨by decide,vk,by omega,i,c,u,v⟩
    refine ⟨j,⟨b,?_⟩,((code j hj).partner (Frame.pairing h p hj) vk).mpr r⟩
    rintro rfl
    have := Frame.standard h p r
    omega

theorem conflict : False := by
  obtain ⟨t,ht,g⟩ := choose h p code
  obtain ⟨x,y,ne,w⟩ := card_eq_two.mp (two h.flip p.light)
  have a : x ∈ F (swap M) o := by simp [w]
  have b : y ∈ F (swap M) o := by simp [w]
  obtain ⟨hx,xo⟩ := mem_filter.mp a
  obtain ⟨hy,yo⟩ := mem_filter.mp b
  obtain ⟨u,hu,e⟩ := partition h p code g hx xo
  obtain ⟨v,hv,f⟩ := partition h p code g hy yo
  apply noPair ht hu hv
  intro i hi k hk
  obtain ⟨j,⟨xj,nj⟩,rfl⟩ := e i hi
  obtain ⟨l,⟨yl,_⟩,rfl⟩ := f k hk
  have jl : j ≠ l := by rintro rfl; exact nj (h.free.rect ne xj yl xo yo)
  have l1 := intoLow h hy yl
  exact (Frame.single h p (code j (intoLow h hx xj)) (code l l1) l1 jl).ok

omit p code in
theorem impossible : False := by
  obtain ⟨o,ho⟩ := pick h.flip
  obtain ⟨p⟩ := frame h ho
  obtain ⟨m,hm⟩ := Frame.encodeAll h p
  exact conflict h p hm

end ThirtySix

/-- Order six, seven deletions. The general bound of 224 is unattainable. -/
theorem upper36 : Upper 36 223 := by
  intro α β M A B f ca cb
  by_contra! bad
  have up : mass M A B ≤ 224 := seven (q := 6) (by decide) M A B f ca cb
  have sz : mass M A B = 224 := by omega
  apply ThirtySix.impossible (M := Recovery.restrict M A B)
  exact ⟨by decide,by decide,Recovery.restrictFree f A B,by rw [card_univ,Fintype.card_coe,ca]; rfl,
    by rw [card_univ,Fintype.card_coe,cb]; rfl,by rw [Recovery.restrictMass,sz]; rfl⟩

end ZarRamsey
