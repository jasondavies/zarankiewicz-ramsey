module

public import ZarRamsey.FiftyLabels
public import ZarRamsey.Alternate

@[expose] public section

/-! A partition of the ordinary rows determines all the remaining marks.
This gives the two isomorphism types, conditional on the stated classical inputs. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey

namespace Fifty

open Johnson Recovery
open Sum (inl inr)

variable {α β γ δ : Type} {M : α → β → ℤ} {N : γ → δ → ℤ} {H : Triple → Fin 15 → Prop}

def Same (M : α → β → ℤ) (N : γ → δ → ℤ) : Prop :=
  ∃ (r : α ≃ γ) (c : β ≃ δ), ∀ i j, M i j = N (r i) (c j)

theorem Same.symm (h : Same M N) : Same N M := by
  obtain ⟨r,c,e⟩ := h
  exact ⟨r.symm,c.symm,fun i j => by simpa using (e (r.symm i) (c.symm j)).symm⟩

theorem Same.trans {X Y : Type} {L : X → Y → ℤ} (h : Same M N) (g : Same N L) : Same M L := by
  obtain ⟨r,c,e⟩ := h
  obtain ⟨s,d,v⟩ := g
  exact ⟨r.trans s,c.trans d,fun i j => (e i j).trans (v (r i) (c j))⟩

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

def halves (M : α → β → ℤ) : O M ⊕ F M ≃ α :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight
    (show ∀ x, x ∈ high M 7 ↔ x ∉ low M 7 from fun x => by simp [high,heavy,low,light]))).trans
    (Equiv.sumCompl (· ∈ low M 7))

variable (h : Tight M 7 2)
include h

theorem matching : ∃ p : F (swap M) ≃ F M, ∀ i j, M (p i).val j.val = 1 ↔ i = j := by
  choose f hit unique using paired h.flip
  have inj : Injective f := by
    intro i j e
    exact (paired h (f i)).unique (y₁ := i) (y₂ := j) (hit i) (e.symm ▸ hit j)
  have bj := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,(fullCard h.flip).trans (fullCard h).symm⟩
  refine ⟨Equiv.ofBijective f bj,fun i j => ⟨fun e => ?_,?_⟩⟩
  · exact (paired h (f i)).unique (y₁ := i) (y₂ := j) (hit i) e
  · rintro rfl; exact hit i

theorem mixed {p : F (swap M) ≃ F M}
    (pair : ∀ i j, M (p i).val j.val = 1 ↔ i = j) (f : F (swap M)) (j : Columns M) :
    M (p f).val j.val = 1 ↔ ¬∃ i : O M, M i.val f.val = 1 ∧ M i.val j.val = 1 := by
  have ne : f.val ≠ j.val := by
    intro e
    exact (mem_filter.mp j.property).2 (e ▸ (mem_filter.mp f.property).2)
  constructor
  · rintro a ⟨i,b,c⟩
    have nr : (p f).val ≠ i.val := by
      intro e
      exact (mem_filter.mp i.property).2 (e ▸ (mem_filter.mp (p f).property).2)
    exact ne (h.free.rect nr ((pair _ _).mpr rfl) b a c)
  · intro r
    obtain ⟨i,a,b⟩ := (meet_iff h.free.flip 7 ne).mp (h.flip.wzero _ _ (flag1 f.property))
    have highI : i ∈ high M 7 :=
      mem_filter.mpr ⟨mem_univ _,by
        by_contra off
        exact r ⟨⟨i,mem_filter.mpr ⟨mem_univ _,off⟩⟩,a,b⟩⟩
    have eq := (paired h.flip f).unique (y₁ := p f) (y₂ := ⟨i,highI⟩)
      ((pair _ _).mpr rfl) a
    rw [eq]; exact b

private theorem uniqueBlock (ban : ¬ContainsPlane 7 2) (l : Labels M H) :
    Injective (block l) := by
  intro j k e
  obtain ⟨a,u,b,v,ne⟩ := one_lt_card.mp (show 1 < (block l j).card by
    rw [blockSize h]; decide)
  exact (partition h ban l).pinned u v ne (e ▸ u) (e ▸ v)

theorem align (g : Tight N 7 2) (ban : ¬ContainsPlane 7 2)
    (l : Labels M H) (t : Labels N H) {b : Bool} (m : normal l b) (n : normal t b) :
    Same M N := by
  let row := l.row.trans t.row.symm
  let full := l.col.trans t.col.symm
  have a (i : O M) (j : F (swap M)) :
      M i.val j.val = 1 ↔ N (row i).val (full j).val = 1 := by
    refine (l.cross i j).trans (Iff.trans ?_ (t.cross (row i) (full j)).symm)
    simp [row,full]
  choose col eq using (partition h ban l).sameBlocks (partition g ban t)
    (fun d sd => (m d sd).trans (n d sd).symm)
  have inj : Injective col := fun i j e =>
    uniqueBlock h ban l ((eq i).trans ((congrArg (block t) e).trans (eq j).symm))
  let light := Equiv.ofBijective col ((Fintype.bijective_iff_injective_and_card col).mpr
    ⟨inj,(ordCard h.flip).trans (ordCard g.flip).symm⟩)
  have c (i : O M) (j : Columns M) :
      M i.val j.val = 1 ↔ N (row i).val (light j).val = 1 := by
    rw [←inBlock l j i,←inBlock t (light j) (row i),eq j]
    simp [row,light]
  obtain ⟨p,u⟩ := matching h
  obtain ⟨q,v⟩ := matching g
  let r := Equiv.sumCongr row (p.symm.trans (full.trans q))
  let s := Equiv.sumCongr light full
  let L := halves M
  let K := halves (swap M)
  let R := halves N
  let T := halves (swap N)
  refine ⟨L.symm.trans (r.trans R),K.symm.trans (s.trans T),?_⟩
  have same (x y) : M (L x) (K y) = 1 ↔ N (R (r x)) (T (s y)) = 1 := by
    rcases x with i|i <;> rcases y with j|j
    · exact c i j
    · exact a i j
    · obtain ⟨f,rfl⟩ := p.surjective i
      change M (p f).val j.val = 1 ↔ N (q (full (p.symm (p f)))).val (light j).val = 1
      rw [Equiv.symm_apply_apply,mixed h u,mixed g v]
      apply not_congr
      constructor
      · rintro ⟨i,w,z⟩
        exact ⟨row i,(a i f).mp w,(c i j).mp z⟩
      · rintro ⟨k,w,z⟩
        obtain ⟨i,rfl⟩ := row.surjective k
        exact ⟨i,(a i f).mpr w,(c i j).mpr z⟩
    · obtain ⟨f,rfl⟩ := p.surjective i
      change M (p f).val j.val = 1 ↔ N (q (full (p.symm (p f)))).val (full j).val = 1
      rw [Equiv.symm_apply_apply,u,v,full.injective.eq_iff]
  intro i j
  obtain ⟨x,rfl⟩ := L.surjective i
  obtain ⟨y,rfl⟩ := K.surjective j
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  have e := same x y
  rcases h.free.bit (L x) (K y) with z|z <;>
    rcases g.free.bit (R (r x)) (T (s y)) with w|w <;> omega

/-- The two extremisers, modulo independent row and column permutations.
Pierce's theorem and the graph labelling are hypotheses, not new axioms. -/
theorem classification (pierce : ¬ContainsPlane 7 2) (moore : MooreLabelling) :
    Same M Hoffman.array ∨ Same M alternate := by
  obtain ⟨H,label,move⟩ := moore
  have first : Tight Hoffman.array 7 2 :=
    ⟨by decide,by decide,Hoffman.free,by simp [side,planeSize],by simp [side,planeSize],Hoffman.size⟩
  have second : Tight alternate 7 2 :=
    ⟨by decide,by decide,free,by simp [side,planeSize],by simp [side,planeSize],size⟩
  have possible {A B : Type} [Fintype A] [Fintype B] {P : A → B → ℤ} (g : Tight P 7 2) :
      ∃ (l : Labels P H) (b : Bool), normal l b := by
    obtain ⟨l⟩ := label (recovered g pierce) (fullCard g.flip) (fun _ _ => id)
    exact normalise g pierce l move
  obtain ⟨l,b,m⟩ := possible h
  obtain ⟨t,x,s⟩ := possible first
  obtain ⟨u,y,w⟩ := possible second
  have diff : y ≠ x := by
    rintro rfl
    obtain ⟨r,c,v⟩ := align second first pierce u t w s
    exact (inequivalent r c).1 v
  by_cases e : b = x
  · exact Or.inl (align h first pierce l t m (e.symm ▸ s))
  have eq : b = y := by cases b <;> cases x <;> cases y <;> simp_all only [not_true_eq_false]
  exact Or.inr (align h second pierce l u m (eq.symm ▸ w))

end Fifty
end ZarRamsey
