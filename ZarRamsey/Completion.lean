module

public import ZarRamsey.Classes

@[expose] public section

/-! Recover the missing points and lines. The new incidence matrix is the
complement of the support of the light blocks. -/
open Finset Function
open Sum (inl inr)
open scoped Classical
noncomputable section
namespace ZarRamsey
variable {α β : Type} [Fintype α] [Fintype β] {q s : ℤ} {M : α → β → ℤ}

def added (M : α → β → ℤ) (q : ℤ) (t : Classes (swap M) q) (c : Classes M q) :=
  1 - onBlock M q c t

def complete (M : α → β → ℤ) (q : ℤ) :
    α ⊕ Classes (swap M) q → β ⊕ Classes M q → ℤ
  | inl i, inl j => M i j
  | inl i, inr c => inc M q i c
  | inr t, inl j => inc (swap M) q j t
  | inr t, inr c => added M q t c

theorem completeFlip (M : α → β → ℤ) (q : ℤ) :
    swap (complete M q) = complete (swap M) q := by
  funext i j
  cases i <;> cases j <;> try rfl
  simp only [swap,complete,added]; rw [onFlip]

theorem addedFlip (M : α → β → ℤ) (q : ℤ) :
    swap (added M q) = added (swap M) q := by
  funext c t
  change 1 - onBlock M q c t = 1 - onBlock (swap M) q t c
  rw [onFlip]

theorem Large.bits (g : Large M q s) (i j) :
    complete M q i j = 0 ∨ complete M q i j = 1 := by
  cases i <;> cases j
  · exact g.free.bit _ _
  all_goals simp only [complete,inc,added,onBlock]; split <;> simp

theorem Large.addDeg (g : Large M q s) (t : Classes (swap M) q) :
    deg (added M q) univ t = s+1 := by
  have e := g.flip.blockSum t
  simp_rw [onFlip (M := M)] at e
  rw [deg]; simp only [added,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,g.num,e,planeSize]
  ring

theorem sumInc (c : Classes M q) : ∑ i, inc M q i c = (c.val.card : ℤ) := by
  simp [inc]

theorem Large.allDeg (g : Large M q s) (i) : deg (complete M q) univ i = q+1 := by
  rw [deg,Fintype.sum_sum_type]
  cases i with
  | inl k =>
    change deg M univ k + ∑ c, inc M q k c = _
    rw [g.degrees,g.incDeg]; ring
  | inr t =>
    change (∑ j, inc (swap M) q j t) + deg (added M q) univ t = _
    rw [sumInc,g.flip.card,g.addDeg]; ring

theorem Large.old (g : Large M q s) (i j : α) :
    hit (complete M q) (inl i) (inl j) = 1 + if i = j then q else 0 := by
  rw [hit,Fintype.sum_sum_type]
  change hit M i j + ∑ c, inc M q i c * inc M q j c = _
  rw [g.incDot,W]; ring

theorem Large.mixed (g : Large M q s) (i : α) (t : Classes (swap M) q) :
    hit (complete M q) (inl i) (inr t) = 1 := by
  rw [hit,Fintype.sum_sum_type]
  change (∑ j, M i j * inc (swap M) q j t) + ∑ c, inc M q i c * added M q t c = _
  have e : ∑ j, M i j * inc (swap M) q j t = ∑ j ∈ t.val, M i j := by
    simp [inc,mul_ite]
  rw [e,g.incSum]
  split
  · rename_i hi
    rw [g.blockVal (cls M q hi) t (g.self hi),added]; ring
  · rename_i hi
    have h : i ∈ high M q := by simpa [high,low,heavy,light] using hi
    rw [add_zero]; exact g.flip.colClass t i h

omit [Fintype α] in
theorem hitSym (M : α → β → ℤ) (i j : α) : hit M i j = hit M j i := by
  unfold hit; simp [mul_comm]

theorem assocHit (M : α → β → ℤ) (i j) :
    ∑ x, hit M i x * M x j = ∑ y, M i y * hit (swap M) y j := by
  simp only [hit,sum_mul,mul_sum,swap,mul_assoc]; rw [sum_comm]

theorem Large.hitOld (g : Large M q s) (i) (j : α) :
    hit (complete M q) i (inl j) = 1 + if i = inl j then q else 0 := by
  cases i with
  | inl k => simp [g.old]
  | inr t => rw [hitSym,g.mixed]; simp

/-- Evaluate the identity (NNᵀ)N = N(NᵀN) at a new point and an old line.
The old line belongs to exactly one added point, isolating the unknown entry. -/
theorem Large.newPair (g : Large M q s) (t u : Classes (swap M) q) (ne : t ≠ u) :
    hit (complete M q) (inr t) (inr u) = 1 := by
  obtain ⟨j,hj⟩ := g.flip.pick u
  have hj' := ((g.flip.member u).mp hj).1
  have id := (g.flip.unique hj' u).mp hj
  have hn : j ∉ t.val := fun h => ne (((g.flip.unique hj' t).mp h).symm.trans id)
  have e := assocHit (complete M q) (inr t) (inl j)
  rw [completeFlip] at e
  simp_rw [g.flip.hitOld, mul_add, mul_one, mul_ite, mul_zero] at e
  rw [sum_add_distrib,←deg,g.allDeg,sum_ite_eq',ite_eq_left (mem_univ _)] at e
  have hz : complete M q (inr t) (inl j) = 0 := by simp [complete,inc,hn]
  rw [hz,zero_mul,add_zero,Fintype.sum_sum_type] at e
  have left : ∑ i : α, hit (complete M q) (inr t) (inl i) * complete M q (inl i) (inl j) = q := by
    simp_rw [g.hitOld]; simp only [reduceCtorEq,ite_false,add_zero,one_mul]
    change deg (swap M) univ j = q
    rw [g.flip.degrees,flag0 hj',add_zero]
  rw [left] at e
  have right := g.flip.incSum j (fun v => hit (complete M q) (inr t) (inr v))
  rw [dite_eq_left hj',id] at right
  simp_rw [mul_comm (inc (swap M) q j _)] at right
  change q + (∑ v, hit (complete M q) (inr t) (inr v) * inc (swap M) q j v) = _ at e
  rw [right] at e
  omega

omit [Fintype α] in
theorem free_of_hit (bit : ∀ i j, M i j = 0 ∨ M i j = 1)
    (pairs : ∀ i j, i ≠ j → hit M i j = 1) : Free M := by
  refine ⟨bit,?_⟩
  intro i k j l ne a b c d
  by_contra h
  have pos (x : β) : 0 ≤ M i x * M k x := by
    rcases bit i x with z|z <;> rcases bit k x with y|y <;> simp [z,y]
  have le : M i j * M k j ≤ ∑ x ∈ univ.erase l, M i x * M k x :=
    single_le_sum (fun x _ => pos x) (mem_erase.mpr ⟨h,mem_univ _⟩)
  rw [sum_erase_eq_sub (mem_univ l),←hit,pairs i k ne,a,b,c,d] at le
  omega

theorem Large.freeFull (g : Large M q s) : Free (complete M q) := by
  apply free_of_hit g.bits
  intro i j ne
  cases j with
  | inl j => rw [g.hitOld,ite_eq_right ne,add_zero]
  | inr t =>
    cases i with
    | inl i => exact g.mixed i t
    | inr u => exact g.newPair u t (fun e => ne (congrArg inr e))

theorem Large.allCard (g : Large M q s) :
    ((univ : Finset (α ⊕ Classes (swap M) q)).card : ℤ) = planeSize q := by
  have a := g.na
  rw [card_univ] at a
  rw [card_univ,Fintype.card_sum,Int.natCast_add,g.flip.num,a]
  unfold side planeSize; ring

theorem Large.extension (g : Large M q s) : Plane q (complete M q) univ univ := by
  refine ⟨g.freeFull,g.allCard,g.flip.allCard,fun i _ => g.allDeg i,?_⟩
  rw [completeFlip]; exact fun j _ => g.flip.allDeg j

theorem Large.subplane (g : Large M q s) : Plane s (added M q) univ univ := by
  refine ⟨⟨fun i j => g.bits (inr i) (inr j),?_⟩,?_,?_,fun i _ => g.addDeg i,?_⟩
  · intro i k j l ne a b c d
    exact Sum.inr.inj (g.freeFull.rect (i := inr i) (i' := inr k) (j := inr j) (j' := inr l)
      (fun e => ne (Sum.inr.inj e)) a b c d)
  · rw [card_univ,g.flip.num]
  · rw [card_univ,g.num]
  · rw [addedFlip]; exact fun j _ => g.flip.addDeg j

theorem threshold_power (hs : 2 ≤ s) : threshold s ≤ s^4 := by
  unfold threshold
  nlinarith [mul_nonneg (sq_nonneg (s-2)) (sq_nonneg s),
    mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg s),sq_nonneg (s-2)]

theorem completion (hs : 2 ≤ s) (hq : rebuildOrder s ≤ q) (f : Free M)
    (a : ((univ : Finset α).card : ℤ) = side q (planeSize s))
    (b : ((univ : Finset β).card : ℤ) = side q (planeSize s))
    (e : mass M univ univ = subBound q s) :
    Plane q (complete M q) univ univ ∧ Plane s (added M q) univ univ := by
  have g : Large M q s := ⟨⟨hs,(max_le_iff.mp hq).2,f,a,b,e⟩,(max_le_iff.mp hq).1⟩
  exact ⟨g.extension,g.subplane⟩

end ZarRamsey
