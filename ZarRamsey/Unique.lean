module

public import ZarRamsey.Completion

@[expose] public section

open Finset Function
open Sum (inl inr)
open scoped Classical
namespace ZarRamsey
variable {α β U V : Type} [Fintype α] [Fintype β] [Fintype U] [Fintype V]
  {M : α → β → ℤ} {N : α ⊕ U → β ⊕ V → ℤ} {q s : ℤ}

/-- Another completion with arbitrary labels for its new points and lines. -/
structure ExtendsBy (N : α ⊕ U → β ⊕ V → ℤ) (M : α → β → ℤ) (q s : ℤ) : Prop where
  old : ∀ i j, N (inl i) (inl j) = M i j
  plane : Plane q N univ univ
  sub : Plane s (fun t c => N (inr t) (inr c)) univ univ

theorem ExtendsBy.flip (p : ExtendsBy N M q s) : ExtendsBy (swap N) (swap M) q s :=
  ⟨fun i j => p.old j i,
    ⟨p.plane.free.flip,p.plane.cols,p.plane.rows,p.plane.col,p.plane.row⟩,
    ⟨p.sub.free.flip,p.sub.cols,p.sub.rows,p.sub.col,p.sub.row⟩⟩

theorem ExtendsBy.deficit (p : ExtendsBy N M q s) (g : Large M q s) (i : α) :
    ∑ v, N (inl i) (inr v) = 1 - flag M q i := by
  have z := p.plane.row (inl i) (mem_univ _)
  rw [deg,Fintype.sum_sum_type] at z
  simp_rw [p.old] at z
  rw [←deg,g.degrees] at z
  omega

theorem ExtendsBy.classOf (p : ExtendsBy N M q s) (g : Large M q s) (v : V) :
    ∃ c : Classes M q, ∀ i, N (inl i) (inr v) = inc M q i c := by
  let S := univ.filter fun i => N (inl i) (inr v) = 1
  have sz : (S.card : ℤ) = q-s := by
    have z := p.plane.col (inr v) (mem_univ _)
    rw [deg,Fintype.sum_sum_type] at z
    have a := p.sub.col v (mem_univ _)
    change (∑ i, N (inl i) (inr v)) + deg (swap (fun t c => N (inr t) (inr c))) univ v = _ at z
    rw [a] at z
    unfold S
    rw [← sum_boole]
    have e : ∑ i, (if N (inl i) (inr v) = 1 then (1 : ℤ) else 0) =
        ∑ i, N (inl i) (inr v) := by
      apply sum_congr rfl; intro i _
      rcases p.plane.free.bit (inl i) (inr v) with f|f <;> simp [f]
    rw [e]; omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by have := g.dpos; omega)
  have a := (mem_filter.mp hi).2
  have li : i ∈ low M q := by
    have le : N (inl i) (inr v) ≤ ∑ w, N (inl i) (inr w) :=
      single_le_sum (fun w _ => p.plane.free.nonneg _ _) (mem_univ v)
    rw [p.deficit g,a] at le
    rw [memLow]; unfold flag at *; split <;> split at le <;> omega
  let c := cls M q li
  have sub : S ⊆ c.val := by
    intro k hk
    by_cases eq : i = k
    · exact eq ▸ g.self li
    have e : hit M i k = 0 := by
      apply sum_eq_zero; intro j _
      rcases g.free.bit i j with b|b
      · rw [b,zero_mul]
      rcases g.free.bit k j with d|d
      · rw [d,mul_zero]
      have z := p.plane.free.rect (i := inl i) (i' := inl k) (j := inr v) (j' := inl j)
        (fun h => eq (Sum.inl.inj h)) a (mem_filter.mp hk).2
        ((p.old _ _).trans b) ((p.old _ _).trans d)
      cases z
    exact memPart.mpr (by simp [W,eq,e])
  have co := g.card c
  have eq := eq_of_subset_of_card_le sub (by omega)
  refine ⟨c,fun k => ?_⟩
  rw [inc,←eq]
  rcases p.plane.free.bit (inl k) (inr v) with h|h <;> simp [S,h]

theorem ExtendsBy.labels (p : ExtendsBy N M q s) (g : Large M q s) :
    ∃ f : V ≃ Classes M q, ∀ v i, N (inl i) (inr v) = inc M q i (f v) := by
  choose f e using p.classOf g
  have inj : Injective f := by
    intro v w h
    by_contra ne
    obtain ⟨i,hi⟩ := g.pick (f v)
    have le : N (inl i) (inr v) ≤ ∑ u ∈ univ.erase w, N (inl i) (inr u) :=
      single_le_sum (fun u _ => p.plane.free.nonneg _ _) (mem_erase.mpr ⟨ne,mem_univ _⟩)
    rw [sum_erase_eq_sub (mem_univ _),p.deficit g,e,e,←h,inc,ite_eq_left hi] at le
    unfold flag at le; split at le <;> omega
  have sz : Fintype.card V = Fintype.card (Classes M q) := by
    have z := p.sub.cols
    rw [card_univ] at z
    exact_mod_cast z.trans g.num.symm
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,sz⟩),e⟩

/-- Any other completion is the canonical one after relabelling only the
new points and lines. A nonempty block forbids the corresponding incidence,
and the degree in the subplane forces all remaining entries. -/
theorem ExtendsBy.uniqueCompletion (g : Large M q s) (p : ExtendsBy N M q s) :
    ∃ (e : U ≃ Classes (swap M) q) (f : V ≃ Classes M q),
      ∀ i j, N i j = complete M q (Sum.map id e i) (Sum.map id f j) := by
  obtain ⟨e,he⟩ := p.flip.labels g.flip
  obtain ⟨f,hf⟩ := p.labels g
  have eq (t : U) (v : V) : N (inr t) (inr v) = added M q (e t) (f v) := by
    have le (w : V) (_ : w ∈ univ) : N (inr t) (inr w) ≤ added M q (e t) (f w) := by
      unfold added onBlock
      split
      · rename_i a
        obtain ⟨i,hi,j,hj,b⟩ := a
        rcases p.plane.free.bit (inr t) (inr w) with z|z
        · omega
        have x : N (inr t) (inl j) = 1 := (he t j).trans (by simp [inc,hj])
        have y : N (inl i) (inr w) = 1 := (hf w i).trans (by simp [inc,hi])
        have bad := p.plane.free.rect (by simp) ((p.old i j).trans b) x y z
        cases bad
      · rcases p.plane.free.bit (inr t) (inr w) with z|z <;> omega
    have eqsum : ∑ w, N (inr t) (inr w) = ∑ w, added M q (e t) (f w) := by
      rw [Equiv.sum_comp f (added M q (e t))]
      exact (p.sub.row t (mem_univ _)).trans (g.addDeg (e t)).symm
    exact (sum_eq_sum_iff_of_le le).mp eqsum v (mem_univ _)
  refine ⟨e,f,?_⟩
  rintro (i|t) (j|v)
  · exact p.old i j
  · exact hf v i
  · exact he t j
  · exact eq t v

/-- A plane containing the given marks cannot fill an old zero. The remaining
incidences then force the new block to attain the plane bound as well. -/
theorem Tight.forcedSubplane (g : Tight M q s) (p : Plane q N univ univ)
    (keeps : ∀ i j, M i j = 1 → N (inl i) (inl j) = 1) : ExtendsBy N M q s := by
  let R (i : α) (j : β) := N (inl i) (inl j)
  let S (u : U) (v : V) := N (inr u) (inr v)
  have oldFree : Free R := by
    refine ⟨fun i j => p.free.bit _ _,?_⟩
    intro i k j l ne a b c d
    exact Sum.inl.inj (p.free.rect (i := inl i) (i' := inl k) (j := inl j) (j' := inl l)
      (fun e => ne (Sum.inl.inj e)) a b c d)
  have newFree : Free S := by
    refine ⟨fun i j => p.free.bit _ _,?_⟩
    intro i k j l ne a b c d
    exact Sum.inr.inj (p.free.rect (i := inr i) (i' := inr k) (j := inr j) (j' := inr l)
      (fun e => ne (Sum.inr.inj e)) a b c d)
  have le (i) (j) (_ : j ∈ univ) : M i j ≤ R i j := by
    rcases g.free.bit i j with a|a
    · rw [a]; exact oldFree.nonneg _ _
    exact a.le.trans (keeps i j a).symm.le
  have rowLe (i) (_ : i ∈ univ) : deg M univ i ≤ deg R univ i := sum_le_sum (le i)
  have e : mass M univ univ = mass R univ univ := by
    refine le_antisymm (sum_le_sum rowLe) ?_
    rw [g.total]
    exact tightUpper g.hs g.hq R univ univ oldFree g.na g.nb
  have old (i j) : N (inl i) (inl j) = M i j := by
    have w := (sum_eq_sum_iff_of_le rowLe).mp e i (mem_univ _)
    exact ((sum_eq_sum_iff_of_le (le i)).mp w j (mem_univ _)).symm
  have nu : ((univ : Finset U).card : ℤ) = planeSize s := by
    have a := g.na
    have z := p.rows
    simp only [card_univ,Fintype.card_sum,Nat.cast_add,side,planeSize] at a z ⊢
    omega
  have nv : ((univ : Finset V).card : ℤ) = planeSize s := by
    have a := g.nb
    have z := p.cols
    simp only [card_univ,Fintype.card_sum,Nat.cast_add,side,planeSize] at a z ⊢
    omega
  have total : mass S univ univ = planeSize s * (s+1) := by
    have h := sum_congr (s₁ := univ) rfl (fun (i : α) _ => p.row (inl i) (mem_univ _))
    have k := sum_congr (s₁ := univ) rfl (fun (v : V) _ => p.col (inr v) (mem_univ _))
    simp only [deg,Fintype.sum_sum_type,swap,sum_add_distrib,sum_const,nsmul_eq_mul,g.na,nv,old] at h k
    rw [sum_comm, sum_comm (s := (univ : Finset V))] at k
    change mass M univ univ + _ = _ at h
    change _ + mass S univ univ = _ at k
    rw [g.total] at h
    unfold subBound side bound at h
    unfold planeSize at h k ⊢
    linarith
  exact ⟨old,p,newFree.planeAt (by have := g.hs; omega) nu nv total.ge⟩

/-- Uniqueness for arbitrary completions preserving the old marks. -/
theorem Large.uniqueCompletion (g : Large M q s) (p : Plane q N univ univ)
    (keeps : ∀ i j, M i j = 1 → N (inl i) (inl j) = 1) :
    ∃ (e : U ≃ Classes (swap M) q) (f : V ≃ Classes M q),
      ∀ i j, N i j = complete M q (Sum.map id e i) (Sum.map id f j) :=
  ExtendsBy.uniqueCompletion g (g.toTight.forcedSubplane p keeps)

end ZarRamsey
