module

public import ZarRamsey.Recognition

@[expose] public section

/-! Distinct candidate lines differ substantially. A test column through
one side of the difference meets the other side exactly once. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey.Recovery
open OneSide
variable {q b c t K : ℤ}
variable {α β : Type} [Fintype α] [Fintype β] {M : α → β → ℤ} {i x : α} {j : β}

def load (M : α → β → ℤ) (q : ℤ) (j : β) :=
  deg (swap M) (high M q) j

omit [Fintype α] [Fintype β] in
theorem covers (f : Free M) (A : Finset α) (B : Finset β)
    (h : ∀ j ∈ B, ∃ x ∈ A, M x j = 1) :
    (B.card : ℤ) ≤ mass M A B := by
  rw [turn,←mul_one (B.card : ℤ),←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro j hj
  obtain ⟨x,hx,v⟩ := h j hj
  exact le_trans v.ge (single_le_sum (fun x _ => f.nonneg x j) hx)

omit [Fintype α] [Fintype β] in
theorem smaller (f : Free M) (A : Finset α) {B C : Finset β} (s : B ⊆ C) :
    mass M A B ≤ mass M A C :=
  sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg s (fun j _ _ => f.nonneg i j)

omit [Fintype α] in
theorem meetBound (f : Free M) (A : Finset α) (ne : i ∉ A)
    {B : Finset β} (sub : B ⊆ marks M i) : mass M A B ≤ A.card := by
  apply (smaller f A sub).trans
  rw [←mul_one (A.card : ℤ),←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro x hx
  have e : deg M (marks M i) x = hit M i x := by
    rw [deg,marks,sum_filter,hit]
    exact sum_congr rfl fun j _ => by rcases f.bit i j with u|u <;> simp [u]
  rw [e]
  exact f.common _ (by rintro rfl; contradiction)

variable {P : Finset α} {y : α}

theorem test.unique (h : test M q P j) (f : Free M) (hi : i ∈ ordinary M q P) :
    ∃! x, x ∈ trace M q P i ∧ M x j = 1 := by
  let A := (marks (swap M) j).filter (· ∈ trace M q P i)
  have size : (A.card : ℤ) = 1 := by
    unfold A
    rw [←sum_boole]
    apply Eq.trans _ ((h.partition f i).trans (mem_filter.mp hi).2)
    apply sum_congr rfl
    intro x hx
    by_cases ne : i = x
    · subst x
      rw [ite_eq_left (own f hi),diag f,(mem_filter.mp hi).2]
    rcases off f q ne with e|e <;> simp [trace,h.1 hx,e]
  have iff (x) : x ∈ A ↔ x ∈ trace M q P i ∧ M x j = 1 := by simp [A,marks,swap,and_comm]
  obtain ⟨x,e⟩ := card_eq_one.mp (show A.card = 1 by omega)
  exact ⟨x,(iff x).mp (by simp [e]),fun y a => mem_singleton.mp (e ▸ (iff y).mpr a)⟩

theorem comparison (f : Free M) (hi : i ∈ ordinary M q P)
    (hy : y ∈ ordinary M q P) (hx : x ∈ trace M q P i \ trace M q P y)
    {J : Finset β} (tests : ∀ j ∈ J, test M q P j) (sub : J ⊆ marks M x) :
    (J.card : ℤ) ≤ (trace M q P y \ trace M q P i).card := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  apply le_trans _ (meetBound f _ (fun e => b (mem_sdiff.mp e).1) sub)
  apply covers f
  intro j hj
  obtain ⟨u,⟨u1,u2⟩,_⟩ := (tests j hj).unique f hy
  refine ⟨u,mem_sdiff.mpr ⟨u1,?_⟩,u2⟩
  intro u3
  have e := ((tests j hj).unique f hi).unique ⟨u3,u2⟩ ⟨a,(mem_filter.mp (sub hj)).2⟩
  exact b (e ▸ u1)

end ZarRamsey.Recovery
