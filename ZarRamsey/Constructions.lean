module

public import ZarRamsey.Geometry

@[expose] public section

open Finset
namespace ZarRamsey
namespace Coord
variable {F : Type} [Field F] [Fintype F]

def pts (F : Type) [Field F] [DecidableEq F] : Finset (Idx F) :=
  {.inl (0,0), .inl (1,0), .inl (0,1), .inl (1,1), .inr none, .inr (some 0)}

def lns (F : Type) [Field F] [DecidableEq F] : Finset (Idx F) :=
  {.inr (some 0), .inr (some 1), .inl (0,0), .inl (0,-1), .inl (1,0), .inl (-1,-1)}

set_option maxHeartbeats 1800000

omit [Fintype F] in
theorem square [DecidableEq F] :
    (pts F).card = 6 ∧ (lns F).card = 6 ∧ mass entry (pts F) (lns F) = 16 := by
  classical
  have z : (0:F) ≠ -1 := by simp
  have p : (1:F) ≠ 0 := one_ne_zero
  have v : (0:F) ≠ 1 := zero_ne_one
  simp [pts,lns,card_insert_of_notMem, mass,deg,entry,incident, sum_insert,z,p,v]

omit [Fintype F] in
theorem addCorner [DecidableEq F] :
    let P := insert (Sum.inr (some (1:F))) (pts F)
    let T := insert (Sum.inr (none : Option F)) (lns F)
    P.card = 7 ∧ T.card = 7 ∧
      mass entry P T = (if (1:F) = -1 then 21 else 20) := by
  classical
  obtain ⟨hp,ht,hm⟩ := square (F := F)
  let x : Idx F := .inr (some 1)
  let y : Idx F := .inr none
  have xp : x ∉ pts F := by simp [pts,x]
  have yl : y ∉ lns F := by simp [lns,y]
  have ex : deg entry (insert y (lns F)) x = (if (1:F) = -1 then 3 else 2) := by
    simp [lns,deg,entry,incident,x,y,sum_insert]
    split_ifs <;> grind
  have ey : deg (Function.swap entry) (pts F) y = 2 := by
    simp [pts,deg,Function.swap,entry,incident,y,sum_insert]
  intro P T
  refine ⟨?_,?_,?_⟩
  · rw [show P = insert x (pts F) from rfl,card_insert_of_notMem xp,hp]
  · rw [show T = insert y (lns F) from rfl,card_insert_of_notMem yl,ht]
  change mass entry (insert x (pts F)) (insert y (lns F)) = _
  rw [mass, sum_insert xp, ex]
  change _ + mass entry (pts F) (insert y (lns F)) = _
  rw [turn, mass, sum_insert yl,ey]
  rw [turn] at hm
  unfold mass at hm
  rw [hm]; split <;> decide

end Coord

theorem fieldOfPrimePower {n : ℕ} (hn : IsPrimePow n) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = n := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hn
  let : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite (GaloisField p k)
  exact ⟨GaloisField p k, inferInstance, inferInstance, by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']⟩

theorem conjecture5 {q : ℕ} (hq : IsPrimePow q) :
    Exact (side q 4) (bound q 4 9) := by
  obtain ⟨F,_,_,rfl⟩ := fieldOfPrimePower hq
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact Coord.plane.four (by omega)

theorem exactFive {q : ℕ} (hq : IsPrimePow q) :
    Exact (side q 5) (bound q 5 12) := by
  obtain ⟨F,_,_,rfl⟩ := fieldOfPrimePower hq
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact Coord.plane.five (by omega)

theorem exactSix {q : ℕ} (hq : IsPrimePow q) (h : 4 ≤ q) :
    Exact (side q 6) (bound q 6 16) := by
  classical
  obtain ⟨F,_,_,rfl⟩ := fieldOfPrimePower hq
  obtain ⟨hp,ht,he⟩ := Coord.square (F := F)
  exact ⟨six (by omega), Coord.plane.lower (subset_univ _) (subset_univ _)
    (by rw [hp]; decide) (by rw [ht]; decide) he⟩

end ZarRamsey
