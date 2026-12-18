module

public import ZarRamsey.Recognition

@[expose] public section

/-! Counting incidences between omitted points and lines. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey.Recovery
open OneSide
variable {q b c t K : ℤ}

variable {α β : Type} {M : α → β → ℤ} {A P : Finset α} {B T : Finset β} {e : ℤ}

def baseline (q b c : ℤ) := (q+1)*(planeSize q-b-c)

def Block (q b c e : ℤ) : Prop :=
  ∃ (α β : Type) (M : α → β → ℤ) (A P : Finset α) (B T : Finset β),
    Plane q M A B ∧ P ⊆ A ∧ T ⊆ B ∧ (P.card : ℤ) = b ∧ (T.card : ℤ) = c ∧ mass M P T = e

def Best (q b c e : ℤ) := Block q b c e ∧ ∀ z, Block q b c z → z ≤ e

def restrict (M : α → β → ℤ) (A : Finset α) (B : Finset β) (i : A) (j : B) := M i.val j.val

theorem restrictFree (f : Free M) (A : Finset α) (B : Finset β) : Free (restrict M A B) := by
  refine ⟨fun _ _ => f.bit _ _,?_⟩
  intro i k j l ne w x y z
  exact Subtype.ext (f.rect (i := i.val) (i' := k.val) (j := j.val) (j' := l.val)
    (fun h => ne (Subtype.ext h)) w x y z)

theorem restrictMass (M : α → β → ℤ) (A : Finset α) (B : Finset β) :
    mass (restrict M A B) univ univ = mass M A B := by
  change ∑ i ∈ A.attach, ∑ j ∈ B.attach, M i.val j.val = _
  simp only [sum_attach]
  rw [sum_attach A (fun i => ∑ j ∈ B, M i j)]
  rfl

theorem countRemainder (p : Plane q M A B) (s : P ⊆ A) (t : T ⊆ B)
    (cp : (P.card : ℤ) = b) (ct : (T.card : ℤ) = c) :
    mass M (A \ P) (B \ T) = baseline q b c + mass M P T := by
  have r : mass M P B = b*(q+1) := by
    rw [mass,sum_congr rfl (fun i hi => p.row i (s hi)),sum_const,nsmul_eq_mul,cp]
  have a : mass M A B = planeSize q*(q+1) := by
    rw [mass,sum_congr rfl p.row,sum_const,nsmul_eq_mul,p.rows]
  have l : mass M A T = c*(q+1) := by
    rw [turn,mass,sum_congr rfl (fun j hj => p.col j (t hj)),sum_const,nsmul_eq_mul,ct]
  have u (X : Finset α) : mass M X (B \ T) = mass M X B - mass M X T := by
    rw [turn,turn M X B,turn M X T]
    exact sum_sdiff_eq_sub t
  have v : mass M (A \ P) (B \ T) = mass M A (B \ T) - mass M P (B \ T) :=
    sum_sdiff_eq_sub s
  rw [v,u,u,r,a,l,baseline]
  ring

theorem Block.delete (h : Block q b c e) :
    ∃ (α β : Type) (M : α → β → ℤ) (A : Finset α) (B : Finset β),
      Free M ∧ (A.card : ℤ) = side q b ∧ (B.card : ℤ) = side q c ∧
        mass M A B = baseline q b c + e := by
  obtain ⟨_,_,M,A,P,B,T,p,a,v,s,t,rfl⟩ := h
  refine ⟨_,_,M,A \ P,B \ T,p.free,?_,?_,countRemainder p a v s t⟩
  · rw [card_sdiff_of_subset a,Nat.cast_sub (card_le_card a),p.rows,s]; rfl
  · rw [card_sdiff_of_subset v,Nat.cast_sub (card_le_card v),p.cols,t]; rfl

end ZarRamsey.Recovery
