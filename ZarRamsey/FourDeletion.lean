module

public import ZarRamsey.FourRows
public import ZarRamsey.OmittedBlock
public import ZarRamsey.Triangle

@[expose] public section

/-! In the equality case the four deleted points and lines always
form a near-pencil. The off-line point and the triple are forced. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey.Recovery
open OneSide
variable {q b c t K : ℤ}

variable {α β : Type} {M : α → β → ℤ} {A : Finset α} {B : Finset β}

def NearPencil (M : α → β → ℤ) (A : Finset α) (B : Finset β) : Prop :=
  ∃ p ∈ A, ∃ j ∈ B, M p j = 0 ∧
    (∀ i ∈ A, i ≠ p → M i j = 1) ∧
    ∀ k ∈ B, k ≠ j → M p k = 1 ∧ ∃! i, i ∈ A ∧ i ≠ p ∧ M i k = 1

theorem fourSmall : Upper 4 9 := by
  intro α β M A B f a b
  have z := (tangent B (deg (swap M) A) 2).trans (f.cross B (Subset.refl A))
  rw [a,b,←mass,←turn M] at z
  omega

theorem triple (f : Free M) (a : (A.card : ℤ) = 4) (b : (B.card : ℤ) = 4)
    (e : mass M A B = 9) :
    ∃ j ∈ B, deg (swap M) A j = 3 ∧ ∀ k ∈ B, 2 ≤ deg (swap M) A k := by
  have z := f.cross B (Subset.refl A)
  rw [←pairLine _ _ 2,←mass,←turn M,e,a,b] at z
  have u : ∑ k ∈ B, (2-deg (swap M) A k)*(2-deg (swap M) A k+1) = 0 :=
    le_antisymm (by omega) (sum_nonneg fun _ _ => cons _)
  have v (k) (hk : k ∈ B) : deg (swap M) A k = 2 ∨ deg (swap M) A k = 3 := by
    have t := (sum_eq_zero_iff_of_nonneg (fun _ _ => cons _)).mp u k hk
    rcases mul_eq_zero.mp t with r|r <;> omega
  have ex : ∃ j ∈ B, deg (swap M) A j = 3 := by
    by_contra! h
    rw [turn,mass,sum_congr rfl (fun k hk => (v k hk).resolve_right (h k hk)),sum_const,
      nsmul_eq_mul,b] at e
    contradiction
  obtain ⟨j,hj,w⟩ := ex
  exact ⟨j,hj,w,fun k hk => by have := v k hk; omega⟩

theorem nearPencil (f : Free M) (a : (A.card : ℤ) = 4) (b : (B.card : ℤ) = 4)
    (e : mass M A B = 9) : NearPencil M A B := by
  obtain ⟨j,hj,v,low⟩ := triple f a b e
  let S := A.filter fun i => M i j = 1
  have sz : (S.card : ℤ) = 3 := by
    unfold S
    rw [←sum_boole,←v]
    exact sum_congr rfl fun i _ => by rcases f.bit i j with z|z <;> simp [swap,z]
  have u : (A \ S).card = 1 := by
    rw [card_sdiff_of_subset (show S ⊆ A from filter_subset _ _)]
    omega
  obtain ⟨p,eq⟩ := card_eq_one.mp u
  obtain ⟨hp,np⟩ := mem_sdiff.mp (show p ∈ A \ S by simp [eq])
  have m (i) (hi : i ∈ A) (ne : i ≠ p) : M i j = 1 := by
    by_contra z
    exact ne (mem_singleton.mp (eq ▸ (mem_sdiff.mpr ⟨hi,fun t => z (mem_filter.mp t).2⟩ : i ∈ A \ S)))
  refine ⟨p,hp,j,hj,(f.bit p j).resolve_right (fun h => np (mem_filter.mpr ⟨hp,h⟩)),m,?_⟩
  intro k hk ne
  have t : deg (swap M) (A.erase p) k ≤ 1 := by
    apply le_trans _ (f.flip.common A ne)
    have l : ∑ i ∈ A.erase p, swap M k i * swap M j i ≤ ∑ i ∈ A, swap M k i * swap M j i :=
      sum_le_sum_of_subset_of_nonneg (erase_subset p A)
        (fun i _ _ => mul_nonneg (f.nonneg _ _) (f.nonneg _ _))
    apply le_trans _ l
    apply sum_le_sum
    intro i hi
    simp [swap,m i (mem_erase.mp hi).2 (mem_erase.mp hi).1]
  have z : deg (swap M) (A.erase p) k = deg (swap M) A k - M p k := sum_erase_eq_sub hp
  have := low k hk
  have := f.bit p k
  have a : M p k = 1 := by omega
  have h : deg (swap M) (A.erase p) k = 1 := by omega
  obtain ⟨i,hi,mark⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  obtain ⟨ip,ia⟩ := mem_erase.mp hi
  have v := (f.bit i k).resolve_left mark
  refine ⟨a,i,⟨ia,ip,v⟩,?_⟩
  rintro x ⟨hx,xp,bx⟩
  by_contra u
  exact ne (f.rect u bx v (m x hx xp) (m i ia ip))

variable [Fintype α] [Fintype β]

theorem fourDeletion (hq : 2 ≤ q) (free : Free M)
    (rows : (Fintype.card α : ℤ) = side q 4) (cols : (Fintype.card β : ℤ) = side q 4)
    (total : bound q 4 9 ≤ mass M univ univ) :
    UniqueCompletion q M ∧
    ∀ {γ δ : Type} [Fintype γ] [Fintype δ] {N : γ → δ → ℤ} {f : α ↪ γ} {g : β ↪ δ},
      IntoPlane q M N f g → (∀ i j, N (f i) (g j) = M i j) ∧
        NearPencil N (outside f) (outside g) := by
  have unique : UniqueCompletion q M := by
    by_cases e : q = 2
    · subst q
      norm_num [side,bound] at rows cols total
      exact Triangle.unique ⟨free,by omega,by omega,total⟩
    exact Four.unique ⟨by omega,free,rows,cols,total⟩
  refine ⟨unique,?_⟩
  intro γ δ _ _ N f g h
  have a := outsideCard f (by simpa using h.plane.rows) rows
  have b := outsideCard g (by simpa using h.plane.cols) cols
  have v := fourSmall _ _ _ h.plane.free a b
  have lo := h.dense free rows cols
  rw [show bound q 4 9 = baseline q 4 4 + 9 by unfold baseline planeSize bound; ring] at total
  have e : mass N (outside f) (outside g) = 9 := by omega
  have best : Best q 4 4 9 := by
    refine ⟨e ▸ h.block rows cols,?_⟩
    rintro z ⟨_,_,L,_,P,_,T,p,_,_,x,y,rfl⟩
    exact fourSmall L P T p.free x y
  exact ⟨(h.exact free rows cols best (by omega)).2,nearPencil h.plane.free a b e⟩

theorem fourIffPlane (hq : 2 ≤ q) :
    Exact (side q 4) (bound q 4 9) ↔ HasPlane q := by
  constructor
  · rintro ⟨_,α,β,M,A,B,f,a,b,e⟩
    exact (fourDeletion hq (restrictFree f A B) (by simpa using a)
      (by simpa using b) (by rw [restrictMass,e])).1.existsPlane
  rintro ⟨_,_,_,_,_,p⟩
  exact p.four (by omega)

end ZarRamsey.Recovery
