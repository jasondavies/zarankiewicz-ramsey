module

public import ZarRamsey.Deficiency

@[expose] public section
noncomputable section
open Finset Function
namespace ZarRamsey.Uniform

set_option maxHeartbeats 1200000
variable {α β : Type} {M : α → β → ℤ} {A : Finset α} {B : Finset β}
  {q : ℤ} {s r n a u v : ℝ}

theorem secondMoment (f : Free M) (S : Finset α) (B : Finset β) :
    mass M S B ^ 2 - B.card * mass M S B ≤ (B.card:ℤ)*S.card*(S.card-1 : ℤ) := by
  let x := deg (swap M) S
  have t : ∑ j ∈ B, x j*(x j-1) ≤ (S.card:ℤ)*(S.card-1) :=
    f.cross B (Subset.refl S)
  have cs := sum_mul_sq_le_sq_mul_sq B x (fun _ => (1:ℤ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at cs
  have eq : ∑ j ∈ B, x j*(x j-1) = (∑ j ∈ B, x j^2) - ∑ j ∈ B, x j := by
    rw [←sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [eq] at t
  rw [turn]
  change (∑ j ∈ B, x j)^2 - _ * ∑ j ∈ B, x j ≤ _
  linarith only [cs,mul_le_mul_of_nonneg_left t (Int.natCast_nonneg B.card)]

theorem centred (M : α → β → ℤ) (S : Finset α) (V : Finset β) (b : ℝ) :
    (∑ j ∈ V, deg (swap M) S j*(deg (swap M) S j-1) : ℤ) =
      (2*b-1)*(mass M S V : ℝ)-V.card*b^2+dev (swap M) V S b := by
  rw [turn]
  unfold dev mass
  push_cast
  rw [mul_sum,← nsmul_eq_mul,←sum_const,←sum_sub_distrib,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem bothPairs (f : Free M) (g : Params q s r n a)
    (nb : (B.card : ℝ) = n) (A : Finset α) (u : ℝ) :
    let S := heavy M A B q
    let T := heavy (swap M) B A q
    let U := light (swap M) B A q
    let P := (mass M S B : ℝ)-(q+1)*S.card
    pair q s r n S.card T.card (mass M S T) u P +
      dev (swap M) T S (q+1-r+u)+dev (swap M) U S (q-s^2+u) ≤ 0 := by
  intro S T U P
  have t := f.cross B (Subset.refl S)
  rw [← splitSum (swap M) B A q] at t
  have tt : ((∑ j ∈ T, deg (swap M) S j*(deg (swap M) S j-1) : ℤ) : ℝ) +
      ((∑ j ∈ U, deg (swap M) S j*(deg (swap M) S j-1) : ℤ) : ℝ) ≤
      (S.card:ℝ)*(S.card-1) := by exact_mod_cast t
  rw [centred M S T (q+1-r+u),centred M S U (q-s^2+u)] at tt
  have sz : (T.card : ℝ)+U.card = n := by
    rw [←nb]; exact_mod_cast splitCard (swap M) B A q
  have sum : (mass M S U : ℝ) = (mass M S B : ℝ) - mass M S T := by
    rw [turn M S U,turn M S B,turn M S T]
    exact_mod_cast eq_sub_of_add_eq' (splitSum (swap M) B A q (deg (swap M) S))
  rw [sum,show (U.card : ℝ) = n-T.card by linarith only [sz],g.hr] at tt
  unfold pair P
  rw [g.hr]
  linarith only [tt]

theorem totalDef (M : α → β → ℤ) (A : Finset α) (B : Finset β) (q : ℤ) :
    mass M A B = mass M (heavy M A B q) B +
      q*(A.card-(heavy M A B q).card : ℤ) - deficit M A B q := by
  unfold mass deficit
  rw [← splitSum M A B q (deg M B),sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [congrArg (q * ·) (splitCard M A B q)]

def shift (M : α → β → ℤ) (A : Finset α) (B : Finset β) (q : ℤ) (a : ℝ) :=
  (((heavy M A B q).card : ℝ)-a)/q

theorem measure (f : Free M) (g : Params q s r n a) (na : (A.card : ℝ) = n)
    (nb : (B.card : ℝ) = n) :
    let S := heavy M A B q
    let T := heavy (swap M) B A q
    let u := shift M A B q a
    let v := shift (swap M) B A q a
    Count q s r n a (mass M A B) (mass M S T) S.card T.card u v
      ((mass M S B : ℝ)-(q+1)*S.card) (deficit M A B q) (loss M A B q)
      (dev M S T (q+1-r+v)) (dev M (light M A B q) T (q-s^2+v))
      (deficit (swap M) B A q) (loss (swap M) B A q)
      (dev (swap M) T S (q+1-r+u)) (dev (swap M) (light (swap M) B A q) S (q-s^2+u)) := by
  intro S T u v
  obtain ⟨dp,de⟩ := costs f A B q
  refine ⟨⟨?_,Nat.cast_nonneg _,?_,by exact_mod_cast dp,by exact_mod_cast de,
    sum_nonneg fun _ _ => sq_nonneg _,sum_nonneg fun _ _ => sq_nonneg _⟩,?_,?_,?_,
    bothPairs f g nb A u,fun us => charge f g na B us v⟩
  · have qp : (q:ℝ) ≠ 0 := by linarith [g.basic.2.2.1]
    unfold u shift S
    rw [mul_div_cancel₀ _ qp]
    ring
  · apply sub_nonneg.mpr
    exact_mod_cast (totals M A B q).1
  · rw [←na,totalDef M A B q]
    push_cast
    unfold S; ring
  · rw [←na,add_sub_cancel]
    exact_mod_cast crossing f A B q
  · rw [←nb,add_sub_cancel]
    have h := secondMoment f S B
    rw [mul_assoc (B.card:ℤ)] at h
    rw [mul_assoc (B.card:ℝ)]
    exact_mod_cast h

theorem equality (f : Free M) (g : Params q s r n a) (na : (A.card : ℝ) = n)
    (nb : (B.card : ℝ) = n) (he : (q:ℝ)*n+a ≤ mass M A B) :
    let S := heavy M A B q
    let T := heavy (swap M) B A q
    (mass M A B : ℝ) = q*n+a ∧ (S.card : ℝ) = a ∧
    (mass M S B : ℝ) = (q+1)*S.card ∧
    dev M (light M A B q) T (q-s^2) = 0 ∧ dev M S T (q+1-r) = 0 := by
  intro S T
  have c := measure f g na nb
  have d := measure f.flip g nb na
  dsimp only at c d
  rw [show swap (swap M) = M from rfl,←turn M A B,←turn M S T] at d
  have xp : (0:ℝ) ≤ mass M S T := by
    exact_mod_cast (show 0 ≤ mass M S T from
      sum_nonneg fun i _ => sum_nonneg fun j _ => f.nonneg i j)
  obtain ⟨total,card,hp,il,jh⟩ := rigid g c d he xp
  have y : (T.card : ℝ) = a := by
    have t := rigid g d c he xp
    exact t.2.1
  have zero : shift (swap M) B A q a = 0 := by
    change ((T.card : ℝ)-a)/q = 0
    simp [y]
  rw [zero,add_zero] at il jh
  exact ⟨total,card,sub_eq_zero.mp hp,il,jh⟩

theorem blocks (f : Free M) (g : Params q s r n a) (na : (A.card : ℝ) = n)
    (nb : (B.card : ℝ) = n) (he : (q:ℝ)*n+a ≤ mass M A B) :
    let S := heavy M A B q
    let T := heavy (swap M) B A q
    (S.card : ℝ) = a ∧
    (∀ i ∈ S, deg M B i = q+1 ∧ (deg M T i : ℝ) = q+1-r) ∧
    (∀ i ∈ light M A B q, deg M B i = q ∧ (deg M T i : ℝ) = q-s^2) := by
  intro S T
  obtain ⟨total,card,hp,il,jh⟩ := equality f g na nb he
  have p : mass M S B = (q+1)*S.card := by exact_mod_cast hp
  have t : deficit M A B q = 0 := by
    have dt : (deficit M A B q : ℝ) = 0 := by
      rw [totalDef M A B q] at total
      push_cast at total
      rw [na,hp,card] at total
      linarith only [total]
    exact_mod_cast dt
  refine ⟨card,?_,?_⟩
  · have d : ∑ i ∈ S, (deg M B i-(q+1)) = 0 := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,show (∑ i ∈ S, deg M B i) = _ from p]
      ring
    have z := (sum_eq_zero_iff_of_nonneg (fun i hi =>
      show 0 ≤ deg M B i-(q+1) by have := (mem_filter.mp (show i ∈ S from hi)).2; omega)).mp d
    intro i hi
    exact ⟨sub_eq_zero.mp (z i hi), sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp jh i hi))⟩
  · intro i hi
    have d := (sum_eq_zero_iff_of_nonneg (fun j hj =>
      show 0 ≤ q-deg M B j from sub_nonneg.mpr
        (le_of_not_gt (mem_filter.mp (show j ∈ light M A B q from hj)).2))).mp t i hi
    exact ⟨(sub_eq_zero.mp d).symm, sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp il i hi))⟩

end ZarRamsey.Uniform
