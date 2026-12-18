module

public import ZarRamsey.Tables

@[expose] public section

open Finset
namespace ZarRamsey

/-- Every q-colouring of the n by n grid contains a monochromatic rectangle. -/
def Forces (q n : ℤ) : Prop :=
  ∀ c : Fin n.toNat → Fin n.toNat → Fin q.toNat,
    ∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧ c i j = c i' j ∧ c i j = c i j' ∧ c i j = c i' j'

theorem pigeonhole {q n z : ℤ} (hq : 0 ≤ q) (hn : 0 ≤ n)
    (upper : Upper n z) (gap : q*z < n^2) : Forces q n := by
  intro c
  by_contra bad
  let M := fun (t : Fin q.toNat) i j => if c i j = t then (1:ℤ) else 0
  have free (t) : Free (M t) := by
    constructor
    · intro i j; simp only [M]; split <;> simp
    · intro i i' j j' h e₁ e₂ e₃ e₄
      simp [M] at e₁ e₂ e₃ e₄
      by_contra d
      exact bad ⟨i,i',j,j',h,d,e₁.trans e₂.symm,e₁.trans e₃.symm,e₁.trans e₄.symm⟩
  have sz : ((univ : Finset (Fin n.toNat)).card : ℤ) = n := by
    simp; omega
  have total := sum_le_sum (s := univ) fun t _ => upper (M t) univ univ (free t) sz sz
  unfold mass deg at total
  rw [sum_comm, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at total
  have ht (i : Fin n.toNat) : (∑ t, ∑ j, M t i j) = n := by
    rw [sum_comm]
    simpa [M] using sz
  simp_rw [ht] at total
  rw [sum_const, nsmul_eq_mul,sz,show (q.toNat : ℤ) = q by omega] at total
  linarith

variable {q s : ℤ}

theorem ramsey7 (hq : 7 ≤ q) : Forces q (q^2+q-3) := by
  have eq : q^2+q-3 = side q 4 := by unfold side; ring
  rw [eq]
  apply pigeonhole (by omega) (by unfold side; nlinarith) (four (q := q) (by omega))
  unfold bound side
  linarith only [sq_nonneg (q-7), hq]

theorem ramsey10 (hq : 10 ≤ q) : Forces q (q^2+q-4) := by
  have eq : q^2+q-4 = side q 5 := by unfold side; ring
  rw [eq]
  apply pigeonhole (by omega) (by unfold side; nlinarith) (five (q := q) (by omega))
  unfold bound side
  linarith only [sq_nonneg (q-10), hq]

theorem ramsey14 (hq : 14 ≤ q) : Forces q (q^2+q-5) := by
  have eq : q^2+q-5 = side q 6 := by unfold side; ring
  rw [eq]
  apply pigeonhole (by omega) (by unfold side; nlinarith) (sixLarge (q := q) (by omega))
  unfold bound side
  linarith only [sq_nonneg (q-14), hq]

theorem ramsey19 (hq : 19 ≤ q) : Forces q (q^2+q-6) := by
  have eq : q^2+q-6 = side q 7 := by unfold side; ring
  rw [eq]
  apply pigeonhole (by omega) (by unfold side; nlinarith) (seven (q := q) (by omega))
  unfold bound side
  linarith only [sq_nonneg (q-19), hq]

theorem ramsey22 (hq : 22 ≤ q) : Forces q (q^2+q-7) := by
  have eq : q^2+q-7 = side q 8 := by unfold side; ring
  rw [eq]
  apply pigeonhole (by omega) (by unfold side; nlinarith) (upper8 (q := q) (by omega))
  unfold bound side
  linarith only [sq_nonneg (q-22), hq]

theorem ramsey26 (hq : 26 ≤ q) : Forces q (q^2+q-8) := by
  have eq : q^2+q-8 = side q 9 := by unfold side; ring
  rw [eq]
  apply pigeonhole (by omega) (by unfold side; nlinarith) (upper9 (q := q) (by omega))
  unfold bound side
  linarith only [sq_nonneg (q-26), hq]

theorem ramsey34 (hq : 34 ≤ q) : Forces q (q^2+q-9) := by
  have eq : q^2+q-9 = side q 10 := by unfold side; ring
  rw [eq]
  apply pigeonhole (by omega) (by unfold side; nlinarith) (upper10 (q := q) (by omega))
  unfold bound side
  linarith only [sq_nonneg (q-34), hq]

theorem ramsey44 (hq : 44 ≤ q) : Forces q (q^2+q-10) := by
  have eq : q^2+q-10 = side q 11 := by unfold side; ring
  rw [eq]
  apply pigeonhole (by omega) (by unfold side; nlinarith) (upper11 (q := q) (by omega))
  unfold bound side
  linarith only [sq_nonneg (q-44), hq]

theorem growing (hs : 3 ≤ s) (hq : threshold s ≤ q) :
    Forces q (q^2+q-s^2-s) := by
  have hl := (threshold_large (s := s) (by omega)).trans hq
  have hs2 : 2*s ≤ s^2 := by nlinarith
  have eq : q^2+q-s^2-s = side q (planeSize s) := by unfold side planeSize; ring
  rw [eq]
  apply pigeonhole (by omega) (by unfold side planeSize; nlinarith)
    (subplane_upper (by omega : 2 ≤ s) hq)
  have he : 0 < q-planeSize s*(s+1)+1 := by
    unfold planeSize
    unfold threshold at hq
    linarith only [hq, mul_nonneg (sq_nonneg (s-3)) (show 0 ≤ s+5 by omega),hs]
  unfold subBound bound side
  linarith only [mul_pos (show 0 < q by omega) he, sq_nonneg (planeSize s-1)]

theorem ramsey52 (hq : 52 ≤ q) : Forces q (q^2+q-12) := by
  rw [show q^2+q-12 = q^2+q-3^2-3 by ring]
  exact growing (s := 3) (by decide) (by unfold threshold; omega)

/-- The original question, with all dimensions and colours explicit. -/
theorem noSevenColouring (c : Fin 53 → Fin 53 → Fin 7) :
    ∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧ c i j = c i' j ∧ c i j = c i j' ∧ c i j = c i' j' :=
  ramsey7 (q := 7) (by decide) c

end ZarRamsey
