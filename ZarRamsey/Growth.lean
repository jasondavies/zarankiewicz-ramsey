module

public import ZarRamsey.Ramsey

@[expose] public section
namespace ZarRamsey

/-- Explicit integer version of the asymptotic bound. With x = (q/2)^(1/3),
the witness s lies in (x−2,x], so the loss from replacing x² by s²+s
is at most 3x. -/
theorem growth {q : ℤ} (hq : 128 ≤ q) :
    ∃ s : ℤ, 3 ≤ s ∧ 2*(s+1)^3 ≤ q ∧ q < 2*(s+2)^3 ∧
      Forces q (q^2+q-s^2-s) := by
  have ex : ∃ n : ℕ, q < 2*((n : ℤ)+5)^3 := by
    refine ⟨q.toNat,?_⟩
    rw [show (q.toNat : ℤ) = q by omega]
    linarith only [hq,mul_nonneg (sq_nonneg q) (show 0 ≤ q+15 by omega)]
  let n := Nat.find ex
  have up : q < 2*((n:ℤ)+5)^3 := Nat.find_spec ex
  have bot : 2*((n:ℤ)+4)^3 ≤ q := by
    by_cases z : n = 0
    · rw [z]; norm_num; exact hq
    have w := Nat.find_min ex (show n-1 < n by omega)
    rw [show ((n-1 : ℕ) : ℤ) = (n:ℤ)-1 by omega,
      show (n:ℤ)-1+5 = (n:ℤ)+4 by ring] at w
    exact le_of_not_gt w
  refine ⟨n+3,by omega,?_,?_,growing (by omega) ?_⟩
  · rwa [show (n:ℤ)+3+1 = (n:ℤ)+4 by ring]
  · rwa [show (n:ℤ)+3+2 = (n:ℤ)+5 by ring]
  · unfold threshold
    linarith only [bot,sq_nonneg (n:ℤ),Int.natCast_nonneg n]

end ZarRamsey
