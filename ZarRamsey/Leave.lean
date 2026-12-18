module

public import ZarRamsey.Regular

@[expose] public section

open Finset Function
namespace ZarRamsey
variable {α β : Type} [Fintype α] [Fintype β] {q s : ℤ} {M : α → β → ℤ}
open scoped Classical

def hit (M : α → β → ℤ) (i j : α) := ∑ t, M i t * M j t
noncomputable def W (M : α → β → ℤ) (q : ℤ) (i j : α) :=
  1 + (if i = j then q else 0) - hit M i j

omit [Fintype α] in
theorem Wsym (M : α → β → ℤ) (q : ℤ) (i j : α) : W M q i j = W M q j i := by
  unfold W hit; simp [eq_comm,mul_comm]

theorem Tight.diag (g : Tight M q s) (i : α) : W M q i i = 1-flag M q i := by
  have e : hit M i i = deg M univ i := by
    apply sum_congr rfl
    intro j _
    rcases g.free.bit i j with z|z <;> simp [z]
  simp [W,e,g.degrees]; ring

theorem Tight.wbit (g : Tight M q s) (i j : α) : W M q i j = 0 ∨ W M q i j = 1 := by
  by_cases h : i = j
  · subst j; rw [g.diag]; unfold flag; split <;> simp
  have hp : 0 ≤ hit M i j :=
    sum_nonneg fun l _ => mul_nonneg (g.free.nonneg i l) (g.free.nonneg j l)
  have hn : hit M i j ≤ 1 := g.free.common univ h
  simp only [W,h,ite_false]
  omega

theorem weight (M : α → β → ℤ) (q : ℤ) (i : α) :
    ∑ j, M i j * flag (swap M) q j = deg M (high (swap M) q) i := by
  unfold deg high heavy
  rw [sum_filter]
  apply sum_congr rfl; intro j _; unfold flag deg; split <;> simp_all

theorem Tight.wsum (g : Tight M q s) (i : α) :
    ∑ j, W M q i j = (q-s)*(1-flag M q i) := by
  have e : ∑ j, hit M i j = ∑ t, M i t * deg (swap M) univ t := by
    unfold hit deg; rw [sum_comm]; simp [mul_sum,swap]
  have b : deg M (high (swap M) q) i = q-s^2-s*flag M q i := g.flip.block i
  unfold W
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,g.na,e]
  simp only [g.flip.degrees,mul_add,sum_add_distrib,← sum_mul,weight,b]
  have d : ∑ t, M i t = q+flag M q i := g.degrees i
  rw [d]
  simp [side,planeSize]; ring

theorem Tight.wzero (g : Tight M q s) (i j : α) (e : flag M q i = 1) :
    W M q i j = 0 := by
  have z := g.wsum i
  rw [e,sub_self,mul_zero] at z
  exact (sum_eq_zero_iff_of_nonneg (fun a _ => show 0 ≤ W M q i a by
    rcases g.wbit i a with t|t <;> omega)).mp z j (mem_univ _)

theorem Tight.lightdeg (g : Tight M q s) (j : β) (e : flag (swap M) q j = 0) :
    deg (swap M) (low M q) j = s^2 := by
  have z := splitSum M univ univ q (fun i => M i j)
  change deg (swap M) (high M q) j + deg (swap M) (low M q) j =
    deg (swap M) univ j at z
  rw [g.block, g.flip.degrees,e] at z; linarith

theorem Tight.comm (g : Tight M q s) (i : α) (j : β) :
    (∑ t, W M q i t * M t j) =
      (∑ u, M i u * W (swap M) q u j) + flag (swap M) q j - flag M q i := by
  have aux : ∑ t, hit M i t * M t j = ∑ u, M i u * hit (swap M) u j := by
    unfold hit
    simp only [sum_mul, mul_sum,swap,mul_assoc]
    rw [sum_comm]
  have a : ∑ t, M t j = q + flag (swap M) q j := g.flip.degrees j
  have b : ∑ u, M i u = q + flag M q i := g.degrees i
  simp only [W,sub_mul,add_mul,one_mul,mul_sub,mul_add,mul_one,ite_mul,mul_ite,zero_mul,mul_zero,
    sum_sub_distrib,sum_add_distrib,sum_ite_eq,sum_ite_eq',mem_univ,ite_true,aux,a,b]
  ring

theorem Tight.wheavy (g : Tight M q s) (i : α) (j : β) (e : flag (swap M) q j = 1) :
    (∑ t, W M q i t * M t j) = 1-flag M q i := by
  rw [g.comm,e]
  have z (u : β) : W (swap M) q u j = 0 :=
    (Wsym _ _ _ _).trans (g.flip.wzero j u e)
  simp [z]

end ZarRamsey
