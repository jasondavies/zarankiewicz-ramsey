module

public import ZarRamsey.More

@[expose] public section

/-! A Hall spread over a finite field. Its slopes are the scalar maps and
the maps with irreducible polynomial X² − h. Each is indexed by its first row. -/
open Finset
open scoped Classical
noncomputable section
namespace ZarRamsey.Hall
variable {F : Type} [Field F]
abbrev V (F : Type) := F × F
def snd (h : F) (u : V F) : V F :=
  if u.2 = 0 then (0,u.1) else ((h-u.1^2)/u.2,-u.1)
def act (h : F) (x u : V F) : V F :=
  (x.1*u.1+x.2*(snd h u).1,x.1*u.2+x.2*(snd h u).2)

variable {h : F}
theorem sub (h : F) (x y u : V F) :
    act h (x-y) u = act h x u - act h y u := by
  ext <;> simp [act] <;> ring

theorem square {u : V F} (b : u.2 ≠ 0) (x : V F) :
    act h (act h x u) u = (h*x.1,h*x.2) := by
  ext <;> simp [act,snd,b] <;> field_simp <;> ring

theorem nonscalar (nh : ¬ IsSquare h) {u : V F} (b : u.2 ≠ 0) {x : V F}
    (nx : x ≠ 0) (z : F) : act h x u ≠ (z*x.1,z*x.2) := by
  intro e
  have t := square (h := h) b x
  rw [e] at t
  have v : act h (z*x.1,z*x.2) u = (z*(act h x u).1,z*(act h x u).2) := by
    ext <;> simp [act] <;> ring
  rw [v,e] at t
  have nz : h ≠ z*z := fun a => nh ⟨z,a⟩
  simp only [Prod.mk.injEq] at t
  apply nx; ext <;> simp <;> grind

theorem spread (nh : ¬ IsSquare h) {x : V F} (nx : x ≠ 0) {u v : V F}
    (e : act h x u = act h x v) : u = v := by
  by_cases b : u.2 = 0
  · by_cases c : v.2 = 0
    · simp [act,snd,b,c] at e
      have n : x.1 ≠ 0 ∨ x.2 ≠ 0 := by by_contra! w; exact nx (Prod.ext w.1 w.2)
      ext <;> grind
    exact (nonscalar nh c nx u.1 (by rw [←e]; simp [act,snd,b,mul_comm])).elim
  by_cases c : v.2 = 0
  · exact (nonscalar nh b nx v.1 (by rw [e]; simp [act,snd,c,mul_comm])).elim
  let y := act h x u
  have e' : act h y u = act h y v := by
    unfold y; rw [square b x,e,square c x]
  have det : x.1*y.2 ≠ x.2*y.1 := by
    intro d
    by_cases l : x.1 = 0
    · have r : x.2 ≠ 0 := fun a => nx (Prod.ext l a)
      apply nonscalar nh b nx (y.2/x.2)
      change y = _
      ext <;> simp [l,r]; grind
    apply nonscalar nh b nx (y.1/x.1)
    change y = _
    ext <;> simp [l]; field_simp; grind
  have cancel (a b c d : F) (p : x.1*a+x.2*b=x.1*c+x.2*d)
      (r : y.1*a+y.2*b=y.1*c+y.2*d) : a = c := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr det)
    linear_combination y.2 * p - x.2 * r
  simp only [act,Prod.mk.injEq] at e e'
  exact Prod.ext (cancel _ _ _ _ e.1 e'.1) (cancel _ _ _ _ e.2 e'.2)

abbrev I (F : Type) := Coord.Idx (V F)
def rel (h : F) : I F → I F → Prop
  | .inl (x,y), .inl (u,v) => y = act h x u + v
  | .inl (x,_), .inr (some a) => x = a
  | .inr (some a), .inl (u,_) => u = a
  | .inr _, .inr none => True
  | .inr none, .inr _ => True
  | _, _ => False

def mat (h : F) (i j : I F) := if rel h i j then (1:ℤ) else 0

theorem mark (h : F) (i j) : mat h i j = 1 ↔ rel h i j := by
  simp [mat]

theorem affine (nh : ¬ IsSquare h) {x y z w u v a b : V F}
    (ne : x ≠ z ∨ y ≠ w) (p : y = act h x u + v) (r : w = act h z u + v)
    (s : y = act h x a + b) (t : w = act h z a + b) : u = a ∧ v = b := by
  have e : act h (x-z) u = act h (x-z) a := by rw [sub,sub]; abel_nf; grind
  have := spread nh (sub_ne_zero.mpr (show x ≠ z by grind)) e
  grind

set_option maxHeartbeats 800000 in
theorem free (nh : ¬ IsSquare h) : Free (mat h) where
  bit i j := by unfold mat; split <;> simp
  rect := by
    intro i k j l ne p r s t
    rcases i with ⟨x,y⟩|(_|d) <;> rcases k with ⟨z,w⟩|(_|d') <;>
      rcases j with ⟨u,v⟩|(_|m) <;> rcases l with ⟨a,b⟩|(_|m') <;>
      simp [mark,rel] at * <;> try grind
    exact affine nh (by grind) p r s t

variable [Fintype F]

theorem row (h : F) (i : I F) : deg (mat h) univ i = (Fintype.card (V F) : ℤ)+1 := by
  unfold deg
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option]
  rcases i with ⟨x,y⟩|(_|d)
  · simp [mat,rel, show ∀ u v : V F, y = act h x u + v ↔ v = y-act h x u from fun u v => by grind]
    rw [sum_eq_single x] <;> simp_all [eq_comm]
  · simp [mat,rel,add_comm]
  · rw [sum_comm]
    simp [mat,rel,-Fintype.card_prod]
    conv_rhs => rw [←mul_one (Fintype.card (V F) : ℤ), ←nsmul_eq_mul, ←card_univ, ←sum_const]
    apply sum_congr rfl; intro j _; rw [sum_eq_single d] <;> simp_all

theorem col (h : F) (i : I F) :
    deg (Function.swap (mat h)) univ i = (Fintype.card (V F) : ℤ)+1 := by
  unfold deg
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option]
  rcases i with ⟨x,y⟩|(_|d)
  · have e (u : V F) : (∑ v, mat h (.inl (u,v)) (.inl (x,y))) = 1 := by
      rw [sum_eq_single (act h u x + y)]
      · exact (mark _ _ _).mpr rfl
      · intro v _ ne; simp [mat,rel,ne]
      · simp
    simp only [Function.swap,e]
    simp [mat,rel]
    rw [sum_eq_single x] <;> simp_all [eq_comm]
  · simp [Function.swap,mat,rel,add_comm]
  · rw [sum_comm]
    simp [Function.swap,mat,rel,-Fintype.card_prod]
    conv_rhs => rw [←mul_one (Fintype.card (V F) : ℤ), ←nsmul_eq_mul, ←card_univ, ←sum_const]
    apply sum_congr rfl; intro j _; rw [sum_eq_single d] <;> simp_all

theorem plane (nh : ¬ IsSquare h) :
    Plane ((Fintype.card F : ℤ)^2) (mat h) univ univ := by
  rw [show (Fintype.card F : ℤ)^2 = Fintype.card (V F) by simp [V,pow_two]]
  have sz : ((univ : Finset (I F)).card : ℤ) = planeSize (Fintype.card (V F)) := by
    simp [I,Coord.Idx,planeSize,Fintype.card_sum,Fintype.card_prod]; ring
  exact ⟨free nh,sz,sz,fun i _ => row h i,fun i _ => col h i⟩

end ZarRamsey.Hall
