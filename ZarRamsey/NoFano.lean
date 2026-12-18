module

public import ZarRamsey.Quadrangle

@[expose] public section

/-! A Fano subplane forces characteristic two in a coordinate plane.
Use the common line of the three diagonal points as the line at infinity.
The other four points then form a parallelogram in three ways. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey.Coord
variable {F : Type} [Field F]

private abbrev V (F : Type) := F × F × F
private abbrev Form (F : Type) [Field F] := V F →ₗ[F] F

private def vec : Idx F → V F
  | .inl (x,y) => (x,y,1)
  | .inr (some x) => (1,x,0)
  | .inr none => (0,1,0)

private theorem vecNe (i : Idx F) : vec i ≠ 0 := by
  rcases i with ⟨x,y⟩|(_|t) <;> simp [vec]

private def form (l : Idx F) : Form F where
  toFun v := v.1*(vec l).1-v.2.1*(vec l).2.2-v.2.2*(vec l).2.1
  map_add' x y := by simp; ring
  map_smul' a v := by simp; ring

private theorem vanishes (x l : Idx F) : form l (vec x) = 0 ↔ incident x l := by
  rcases x with ⟨x,y⟩|(_|a) <;> rcases l with ⟨u,v⟩|(_|b) <;>
    simp [form,vec,incident] <;> grind

private theorem zero {i l : Idx F} (h : entry i l = 1) : form l (vec i) = 0 :=
  (vanishes _ _).mpr ((mark _ _).mp h)

private theorem nz {i l : Idx F} (h : entry i l = 0) : form l (vec i) ≠ 0 :=
  fun r => zero_ne_one (h.symm.trans ((mark _ _).mpr ((vanishes _ _).mp r)))

private theorem triangle {a b c : Form F} {i j k : V F}
    (ai : a i ≠ 0) (bj : b j ≠ 0) (ck : c k ≠ 0)
    (bi : b i = 0) (ci : c i = 0) (cj : c j = 0) :
    Injective (a.prod (b.prod c)) := by
  apply LinearMap.injective_iff_surjective.mpr
  rintro ⟨x,y,z⟩
  let r := z / c k
  let t := (y - r*b k) / b j
  let u := (x - t*a j - r*a k) / a i
  have he : r*c k = z := div_mul_cancel₀ z ck
  have hf : t*b j = y-r*b k := div_mul_cancel₀ _ bj
  have hg : u*a i = x-t*a j-r*a k := div_mul_cancel₀ _ ai
  refine ⟨u • i + t • j + r • k,?_⟩
  simp [bi,ci,cj,hg,hf,he]
  ring

private def affine (l : Form F) (v : V F) := (l v)⁻¹ • v

private theorem normal {l : Form F} {v : V F} (h : l v ≠ 0) :
    l (affine l v) = 1 := by simp [affine,h]

/-- Two parallel lines a and b. The value of a is constant on the
affine points of b, since a, b and l share a nonzero kernel vector. -/
private theorem parallel {a b l : Form F} {i m j x : V F}
    (ai : a i ≠ 0) (bi : b i = 0) (bm : b m = 0) (bj : b j ≠ 0)
    (ax : a x = 0) (bx : b x = 0) (lx : l x = 0) (hx : x ≠ 0)
    (li : l i ≠ 0) (lm : l m ≠ 0) :
    a (affine l m) = a (affine l i) := by
  let h := l i • a - a i • l
  have hi : h i = 0 := by simp [h,mul_comm]
  have hm : h m = 0 := by
    by_contra bad
    exact hx (triangle ai bad bj hi bi bm (by simp [h,ax,bx,lx]))
  simp only [h,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_eq_zero] at hm
  simp only [affine,map_smul,smul_eq_mul,← div_eq_inv_mul]
  rw [div_eq_div_iff lm li]
  exact (mul_comm _ _).trans hm

private theorem affineZero {a : Form F} {i : V F} (l : Form F) (h : a i = 0) :
    a (affine l i) = 0 := by simp [affine,h]

/-- The diagonal points of a complete quadrangle cannot be collinear
over a field of characteristic other than two. -/
theorem frameChar (p : FanoFrame (entry (F := F))) : (2 : F) = 0 := by
  obtain ⟨i,j,k,m,x,y,t,a,b,c,d,e,f,l,ia,ic,jf,ja,kf,kc,iu,jc,ka,
    il,jl,kl,ml,kb,mb,ib,xa,xb,xl,jd,md,id',yc,yd,yl,ie,me,je,tf,te,tl⟩ := p
  have pa := parallel (nz ka) (zero kb) (zero mb) (nz ib)
    (zero xa) (zero xb) (zero xl) (vecNe _) (nz kl) (nz ml)
  have pc := parallel (nz jc) (zero jd) (zero md) (nz id')
    (zero yc) (zero yd) (zero yl) (vecNe _) (nz jl) (nz ml)
  have pf := parallel (nz iu) (zero ie) (zero me) (nz je)
    (zero tf) (zero te) (zero tl) (vecNe _) (nz il) (nz ml)
  have sum : affine (form l) (vec m) = affine (form l) (vec i) +
      affine (form l) (vec j) + affine (form l) (vec k) := by
    apply triangle (nz iu) (nz jc) (nz ka) (zero ic) (zero ia) (zero ja)
    simp [pa,pc,pf,affineZero _ (zero ia),affineZero _ (zero ic),
      affineZero _ (zero jf),affineZero _ (zero ja),affineZero _ (zero kf),
      affineZero _ (zero kc)]
  have eq := congrArg (form l) sum
  rw [map_add,map_add,normal (nz ml),normal (nz il),normal (nz jl),normal (nz kl)] at eq
  linear_combination -eq

/-- Seven points and seven lines in a coordinate plane over a field
of characteristic other than two have at most twenty incidences. -/
theorem oddSeven (odd : (2 : F) ≠ 0) {A B : Finset (Idx F)}
    (ha : (A.card : ℤ) = 7) (hb : (B.card : ℤ) = 7) :
    mass entry A B ≤ 20 := by
  by_contra! h
  exact odd (frameChar (free.fanoFrame ha hb h))

theorem oddSevenAttained [Fintype F] (odd : (2 : F) ≠ 0) :
    ∃ A B : Finset (Idx F), (A.card : ℤ) = 7 ∧ (B.card : ℤ) = 7 ∧ mass entry A B = 20 := by
  have h : (2 : ℤ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  obtain ⟨A,_,B,_,ha,hb,w⟩ := ((plane (F := F)).diagonalBlocks h).2
  exact ⟨A,B,ha,hb,w.resolve_left (fun v => odd (frameChar v.2))⟩

end ZarRamsey.Coord
