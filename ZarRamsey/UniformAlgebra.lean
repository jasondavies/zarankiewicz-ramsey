module

public import ZarRamsey.Range

@[expose] public section
noncomputable section
namespace ZarRamsey.Uniform

set_option maxHeartbeats 1100000

variable {q s r n a e X h k u v P Q D E I J D' E' I' J' : ℝ}

def up (u : ℝ) := max u 0
def dn (u : ℝ) := max (-u) 0
def coeff (s : ℝ) := (s-1)*(s^2-1)
def lin (q s r : ℝ) := q-2*s*r+s^2+4*s

theorem parts (u : ℝ) : u = up u - dn u ∧ 0 ≤ up u ∧ 0 ≤ dn u := by
  unfold up dn
  rcases le_total u 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    exact ⟨by ring,le_rfl,by linarith⟩
  rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  exact ⟨by ring,h,le_rfl⟩

theorem Params.over (g : Params q s r n a)
    (hu : h = a+q*u) (kv : k = a+q*v) (us : u ≤ s) (vp : 0 ≤ v) :
    -(r-2)*q*dn u ≤ 2*(X-h*(q+1-r+v))+Gap q r a h k X := by
  obtain ⟨sp,_,hq,hr,_,_,_⟩ := g.basic
  have hs := g.hs
  have b : r*(s+1) ≤ 8*q/7 := by
    rw [g.hr]
    linarith only [g.hq,pow_nonneg (show 0 ≤ s-5/2 by linarith) 3,hs,sq_nonneg (s-5/2)]
  have c : s+8/7 ≤ r/2-1 := by rw [g.hr]; nlinarith
  have t : 0 ≤ (r-2)*q+2*(2*r-1-r*(s+1)-q*u) := by
    linarith only [b,hr,mul_le_mul_of_nonneg_left (us.trans (show s ≤ r/2-1-8/7 by linarith))
      (show 0 ≤ q by linarith)]
  have eq : 2*(X-h*(q+1-r+v))+Gap q r a h k X =
      (r-2)*q*u + ((r-2)*q+2*(2*r-1-r*(s+1)-q*u))*v := by
    unfold Gap
    rw [hu,kv,g.ha,g.hr]; ring
  rw [eq]
  linarith only [mul_nonneg t vp, mul_nonneg (mul_nonneg (show 0 ≤ r-2 by linarith)
    (show 0 ≤ q by linarith)) (show 0 ≤ u+dn u by linarith [(parts u).1,(parts u).2.1])]

theorem Params.value (g : Params q s r n a)
    (hu : h = a+q*u) (hp : 0 ≤ h) (hi : h ≤ q^2) (vp : 0 ≤ v) (vs : v ≤ s) :
    q^2*coeff s*v-2*(s-1)*q^2*up u*v-s*q^2*dn u ≤
      h*(2*(s-1)*(s^2-u)*v-(s-1)^2*v^2) := by
  obtain ⟨sp,cub,hq,_,_,_,sr⟩ := g.basic
  have hs := g.hs
  have qp : 0 < q := by linarith
  have ep : 0 ≤ s-1 := by linarith
  obtain ⟨ud,up0,dn0⟩ := parts u
  have big : q^2*(s-1) ≤ s*a := by
    rw [g.ha]
    rw [g.hr] at sr
    linarith only [mul_le_mul_of_nonneg_left sr qp.le,pow_nonneg sp.le 4,mul_nonneg sp.le qp.le]
  have b : q^2*coeff s ≤ (h+q*dn u)*(s^3-s) := by
    unfold coeff
    linarith only [mul_le_mul_of_nonneg_right big (show 0 ≤ s^2-1 by nlinarith),
      mul_le_mul_of_nonneg_right (show a ≤ h+q*dn u by
        linarith only [hu,mul_nonneg qp.le (show 0 ≤ u+dn u by linarith)])
        (show 0 ≤ s^3-s by linarith [mul_nonneg sp.le (show 0 ≤ s^2-1 by nlinarith)])]
  have sub : (s^3-s)*v ≤ s*q := by
    linarith only [mul_le_mul_of_nonneg_left vs (pow_nonneg sp.le 3),
      mul_le_mul_of_nonneg_left cub sp.le,mul_nonneg sp.le vp]
  have uu : h*u ≤ q^2*up u := by
    linarith only [mul_le_mul_of_nonneg_right hi up0,
      mul_le_mul_of_nonneg_left (show u ≤ up u by linarith) hp]
  linarith only [mul_le_mul_of_nonneg_right b vp,
    mul_le_mul_of_nonneg_left sub (mul_nonneg qp.le dn0),
    mul_le_mul_of_nonneg_left uu (mul_nonneg ep vp),
    mul_le_mul_of_nonneg_left vs (mul_nonneg hp (mul_nonneg (sq_nonneg (s-1)) vp))]

theorem Count.key (g : Params q s r n a)
    (c : Count q s r n a e X h k u v P D E J I D' E' J' I')
    (d : Count q s r n a e X k h v u Q D' E' J' I' D E J I)
    (gap : 0 ≤ Gap q r a h k X)
    (lo : -2*s ≤ u) (us : u ≤ s) (hi : h ≤ q^2) (vs : v ≤ s) :
    coeff s*q*up v-2*(s-1)*q*up u*up v-(s+r-2)*q*dn u ≤
      J+I'+2*(s-1)*E'+Gap q r a h k X := by
  obtain ⟨sp,_,hq,hr,_,_,_⟩ := g.basic
  have hs := g.hs
  have qp : 0 < q := by linarith
  have ep : 0 ≤ s-1 := by linarith
  rcases le_total v 0 with v0|vp
  · rw [show up v = 0 from max_eq_right v0]
    linarith only [c.heavy,d.light,gap,mul_nonneg ep (d.defpos.trans d.cost),
      mul_nonneg (mul_nonneg (show 0 ≤ s+r-2 by linarith) qp.le) (parts u).2.2]
  rw [show up v = v from max_eq_left vp]
  let l := (s-1)*(s^2-u-(s-1)*v)
  have lp : 0 ≤ l := mul_nonneg ep (by linarith only [us,mul_le_mul_of_nonneg_left vs ep])
  have lq : l ≤ q := by
    have lt : s^2-u-(s-1)*v ≤ s^2+2*s := by linarith only [lo,mul_nonneg ep vp]
    unfold l
    linarith only [mul_le_mul_of_nonneg_left lt ep,g.hq,sq_nonneg s,sp]
  have neg := add_nonneg gap (mul_nonneg (mul_nonneg (show 0 ≤ r-2 by linarith) qp.le)
    (parts u).2.2)
  have z := mul_le_mul_of_nonneg_left
    (g.over (X := X) c.count d.count us vp) lp
  have w := mul_le_mul_of_nonneg_right lq neg
  unfold l at z w
  apply le_of_mul_le_mul_left _ qp
  linarith only [z,w,c.charge us,g.value c.count c.pos hi vp vs]

def T (q s r u P : ℝ) :=
  (lin q s r-2*(s-1))*q*u+(2*(q-s^2+u)-1-2*(s-1))*P+
  coeff s*q*up u-(4*s^2+s+r-2)*q*dn u

theorem Count.term (g : Params q s r n a)
    (c : Count q s r n a e X h k u v P D E J I D' E' J' I')
    (marks : q*n+a ≤ e) (lo : -2*s ≤ u) :
    P + q*up u + q*dn u ≤ T q s r u P := by
  obtain ⟨sp,cub,hq,_,_,_,_⟩ := g.basic
  have hs := g.hs
  have qp : 0 < q := by linarith
  obtain ⟨ud,up0,dn0⟩ := parts u
  have p : q*dn u ≤ P := by
    unfold dn
    rw [mul_max_of_nonneg _ _ qp.le,mul_zero]
    exact max_le (by linarith only [marks,c.count,c.total,c.defpos]) c.excess
  have co : 0 ≤ 2*(q-s^2-2*s)-2-2*(s-1) := by
    linarith only [g.hq,hs,pow_nonneg (show 0 ≤ s-2 by linarith) 3,sq_nonneg (s-2)]
  have pos : 1 ≤ lin q s r-2*(s-1)+coeff s := by
    unfold lin coeff; rw [g.hr]; linarith only [g.hq]
  have neg : 2 ≤ q+2*s^3-6*s^2-8*s := by
    linarith only [g.hq,hs,pow_nonneg (show 0 ≤ s-5/2 by linarith) 3,sq_nonneg (s-5/2)]
  have eq := congrArg ((lin q s r-2*(s-1))*q * ·) ud
  have z := mul_le_mul_of_nonneg_right pos (mul_nonneg qp.le up0)
  unfold T lin at *
  rw [g.hr] at eq z ⊢
  linarith only [eq,z,mul_le_mul_of_nonneg_right neg (mul_nonneg qp.le dn0),
    mul_le_mul_of_nonneg_left p co,mul_le_mul_of_nonneg_right lo c.excess]

theorem Params.mixed (g : Params q s r n a) (us : u ≤ s) (vs : v ≤ s) :
    -4*s^2*q*(dn u+dn v) ≤ 4*s*q*u*v-4*(s-1)*q*up u*up v := by
  obtain ⟨sp,_,hq,_,_,_,_⟩ := g.basic
  have qp : 0 < q := by linarith
  obtain ⟨eu,up0,dn0⟩ := parts u
  obtain ⟨ev,vp0,en0⟩ := parts v
  have us' : up u ≤ s := max_le us sp.le
  have vs' : up v ≤ s := max_le vs sp.le
  rw [show 4*s*q*u*v = 4*s*q*(up u-dn u)*(up v-dn v) from congrArg₂ (fun x y => 4*s*q*x*y) eu ev]
  linarith only [mul_le_mul_of_nonneg_right us' (mul_nonneg (mul_nonneg sp.le qp.le) en0),
    mul_le_mul_of_nonneg_right vs' (mul_nonneg (mul_nonneg sp.le qp.le) dn0),
    mul_nonneg (mul_nonneg sp.le qp.le) (mul_nonneg dn0 en0),
    mul_nonneg qp.le (mul_nonneg up0 vp0)]

theorem Params.expand (g : Params q s r n a)
    (hu : h = a+q*u) (kv : k = a+q*v) :
    pair q s r n h k X u P + pair q s r n k h X v Q =
    lin q s r*q*(u+v)+(q+r-1)*(u^2+v^2)+4*s*q*u*v+
    (2*(q-s^2+u)-1)*P+(2*(q-s^2+v)-1)*Q+2*s*Gap q r a h k X := by
  unfold pair lin Gap
  rw [hu,kv,g.ha,g.hn,g.hr]; ring

theorem rigid (g : Params q s r n a)
    (c : Count q s r n a e X h k u v P D E J I D' E' J' I')
    (d : Count q s r n a e X k h v u Q D' E' J' I' D E J I)
    (marks : q*n+a ≤ e) (xp : 0 ≤ X) :
    e = q*n+a ∧ h = a ∧ P = 0 ∧ I = 0 ∧ J = 0 := by
  obtain ⟨_,_,hq,hr,_,_,_⟩ := g.basic
  have hs := g.hs
  have qp : 0 < q := by linarith
  have ov : E+E'-D-D' ≤ Gap q r a h k X := by
    have cs := c.cross
    have ds := d.cross
    have deficit : D+D' ≤ h+k+P+Q-2*a := by linarith only [marks,c.total,d.total]
    unfold Gap
    rw [g.hn] at cs ds
    linarith only [cs,ds,mul_le_mul_of_nonneg_left deficit (show 0 ≤ q-1 by linarith)]
  have gap : 0 ≤ Gap q r a h k X := by linarith only [ov,c.cost,d.cost]
  have hk : 2*(q-1)*a ≤ (2*q-r)*(h+k) := by unfold Gap at gap; linarith only [gap,xp]
  obtain ⟨lu,us,hi⟩ := c.range g (g.lower hk (d.top g)) marks
  obtain ⟨lv,vs,ki⟩ := d.range g (g.lower (by rw [add_comm k h]; exact hk) (c.top g)) marks
  have pairs := add_le_add c.pairs d.pairs
  have exp := g.expand (X := X) (P := P) (Q := Q) c.count d.count
  have both : T q s r u P + T q s r v Q ≤ 0 := by
    have mid := c.key g d gap lu us hi vs
    have rev := d.key g c (by unfold Gap at *; rw [add_comm k h]; exact gap) lv vs ki us
    have df : D+D' ≤ q*(u+v)+P+Q := by
      linarith only [c.count,d.count,c.total,d.total,marks]
    have ep : 0 ≤ s-1 := by linarith
    have z := mul_le_mul_of_nonneg_left ov ep
    unfold T
    unfold Gap at mid rev z exp
    linarith only [mid,rev,pairs,exp,z,g.mixed us vs,mul_le_mul_of_nonneg_left df ep,
      mul_nonneg (show 0 ≤ q+r-1 by linarith) (add_nonneg (sq_nonneg u) (sq_nonneg v))]
  have zz := (add_le_add (c.term g marks lu) (d.term g marks lv)).trans both
  have zero : P = 0 ∧ Q = 0 ∧ u = 0 ∧ v = 0 := by
    have pu := mul_nonneg qp.le (parts u).2.1
    have nu := mul_nonneg qp.le (parts u).2.2
    have pv := mul_nonneg qp.le (parts v).2.1
    have nv := mul_nonneg qp.le (parts v).2.2
    have p := c.excess
    have t := d.excess
    have eq : q*u = 0 := by linarith only [zz,pu,nu,pv,nv,p,t,congrArg (q * ·) (parts u).1]
    have eq' : q*v = 0 := by linarith only [zz,pu,nu,pv,nv,p,t,congrArg (q * ·) (parts v).1]
    exact ⟨by linarith only [zz,pu,nu,pv,nv,p,t],by linarith only [zz,pu,nu,pv,nv,p,t],
      (mul_eq_zero.mp eq).resolve_left qp.ne',(mul_eq_zero.mp eq').resolve_left qp.ne'⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := zero
  have he : h = a := by simpa using c.count
  have z := mul_nonneg (show 0 ≤ s by linarith) gap
  have b : I+J ≤ 0 := by linarith only [pairs,exp,z,c.light,c.heavy,d.light,d.heavy]
  exact ⟨by linarith only [marks,c.total,c.defpos,he],he,rfl,
    by linarith only [c.light,c.heavy,b],by linarith only [c.light,c.heavy,b]⟩

end ZarRamsey.Uniform
