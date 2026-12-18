module

public import ZarRamsey.Counts

@[expose] public section

/-! An integer certificate for the upper bound, including the first-crossing argument. -/
open Finset Function
namespace ZarRamsey
variable {q r n a e h k H X L s : ℤ}

def Upper (n z : ℤ) : Prop :=
  ∀ ⦃α β : Type⦄ (M : α → β → ℤ) (A : Finset α) (B : Finset β), Free M →
    (A.card : ℤ) = n → (B.card : ℤ) = n → mass M A B ≤ z

theorem orient {α β : Type} {M : α → β → ℤ} {A : Finset α} {B : Finset β}
    (f : Free M) (hq : 1 ≤ q) (hn : n = q^2+q+1-r) (ha : 0 < a)
    (na : (A.card : ℤ) = n) (nb : (B.card : ℤ) = n) (he : q*n+a ≤ mass M A B) :
    ∃ h k H X, Counts q r n a (mass M A B) h k H X := by
  rcases le_total (heavy (swap M) B A q).card (heavy M A B q).card with h|h
  · exact ⟨_,_,_,_, f.counts hq hn ha na nb he h⟩
  · rw [turn] at he ⊢
    exact ⟨_,_,_,_, f.flip.counts hq hn ha nb na he h⟩

theorem upperOf (hq : 1 ≤ q) (hn : n = q^2+q+1-r) (ha : 0 < a)
    (bad : ∀ {e h k H X}, Counts q r n a e h k H X → False) :
    Upper n (q*n+a-1) := by
  intro α β M A B f na nb
  by_contra! he
  obtain ⟨_,_,_,_,g⟩ := orient f hq hn ha na nb (by omega)
  exact bad g

def D (q s a h : ℤ) := s*h-(q-1)*(h-a)
def base (q n a s L : ℤ) := 2*L*(q+1)*a-n*L*(L+1)+s*(s+1)*a-a*(a-1)
def slope (q a s L : ℤ) :=
  2*L*(q+1)+(1+2*s)*(s-q+1)-2*a+1 - s^2

theorem expand (q n a s L h : ℤ) :
    (2*L*((q+1)*h)-n*L*(L+1)+D q s a h-h*(h-1))*h+(D q s a h)^2 =
      (base q n a s L + slope q a s L * (h-a))*h + ((q-1)^2-h)*(h-a)^2 := by
  unfold base slope D
  ring

theorem Counts.limit (g : Counts q r n a e h k H X) (hq : 3 ≤ q) (hr : 4 ≤ r) :
    h < (q-1)^2 := by
  by_contra! hh
  have c := g.cut _ (q-2) (sq_nonneg _) hh (by omega)
  rw [g.size] at c
  have p : 0 < (r-3)*(q-1)*(q-2) := by
    have : 0 < r-3 := by omega
    have : 0 < q-1 := by omega
    have : 0 < q-2 := by omega
    positivity
  linarith only [p,c]

theorem Counts.residual (g : Counts q r n a e h k H X)
    (hl : 2*L ≤ 2*q-r) (el : L = q+1-r+s) :
    D q s a h ≤ L*k-X := by
  unfold D
  rw [el] at hl ⊢
  linarith only [g.overlap,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr g.order)]

theorem Counts.low (g : Counts q r n a e h k H X) (hp : h < (q-1)^2)
    (hl : 0 ≤ L) (hl' : 2*L ≤ 2*q-r) (el : L = q+1-r+s)
    (hs : 1 ≤ s) (hh : h ≤ a) (bs : slope q a s L ≤ 2*L) (hq : 1 ≤ q) :
    base q n a s L ≤ 0 := by
  have h0 := g.pos
  have hd : 0 ≤ D q s a h := sub_nonneg.mpr
    ((mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ q-1) (sub_nonpos.mpr hh)).trans
      (mul_nonneg (by omega) h0.le))
  have c := g.cs L _ hd (g.residual hl' el)
  have hh' : (q+1)*h+(a-h) ≤ H := by linarith only [g.rest,g.marks]
  have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh' hl) h0.le
  have y := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right bs (sub_nonneg.mpr hh)) h0.le
  by_contra! b
  linarith only [c,z,y,expand q n a s L h, mul_pos b h0,
    mul_nonneg (sub_nonneg.mpr hp.le) (sq_nonneg (h-a))]

/-- The sign conditions alone put the discrete crossing far enough from zero. -/
theorem crossingRange (hn : n = q^2+q+1-r) (ha : 0 < a)
    (hs : 1 ≤ s) (hl : 0 < L) (hl' : 2*L ≤ 2*q-r) (el : L = q+1-r+s)
    (bs : 0 ≤ base q n a s L) (cl : 0 ≤ slope q a s L) : q-1-s ≤ a := by
  have d : L ≤ q-1-s := by omega
  have sl : s ≤ 2*L := by
    by_contra! h
    unfold slope at cl
    linarith only [ha,cl,mul_nonneg (show 0 ≤ s-1-2*L by omega) (show 0 ≤ q+1 by omega),
      mul_nonneg (show 0 ≤ s+2 by omega) (show 0 ≤ q-2-s by omega)]
  by_contra! bad
  have en : n = q^2+L-s := by omega
  have lower : 2*L*(q^2-s) ≤ (q^2+L-s)*L*(L+1) := by
    have h : 0 ≤ q^2-s := by nlinarith [show s+1 ≤ q by omega]
    linarith only [mul_nonneg (mul_nonneg h hl.le) (show 0 ≤ L-1 by omega),
      mul_nonneg (sq_nonneg L) (show 0 ≤ L+1 by omega)]
  rw [en] at bs
  unfold base at bs
  have p := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right sl (show 0 ≤ s+1 by omega)) ha.le
  have v := mul_le_mul_of_nonneg_left (show a ≤ q-s-2 by omega)
    (mul_nonneg (show 0 ≤ 2*L by omega) (show 0 ≤ q+s+2 by omega))
  linarith only [bs,p,v,lower,cons (a-1),mul_pos hl
    (show 0 < (s+2)^2-s by nlinarith only [hs,sq_nonneg s])]

theorem crossing (ha : 0 < a) (large : q-1-s ≤ a) (hs : 1 ≤ s)
    (hd : D q s a h < 0) :
    ∃ p, a < p ∧ p ≤ h ∧ -p ≤ D q s a p ∧ D q s a p < 0 ∨ h < a := by
  by_cases hh : h < a
  · exact ⟨0,Or.inr hh⟩
  have ex : ∃ i : ℕ, D q s a (a+i) < 0 :=
    ⟨(h-a).toNat, by rw [show a+((h-a).toNat : ℤ) = h by omega]; exact hd⟩
  classical
  let i := Nat.find ex
  have hi : D q s a (a+i) < 0 := Nat.find_spec ex
  have il : i ≤ (h-a).toNat := Nat.find_min' ex (by
    rw [show a+((h-a).toNat : ℤ) = h by omega]; exact hd)
  have ip : 0 < i := by
    by_contra! hz
    rw [show i = 0 by omega] at hi
    simp [D] at hi
    exact (not_lt.mpr (mul_nonneg (by omega : 0 ≤ s) (by omega : 0 ≤ a))) hi
  have prev : ¬ D q s a (a+((i-1:ℕ):ℤ)) < 0 := Nat.find_min ex (show i-1 < i by omega)
  rw [show a+((i-1:ℕ):ℤ) = a+i-1 by omega] at prev
  refine ⟨a+i,Or.inl ⟨by omega,by omega,?_,hi⟩⟩
  unfold D at *
  linarith

theorem Counts.rigid (g : Counts q r n a e h k H X) (hq : 3 ≤ q) (hr : 4 ≤ r)
    (ha : 0 < a) (hs : 1 ≤ s) (hl : 0 < L) (hl' : 2*L ≤ 2*q-r)
    (el : L = q+1-r+s) (bs : 0 ≤ base q n a s L)
    (cl : 0 ≤ slope q a s L ∨ h ≤ a) (cu : slope q a s L ≤ 2*L) :
    base q n a s L = 0 ∧ h = a ∧ H = (q+1)*a ∧ e = q*n+a ∧ D q s a h = L*k-X ∧ k = a := by
  have hp := g.limit hq hr
  have h0 := g.pos
  have hd : 0 ≤ D q s a h := by
    by_contra! neg
    have cl := cl.resolve_right fun ha' => (not_lt.mpr (sub_nonneg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ q-1) (sub_nonpos.mpr ha')).trans
        (mul_nonneg (by omega) h0.le)))) neg
    have bound := crossingRange g.size ha hs hl hl' el bs cl
    obtain ⟨p,⟨pa,ph,pd,pd'⟩|ha'⟩ := crossing ha bound hs neg
    · have p0 : 0 < p := by omega
      have v := mul_le_mul_of_nonneg_right (g.cut p L p0.le ph hl.le) p0.le
      have z := mul_nonpos_of_nonpos_of_nonneg pd'.le (show 0 ≤ p+D q s a p by omega)
      have y := mul_nonneg (add_nonneg bs (mul_nonneg cl (sub_nonneg.mpr pa.le))) p0.le
      have w := mul_pos (sub_pos.mpr (ph.trans_lt hp)) (sq_pos_of_ne_zero (sub_ne_zero.mpr pa.ne'))
      linarith only [v,z,y,w,expand q n a s L p]
    · unfold D at neg
      exact (not_lt.mpr (sub_nonneg.mpr
        ((mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ q-1) (by omega : h-a ≤ 0)).trans
          (mul_nonneg (by omega) h0.le)))) neg
  have c := g.cs L _ hd (g.residual hl' el)
  have y : 0 ≤ (slope q a s L * (h-a) + 2*L*(H-(q+1)*h))*h := by
    apply mul_nonneg _ h0.le
    rcases lt_or_ge a h with le|le
    · exact add_nonneg (mul_nonneg (cl.resolve_right (not_le.mpr le)) (sub_nonneg.mpr le.le))
        (mul_nonneg (by omega) (sub_nonneg.mpr g.big))
    · have rest : a-h ≤ H-(q+1)*h := by linarith only [g.rest,g.marks]
      linarith only [mul_le_mul_of_nonneg_right cu (sub_nonneg.mpr le),
        mul_le_mul_of_nonneg_left rest (by omega : 0 ≤ 2*L)]
  have z := mul_nonneg bs h0.le
  have eq : h = a := by
    by_contra ne
    linarith only [expand q n a s L h,c,y,z,
      mul_pos (sub_pos.mpr hp) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
  subst h
  have be : base q n a s L = 0 := by
    by_contra ne
    linarith only [expand q n a s L a,c,y,mul_pos (lt_of_le_of_ne bs (Ne.symm ne)) h0]
  have heq : H = (q+1)*a := by
    by_contra ne
    have w := mul_pos (mul_pos hl (sub_pos.mpr (lt_of_le_of_ne g.big (Ne.symm ne)))) h0
    linarith only [expand q n a s L a,c,z,w]
  have dx : D q s a a = L*k-X := by
    have v := g.residual hl' el
    by_contra ne
    have lt := lt_of_le_of_ne v ne
    have c' := g.cs L (L*k-X) (hd.trans v) le_rfl
    rw [heq] at c'
    linarith only [expand q n a s L a,c',z,mul_pos (sub_pos.mpr lt) h0,
      pow_le_pow_left₀ hd v 2]
  refine ⟨be,rfl,heq,by linarith only [g.rest,g.marks,heq],dx,?_⟩
  by_contra ne
  have p := mul_pos (mul_pos (show 0 < s by omega) (show 0 < s+1 by omega))
    (sub_pos.mpr (lt_of_le_of_ne g.order ne))
  have v := g.lines (L-s-1) L
  rw [heq] at v
  unfold D at dx
  unfold base at be
  linarith only [v,p,be,congrArg (fun x => (s+1)*x) dx]

end ZarRamsey
