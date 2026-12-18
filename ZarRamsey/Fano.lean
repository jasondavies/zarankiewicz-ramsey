module

public import ZarRamsey.Hall

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace ZarRamsey.Hall
variable {F : Type} [Field F] {h : F}

def O : V F := (0,0)
def X : V F := (1,0)
def Y : V F := (0,1)

theorem ax (h : F) (u : V F) : act h X u = u := by ext <;> simp [act,X]
theorem ay (h : F) (u : V F) : act h Y u = snd h u := by ext <;> simp [act,Y]
theorem ao (h : F) (u : V F) : act h O u = 0 := by ext <;> simp [act,O]

def pts (h : F) (u b d : V F) : Finset (I F) :=
  {.inl (O,0),.inl (O,u),.inl (X,b),.inl (X,d),.inl (Y,snd h b),.inl (Y,snd h d),.inr none}

def lns (u b d : V F) : Finset (I F) :=
  {.inl (b,0),.inl (d,0),.inl (b-u,u),.inl (d-u,u),.inr (some O),.inr (some X),.inr (some Y)}

theorem size (nh : ¬ IsSquare h) {u b d : V F} (nu : u ≠ 0) (bd : b ≠ d) :
    ((pts h u b d).card : ℤ) = 7 ∧ ((lns u b d).card : ℤ) = 7 := by
  have sd : snd h b ≠ snd h d := by
    intro e
    apply bd
    apply spread nh (x := Y) (by simp [Y,Prod.ext_iff])
    rw [ay,ay,e]
  simp [pts,lns,O,X,Y,nu.symm,bd,sd,card_insert_of_notMem]

/- The three vertical lines carry two points each and the common point
at infinity. The four remaining lines use intercepts zero and u. -/
set_option maxHeartbeats 1200000 in
theorem count (nh : ¬ IsSquare h) {u b d : V F} (nu : u ≠ 0) (bd : b ≠ d)
    (c : snd h (b-u)+u = snd h d) (e : snd h (d-u)+u = snd h b) :
    mass (mat h) (pts h u b d) (lns u b d) = 21 := by
  have sd : snd h b ≠ snd h d := by
    intro z
    apply bd
    apply spread nh (x := Y) (by simp [Y,Prod.ext_iff])
    rw [ay,ay,z]
  have ox : (O : V F) ≠ X := by simp [O,X]
  have oy : (O : V F) ≠ Y := by simp [O,Y]
  have xy : (X : V F) ≠ Y := by simp [X,Y]
  simp [mass,deg,pts,lns,sum_insert,mat,rel,ax,ay,ao,c,e,nu,nu.symm,bd,bd.symm,sd,sd.symm,
    ox,oy,xy,ox.symm,oy.symm,xy.symm]

theorem parameters [Fintype F] (odd : ringChar F ≠ 2) :
    ∃ (h : F) (u b d : V F), ¬ IsSquare h ∧ u ≠ 0 ∧ b ≠ d ∧
    snd h (b-u)+u = snd h d ∧ snd h (d-u)+u = snd h b := by
  by_cases two : IsSquare (2:F)
  · obtain ⟨z,nz⟩ := FiniteField.exists_nonsquare odd
    have z1 : z ≠ 1 := fun e => nz (by rw [e]; exact ⟨1,by ring⟩)
    let a := 1/(z-1)
    have a0 : a ≠ 0 := one_div_ne_zero (sub_ne_zero.mpr z1)
    have az : a+1 = z*a := by unfold a; field_simp; ring
    have ns : ¬IsSquare (a*(a+1)) := by
      rintro ⟨w,hw⟩
      apply nz
      refine ⟨w/a,?_⟩
      rw [az] at hw
      field_simp
      grind
    have am : a+1 ≠ 0 := fun e => ns (by rw [e,mul_zero]; exact ⟨0,by ring⟩)
    have a1 : a ≠ 1 := by intro v; apply ns; simpa [v,one_add_one_eq_two] using two
    have ac : 1-a ≠ a^2 := by
      intro v
      apply ns
      rw [show a*(a+1) = 1 by linear_combination -v]
      exact ⟨1,by ring⟩
    refine ⟨a*(a+1),(-1,1),(a,1-a),(a,a^2),ns,by simp [Prod.ext_iff],by simp [ac],?_,?_⟩
    · ext <;> simp [snd,a0]; field_simp; ring
    · have t : a^2-1 ≠ 0 := by rw [show a^2-1 = (a-1)*(a+1) by ring]; exact mul_ne_zero (sub_ne_zero.mpr a1) am
      ext <;> simp [snd,t,sub_ne_zero.mpr a1.symm]; field_simp; ring
  · refine ⟨2,(1,1),(0,0),(2,0),two,by simp [Prod.ext_iff],?_,?_,?_⟩
    · have n : (2:F) ≠ 0 := fun e => two (by rw [e]; exact ⟨0,by ring⟩)
      simp [n.symm]
    · ext <;> simp [snd] <;> ring
    · ext <;> simp [snd] <;> ring

end ZarRamsey.Hall

namespace ZarRamsey
/-- Delete the explicit seven-point configuration from the Hall plane. -/
theorem sevenOddSquare {t : ℕ} (ht : IsPrimePow t) (odd : t % 2 ≠ 0) :
    Exact (side ((t:ℤ)^2) 7) (bound ((t:ℤ)^2) 7 21) := by
  obtain ⟨F,_,_,rfl⟩ := fieldOfPrimePower ht
  obtain ⟨h,u,b,d,ns,nu,bd,c,e⟩ :=
    Hall.parameters (F := F) (fun v => odd (FiniteField.even_card_iff_char_two.mp v))
  obtain ⟨hp,hl⟩ := Hall.size ns nu bd
  have h2 : (2:ℤ) ≤ Fintype.card F := by have := ht.one_lt; omega
  exact ⟨seven (by nlinarith), (Hall.plane ns).lower (subset_univ _) (subset_univ _) hp hl
    (Hall.count ns nu bd c e)⟩

theorem exact84 : Exact 84 791 :=
  sevenOddSquare ((isPrimePow_nat_iff 3).mpr ⟨3,1,by decide,by decide,rfl⟩) (by decide)

end ZarRamsey
