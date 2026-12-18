module

public import ZarRamsey.Geometry

@[expose] public section
open Finset Function
open scoped Classical
namespace ZarRamsey
variable {α β : Type} {q : ℤ} {M : α → β → ℤ} {A : Finset α} {B : Finset β}

theorem Free.miss (g : Free M) {i k j l} (a : M i j = 1) (b : M k j = 1) (c : M i l = 1)
    (ik : i ≠ k) (jl : j ≠ l) : M k l = 0 :=
  (g.bit k l).resolve_right fun d => jl (g.rect ik a b c d)

theorem Plane.otherTwo (g : Plane q M A B) (h : 2 ≤ q) {i : α} (hi : i ∈ A) (j : β) :
    ∃ a ∈ B, ∃ b ∈ B, M i a = 1 ∧ M i b = 1 ∧ a ≠ j ∧ b ≠ j ∧ a ≠ b := by
  let S := B.filter fun x => M i x = 1
  have l : 3 ≤ S.card := by have := g.neighbours hi; unfold S; omega
  obtain ⟨a,ha,aj⟩ := exists_mem_notMem_of_card_lt_card
    (show ({j} : Finset β).card < S.card by simp; omega)
  obtain ⟨b,hb,bj⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,j} : Finset β).card < S.card by
      have := card_insert_le a ({j} : Finset β); simp only [card_singleton] at this; omega)
  simp only [S,mem_filter,mem_singleton,mem_insert,not_or] at ha hb aj bj
  exact ⟨a,ha.1,b,hb.1,ha.2,hb.2,aj,bj.2,Ne.symm bj.1⟩

/-- A corner of the affine grid defined by two pairs of parallel lines. -/
theorem Plane.corner (g : Plane q M A B) {x y : α} {a b c d l : β}
    (ha : a ∈ B) (hc : c ∈ B) (ax : M x a = 1) (bx : M x b = 1)
    (cy : M y c = 1) (dy : M y d = 1) (xl : M x l = 1) (yl : M y l = 1)
    (xy : x ≠ y) (al : a ≠ l) (cl : c ≠ l) (ab : a ≠ b) (cd : c ≠ d) :
    ∃ i ∈ A, M i a = 1 ∧ M i b = 0 ∧ M i c = 1 ∧ M i d = 0 ∧ M i l = 0 := by
  have xc := g.free.miss yl xl cy xy.symm cl.symm
  have ya := g.free.miss xl yl ax xy al.symm
  obtain ⟨i,hi,ia,ic⟩ := g.flip.join ha hc (by grind)
  change M i a = 1 at ia
  change M i c = 1 at ic
  exact ⟨i,hi,ia,g.free.miss ax ia bx (by grind) ab,ic,g.free.miss cy ic dy (by grind) cd,
    g.free.miss ax ia xl (by grind) al⟩

/-- Four affine points, with all three pairings parallel.
Only the entries needed to test representability are specified. -/
def FanoFrame (M : α → β → ℤ) : Prop :=
  ∃ i j k m x y t a b c d e f l,
    M i a = 1 ∧ M i c = 1 ∧ M j f = 1 ∧ M j a = 1 ∧ M k f = 1 ∧ M k c = 1 ∧
    M i f = 0 ∧ M j c = 0 ∧ M k a = 0 ∧
    M i l = 0 ∧ M j l = 0 ∧ M k l = 0 ∧ M m l = 0 ∧
    M k b = 1 ∧ M m b = 1 ∧ M i b = 0 ∧ M x a = 1 ∧ M x b = 1 ∧ M x l = 1 ∧
    M j d = 1 ∧ M m d = 1 ∧ M i d = 0 ∧ M y c = 1 ∧ M y d = 1 ∧ M y l = 1 ∧
    M i e = 1 ∧ M m e = 1 ∧ M j e = 0 ∧ M t f = 1 ∧ M t e = 1 ∧ M t l = 1

set_option maxHeartbeats 1600000 in
theorem Plane.diagonalBlocks (g : Plane q M A B) (h2 : 2 ≤ q) :
    (∃ P ⊆ A, ∃ T ⊆ B, (P.card : ℤ) = 6 ∧ (T.card : ℤ) = 6 ∧ mass M P T = 16) ∧
    (∃ P ⊆ A, ∃ T ⊆ B, (P.card : ℤ) = 7 ∧ (T.card : ℤ) = 7 ∧
      ((mass M P T = 21 ∧ FanoFrame M) ∨ mass M P T = 20)) := by
  obtain ⟨l,hl⟩ := g.flip.point h2
  obtain ⟨z,hz⟩ := g.point h2
  obtain ⟨x,hx,y,hy,xl,yl,_,_,xy⟩ := g.flip.otherTwo h2 hl z
  change M x l = 1 at xl
  change M y l = 1 at yl
  obtain ⟨a,ha,b,hb,xa,xb,al,bl,ab⟩ := g.otherTwo h2 hx l
  obtain ⟨c,hc,d,hd,yc,yd,cl,dl,cd⟩ := g.otherTwo h2 hy l
  have xc := g.free.miss yl xl yc xy.symm cl.symm
  have xd := g.free.miss yl xl yd xy.symm dl.symm
  have ya := g.free.miss xl yl xa xy al.symm
  have yb := g.free.miss xl yl xb xy bl.symm
  obtain ⟨i,hi,ia,ib,ic,id',il⟩ := g.corner ha hc xa xb yc yd xl yl xy al cl ab cd
  obtain ⟨j,hj,ja,jb,jd,jc,jl⟩ := g.corner ha hd xa xb yd yc xl yl xy al dl ab cd.symm
  obtain ⟨k,hk,kb,ka,kc,kd,kl⟩ := g.corner hb hc xb xa yc yd xl yl xy bl cl ab.symm cd
  obtain ⟨m,hm,mb,ma,md,mc,ml⟩ := g.corner hb hd xb xa yd yc xl yl xy bl dl ab.symm cd.symm
  obtain ⟨e,he,ie,me⟩ := g.join hi hm (by grind)
  obtain ⟨f,hf,jf,kf⟩ := g.join hj hk (by grind)
  have je := g.free.miss ia ja ie (by grind) (by grind)
  have ke := g.free.miss ic kc ie (by grind) (by grind)
  have xe := g.free.miss ia xa ie (by grind) (by grind)
  have ye := g.free.miss ic yc ie (by grind) (by grind)
  have iu := g.free.miss ja ia jf (by grind) (by grind)
  have mf := g.free.miss jd md jf (by grind) (by grind)
  have xf := g.free.miss ja xa jf (by grind) (by grind)
  have yf := g.free.miss jd yd jf (by grind) (by grind)
  obtain ⟨t,ht,te,tf⟩ := g.flip.join he hf (by grind)
  change M t e = 1 at te
  change M t f = 1 at tf
  have ta := g.free.miss ie te ia (by grind) (by grind)
  have tb := g.free.miss me te mb (by grind) (by grind)
  have tc := g.free.miss ie te ic (by grind) (by grind)
  have td := g.free.miss me te md (by grind) (by grind)

  have nt : t ∉ ({i,j,k,m,x,y} : Finset α) := by simp; grind
  have ni : i ∉ ({j,k,m,x,y} : Finset α) := by simp; grind
  have nj : j ∉ ({k,m,x,y} : Finset α) := by simp; grind
  have nk : k ∉ ({m,x,y} : Finset α) := by simp; grind
  have nm : m ∉ ({x,y} : Finset α) := by simp; grind
  have nx : x ∉ ({y} : Finset α) := by simp; grind
  have nl : l ∉ ({a,b,c,d,e,f} : Finset β) := by simp; grind
  have na : a ∉ ({b,c,d,e,f} : Finset β) := by simp; grind
  have nb : b ∉ ({c,d,e,f} : Finset β) := by simp; grind
  have nc : c ∉ ({d,e,f} : Finset β) := by simp; grind
  have nd : d ∉ ({e,f} : Finset β) := by simp; grind
  have ne : e ∉ ({f} : Finset β) := by simp; grind
  let P : Finset α := {i,j,k,m,x,y}
  let T : Finset β := {a,b,c,d,e,f}
  have sub : P ⊆ A := by intro u hu; simp [P] at hu; grind
  have sub' : T ⊆ B := by intro u hu; simp [T] at hu; grind
  have cp : (P.card : ℤ) = 6 := by simp [P,card_insert_of_notMem,ni,nj,nk,nm,nx]
  have ct : (T.card : ℤ) = 6 := by simp [T,card_insert_of_notMem,na,nb,nc,nd,ne]
  have w : mass M P T = 16 := by
    simp [mass,deg,P,T,sum_insert,ni,nj,nk,nm,nx,na,nb,nc,nd,ne,
      ia,ib,ic,id',ie,iu,ja,jb,jc,jd,je,jf,ka,kb,kc,kd,ke,kf,ma,mb,mc,md,me,mf,xa,xb,xc,xd,xe,xf,ya,yb,yc,yd,ye,yf]
  have w' : mass M (insert t P) (insert l T) = 20 + M t l := by
    simp [mass,deg,P,T,sum_insert,nt,ni,nj,nk,nm,nx,nl,na,nb,nc,nd,ne,
      ia,ib,ic,id',ie,iu,il,ja,jb,jc,jd,je,jf,jl,ka,kb,kc,kd,ke,kf,kl,ma,mb,mc,md,me,mf,ml,xa,xb,xc,xd,xe,xf,xl,ya,yb,yc,yd,ye,yf,yl,ta,tb,tc,td,te,tf]
    ring
  have cp' : ((insert t P).card : ℤ) = 7 := by rw [card_insert_of_notMem (show t ∉ P from nt)]; omega
  have ct' : ((insert l T).card : ℤ) = 7 := by rw [card_insert_of_notMem (show l ∉ T from nl)]; omega
  refine ⟨⟨P,sub,T,sub',cp,ct,w⟩,_,insert_subset ht sub,_,insert_subset hl sub',cp',ct',?_⟩
  rcases g.free.bit t l with tl|tl
  · exact Or.inr (by omega)
  exact Or.inl ⟨by omega,i,j,k,m,x,y,t,a,b,c,d,e,f,l,ia,ic,jf,ja,kf,kc,iu,jc,ka,
    il,jl,kl,ml,kb,mb,ib,xa,xb,xl,jd,md,id',yc,yd,yl,ie,me,je,tf,te,tl⟩

theorem Plane.diagonals (g : Plane q M A B) (h : 4 ≤ q) :
    Exact (side q 6) (bound q 6 16) ∧
    (Attains (side q 7) (bound q 7 21) ∨ Attains (side q 7) (bound q 7 20)) := by
  obtain ⟨⟨_,u,_,v,a,b,w⟩,_,s,_,t,x,y,e⟩ := g.diagonalBlocks (by omega)
  refine ⟨⟨six h,g.lower u v a b w⟩,?_⟩
  exact e.imp (fun z => g.lower s t x y z.1) (fun z => g.lower s t x y z)

theorem Free.fanoFrame (f : Free M) (a : (A.card : ℤ) = 7) (b : (B.card : ℤ) = 7)
    (e : 21 ≤ mass M A B) : FanoFrame M := by
  have g := f.planeAt (q := 2) (by decide) a b e
  obtain ⟨P,u,T,v,c,d,z⟩ := (g.diagonalBlocks (by decide)).2
  rcases z with z|z
  · exact z.2
  rw [eq_of_subset_of_card_le u (by omega),eq_of_subset_of_card_le v (by omega)] at z
  omega

end ZarRamsey
