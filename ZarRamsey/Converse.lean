module

public import ZarRamsey.SubplaneIn

@[expose] public section
open Finset Function
open scoped Classical
namespace ZarRamsey

theorem exact_iff_subplane {s q : ℤ} (hs : 2 ≤ s) (hq : rebuildOrder s ≤ q) :
    Exact (side q (planeSize s)) (subBound q s) ↔ ContainsPlane q s := by
  constructor
  · rintro ⟨_,α,β,M,A,B,f,ca,cb,e⟩
    let R : A → B → ℤ := fun i j => M i.val j.val
    have fr : Free R := by
      refine ⟨fun _ _ => f.bit _ _,?_⟩
      intro i k j l ne w x y z
      exact Subtype.ext (f.rect (i := i.val) (i' := k.val) (j := j.val) (j' := l.val)
        (fun h => ne (Subtype.ext h)) w x y z)
    have me : mass R univ univ = subBound q s := by
      change ∑ i ∈ A.attach, ∑ j ∈ B.attach, M i.val j.val = _
      simp only [sum_attach]
      rw [sum_attach A (fun i => ∑ j ∈ B, M i j)]
      exact e
    obtain ⟨p,t⟩ := completion hs hq fr (by simpa using ca) (by simpa using cb) me
    exact insertedPlane p t
  · rintro ⟨_,_,_,_,_,_,_,g,p,a,b⟩
    refine ⟨tightUpper hs (max_le_iff.mp hq).2,g.lower a b p.rows p.cols ?_⟩
    unfold mass
    rw [sum_congr rfl p.row,sum_const,nsmul_eq_mul,p.rows]

theorem sevenDichotomy {q : ℕ} (hp : IsPrimePow q) (hq : 8 ≤ q) :
    (Exact (side q 7) (bound q 7 21) ↔ ContainsPlane q 2) ∧
    (¬ContainsPlane q 2 → Exact (side q 7) (bound q 7 20)) := by
  have iff : Exact (side q 7) (bound q 7 21) ↔ ContainsPlane q 2 :=
    exact_iff_subplane (by decide : (2:ℤ) ≤ 2) (by norm_num [rebuildOrder,degreeOrder]; omega)
  obtain ⟨up,lo⟩ := sevenGap hp (by omega)
  refine ⟨iff,fun hn => ?_⟩
  have no : ¬ Attains (side q 7) (bound q 7 21) := fun h => hn (iff.mp ⟨up,h⟩)
  refine ⟨?_,lo.resolve_left no⟩
  intro α β M A B f ca cb
  have le := up M A B f ca cb
  have ne : mass M A B ≠ bound q 7 21 := fun e => no ⟨α,β,M,A,B,f,ca,cb,e⟩
  unfold bound at *
  omega

end ZarRamsey
