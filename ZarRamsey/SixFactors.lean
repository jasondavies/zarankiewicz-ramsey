module

public import ZarRamsey.SixCheck

@[expose] public section

/-! Exhaustiveness of the three lists used for the local obstruction. -/
open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey

namespace ThirtySix

theorem idx_comm (x y : ℕ) : idx x y = idx y x := by simp [idx,min_comm,max_comm]

theorem idx_eq {i j k l : ℕ} (hi : i < 8) (hj : j < 8) (hk : k < 8) (hl : l < 8)
    (h : idx i j = idx k l) : (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  unfold idx at h; omega

structure Pairing (R : ℕ → ℕ → Prop) : Prop where
  sym : ∀ {i j}, R i j → R j i
  diff : ∀ {i j}, R i j → i ≠ j
  uniq : ∀ {i j k}, R i j → R i k → j = k

variable {R : ℕ → ℕ → Prop}

private theorem encode (p : Pairing R) (n : ℕ) (v : List ℕ)
    (size : v.length = 2*n) (nd : v.Nodup)
    (paired : ∀ i ∈ v, ∃ j ∈ v, R i j) :
    ∃ m ∈ factors n v, ∀ t, m.testBit t = true ↔
      ∃ i ∈ v, ∃ j ∈ v, R i j ∧ idx i j = t := by
  induction n generalizing v with
  | zero =>
    have e : v = [] := List.length_eq_zero_iff.mp (by omega)
    subst v; simp [factors]
  | succ n ih =>
    cases v with
    | nil => simp at size
    | cons a v =>
      obtain ⟨b,hb,r⟩ := paired a (by simp)
      have bmem : b ∈ v := (List.mem_cons.mp hb).resolve_left (p.diff r).symm
      have rem (i) : i ∈ v.erase b ↔ i ≠ b ∧ i ∈ v := nd.tail.mem_erase_iff
      have live (i) (hi : i ∈ v.erase b) : ∃ j ∈ v.erase b, R i j := by
        obtain ⟨ne,h⟩ := (rem i).mp hi
        obtain ⟨j,hj,e⟩ := paired i (List.mem_cons_of_mem _ h)
        have na : j ≠ a := by rintro rfl; exact ne (p.uniq (p.sym e) r)
        have nb : j ≠ b := by rintro rfl; exact nd.notMem ((p.uniq (p.sym e) (p.sym r)) ▸ h)
        exact ⟨j,(rem j).mpr ⟨nb,(List.mem_cons.mp hj).resolve_left na⟩,e⟩
      obtain ⟨x,mem,hx⟩ := ih (v.erase b) (by
        rw [List.length_erase_of_mem bmem]
        simp only [List.length_cons] at size
        omega) (nd.tail.erase b) live
      refine ⟨2^idx a b ||| x,List.mem_flatMap.mpr ⟨b,bmem,List.mem_map.mpr ⟨x,mem,rfl⟩⟩,?_⟩
      intro t
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,hx]
      constructor
      · rintro (e|⟨i,hi,j,hj,u,w⟩)
        · exact ⟨a,by simp,b,hb,r,e⟩
        · exact ⟨i,List.mem_cons_of_mem _ ((rem i).mp hi).2,j,
            List.mem_cons_of_mem _ ((rem j).mp hj).2,u,w⟩
      · rintro ⟨i,hi,j,hj,u,rfl⟩
        rcases List.mem_cons.mp hi with rfl|hi
        · rw [p.uniq u r]; exact Or.inl rfl
        rcases List.mem_cons.mp hj with rfl|hj
        · rw [p.uniq (p.sym u) r]; exact Or.inl (idx_comm _ _)
        right
        have ni : i ≠ b := by rintro rfl; exact nd.notMem ((p.uniq u (p.sym r)) ▸ hj)
        have nj : j ≠ b := by rintro rfl; exact nd.notMem ((p.uniq (p.sym u) (p.sym r)) ▸ hi)
        exact ⟨i,(rem i).mpr ⟨ni,hi⟩,j,(rem j).mpr ⟨nj,hj⟩,u,rfl⟩

structure Code (R : ℕ → ℕ → Prop) (m : ℕ) : Prop where
  mem : m ∈ allFactors
  bits : ∀ t, m.testBit t = true ↔
    ∃ i < 8, ∃ j < 8, R i j ∧ idx i j = t

theorem Pairing.code (p : Pairing R) (h : ∀ i < 8, ∃ j < 8, R i j) : ∃ m, Code R m := by
  have mem (i : ℕ) : i ∈ vertices ↔ i < 8 := by simp [vertices]; omega
  obtain ⟨m,h1,h2⟩ := encode p 4 vertices (by decide) (by decide) (by simp_rw [mem]; exact h)
  simp_rw [mem] at h2
  exact ⟨m,h1,h2⟩

variable {x y : ℕ}
theorem Code.edge (c : Code R x) (p : Pairing R) {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    x.testBit (idx i j) = true ↔ R i j := by
  rw [c.bits]
  constructor
  · rintro ⟨a,ha,b,hb,r,e⟩
    rcases idx_eq ha hb hi hj e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact r
    · exact p.sym r
  · exact fun r => ⟨i,hi,j,hj,r,rfl⟩

theorem Code.partner (c : Code R x) (p : Pairing R) {i : ℕ} (hi : i < 8) :
    x.testBit i = true ↔ R 0 i := by
  simpa [idx] using c.edge p (by decide : 0 < 8) hi

def Single (x y : ℕ) : Prop :=
  ∀ i j, x.testBit i = true → y.testBit i = true → x.testBit j = true → y.testBit j = true → i = j

theorem Single.eq (p : Single x y) {i : ℕ} (h : x.testBit i = true)
    (k : y.testBit i = true) : x &&& y = 2^i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨v,w⟩ => p i j h k v w, by rintro rfl; exact ⟨h,k⟩⟩

theorem Single.ok (p : Single x y) : compatible x y = true := by
  unfold compatible
  by_cases q : x &&& y = 0
  · simp [q]
  obtain ⟨h,k⟩ := Bool.and_eq_true _ _ |>.mp (Nat.testBit_and _ _ _ ▸ Nat.testBit_log2 q)
  exact (Bool.or_eq_true _ _).mpr (Or.inr (beq_iff_eq.mpr (p.eq h k)))

theorem zeroOf {x y : ℕ}
    (h : ∀ i, x.testBit i = true → y.testBit i = true → False) : x &&& y = 0 := by
  by_contra e
  have a := Nat.testBit_log2 e
  rw [Nat.testBit_and,Bool.and_eq_true] at a
  exact h _ a.1 a.2

private theorem sortedTriple {G : ℕ → Prop} {x y z : ℕ}
    (hx : x ∈ through ∧ G x) (hy : y ∈ through ∧ G y) (hz : z ∈ through ∧ G z)
    (a : x ≤ y) (b : y ≤ z) (xy : x &&& y = 2) (xz : x &&& z = 2) (yz : y &&& z = 2) :
    ∃ t ∈ triples, ∀ m ∈ t, G m := by
  refine ⟨[x,y,z],List.mem_flatMap.mpr ⟨x,hx.1,List.mem_flatMap.mpr ⟨y,
    List.mem_filter.mpr ⟨hy.1,by simp [a,xy]⟩,List.mem_map.mpr
      ⟨z,List.mem_filter.mpr ⟨hz.1,by simp [b,xz,yz]⟩,rfl⟩⟩⟩,?_⟩
  simp [hx.2,hy.2,hz.2]

theorem chooseTriple {G : ℕ → Prop} {x y z : ℕ}
    (hx : x ∈ through ∧ G x) (hy : y ∈ through ∧ G y) (hz : z ∈ through ∧ G z)
    (xy : x &&& y = 2) (xz : x &&& z = 2) (yz : y &&& z = 2) :
    ∃ t ∈ triples, ∀ m ∈ t, G m := by
  have yx := (Nat.and_comm y x).trans xy
  have zx := (Nat.and_comm z x).trans xz
  have zy := (Nat.and_comm z y).trans yz
  rcases le_total x y with a|a
  · rcases le_total y z with b|b
    · exact sortedTriple hx hy hz a b xy xz yz
    rcases le_total x z with c|c
    · exact sortedTriple hx hz hy c b xz xy zy
    · exact sortedTriple hz hx hy c a zx zy xy
  · rcases le_total x z with b|b
    · exact sortedTriple hy hx hz a b yx yz xz
    rcases le_total y z with c|c
    · exact sortedTriple hy hz hx c b yz yx zx
    · exact sortedTriple hz hy hx c a zy zx yx

/-- To find a cover in the search tree, it suffices to have a disjoint
family with a factor through each required edge incident to 0. -/
theorem coverOf {ι : Type} (m : ι → ℕ) (n : ℕ) (pool : List ℕ) (G : ι → Prop)
    (mem : ∀ i, G i → m i ∈ pool)
    (apart : ∀ i j, G i → G j → i ≠ j → m i &&& m j = 0)
    (uniq : ∀ i, G i → ∀ a b : ℕ, a ≤ n+1 → b ≤ n+1 →
      (m i).testBit a = true → (m i).testBit b = true → a = b)
    (get : ∀ a : ℕ, 2 ≤ a → a ≤ n+1 → ∃ i, G i ∧ (m i).testBit a = true) :
    ∃ c ∈ covers n pool, ∀ y ∈ c, ∃ i, G i ∧ m i = y := by
  induction n generalizing pool G with
  | zero => exact ⟨[],by simp [covers],by simp⟩
  | succ n ih =>
    obtain ⟨i,gi,hi⟩ := get (n+2) (by omega) le_rfl
    obtain ⟨c,hc,key⟩ := ih (pool.filter fun y => m i &&& y == 0)
      (fun j => G j ∧ i ≠ j)
      (fun j h => List.mem_filter.mpr ⟨mem j h.1,beq_iff_eq.mpr (apart i j gi h.1 h.2)⟩)
      (fun j k hj hk => apart j k hj.1 hk.1)
      (fun j hj a b ha hb => uniq j hj.1 a b (by omega) (by omega))
      (by
        intro a ha b
        obtain ⟨j,gj,hj⟩ := get a ha (by omega)
        refine ⟨j,⟨gj,?_⟩,hj⟩
        rintro rfl
        have := uniq i gi _ _ (by omega : a ≤ n+1+1) le_rfl hj hi
        omega)
    refine ⟨m i::c,List.mem_flatMap.mpr ⟨m i,List.mem_filter.mpr ⟨mem i gi,hi⟩,
      List.mem_map.mpr ⟨c,hc,rfl⟩⟩,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact ⟨i,gi,rfl⟩
    obtain ⟨j,gj,e⟩ := key y h
    exact ⟨j,gj.1,e⟩

theorem noPair {t a b : List ℕ} (ht : t ∈ triples) (ha : a ∈ covers 6 (allowed t))
    (hb : b ∈ covers 6 (allowed t)) (h : ∀ i ∈ a, ∀ j ∈ b, compatible i j = true) : False := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp
    (show (covers 6 (allowed t)).all (fun c => (covers 6 (allowed t)).all
      (fun d => !(fits c d))) = true from List.all_eq_true.mp obstruction t ht) a ha) b hb
  have k : fits a b = true := List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr (h i hi)
  simp [k] at e

end ThirtySix
end ZarRamsey
