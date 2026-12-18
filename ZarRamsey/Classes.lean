module

public import ZarRamsey.Positive

@[expose] public section

open Finset Function
open scoped Classical
noncomputable section
namespace ZarRamsey
variable {α β : Type} [Fintype α] [Fintype β] {q s : ℤ} {M : α → β → ℤ}

/-- A class consists of a light row together with the rows it misses. -/
def parts (M : α → β → ℤ) (q : ℤ) := (low M q).image (part M q)
abbrev Classes (M : α → β → ℤ) (q : ℤ) := ↥(parts M q)
def inc (M : α → β → ℤ) (q : ℤ) (i : α) (c : Classes M q) : ℤ :=
  if i ∈ c.val then 1 else 0
def onBlock (M : α → β → ℤ) (q : ℤ) (c : Classes M q) (t : Classes (swap M) q) : ℤ :=
  if ∃ i ∈ c.val, ∃ j ∈ t.val, M i j = 1 then 1 else 0

structure Large (M : α → β → ℤ) (q s : ℤ) : Prop extends Tight M q s where
  large : 8 ≤ q

theorem Large.flip (g : Large M q s) : Large (swap M) q s :=
  ⟨g.toTight.flip,g.large⟩

theorem Large.dpos (g : Large M q s) : 0 < q-s := by
  have h := g.hq
  unfold degreeOrder at h
  split at h
  next => omega
  next => nlinarith [g.hs,mul_nonneg (show 0 ≤ s by have := g.hs; omega) (sq_nonneg s)]

theorem memLow {i : α} : i ∈ low M q ↔ flag M q i = 0 := by simp [flag,low,light]
theorem memHigh {i : α} : i ∈ high M q ↔ flag M q i = 1 := by simp [flag,high,heavy]
theorem Large.related (g : Large M q s) {i j : α} (e : W M q i j = 1) :
    i ∈ low M q ∧ j ∈ low M q ∧ part M q i = part M q j := by
  have a := memPart.mpr e
  exact ⟨g.partLow (symPart a),g.partLow a,g.same g.large a⟩

theorem Large.self (g : Large M q s) {i : α} (hi : i ∈ low M q) : i ∈ part M q i := by
  rw [memPart,g.diag,flag0 hi]; decide

theorem Large.member (g : Large M q s) (c : Classes M q) {i : α} :
    i ∈ c.val ↔ i ∈ low M q ∧ part M q i = c.val := by
  obtain ⟨j,_,e⟩ := mem_image.mp c.property
  refine ⟨fun h => ?_, fun h => h.2 ▸ g.self h.1⟩
  rw [← e] at h ⊢
  have m := g.related (memPart.mp h)
  exact ⟨m.2.1,m.2.2.symm⟩

theorem Large.card (g : Large M q s) (c : Classes M q) : (c.val.card : ℤ) = q-s := by
  obtain ⟨j,hj,e⟩ := mem_image.mp c.property
  rw [←e]
  exact g.partCard hj

theorem Large.pick (g : Large M q s) (c : Classes M q) : ∃ i, i ∈ c.val :=
  card_pos.mp (by have := g.card c; have := g.dpos; omega)

theorem Large.fibres (g : Large M q s) (f : α → ℤ) :
    ∑ c : Classes M q, ∑ i ∈ c.val, f i = ∑ i ∈ low M q, f i := by
  have maps : ∀ i ∈ low M q, part M q i ∈ parts M q := fun _ h => mem_image_of_mem _ h
  change ∑ c ∈ (parts M q).attach, ∑ i ∈ c.val, f i = _
  rw [sum_attach (parts M q) (fun c => ∑ i ∈ c, f i), ← sum_fiberwise_of_maps_to maps f]
  apply sum_congr rfl
  intro c hc
  have e : c = (low M q).filter fun i => part M q i = c := by
    ext i
    rw [mem_filter]; exact g.member ⟨c,hc⟩
  exact congrArg (fun t => ∑ i ∈ t, f i) e

theorem Large.num (g : Large M q s) : (Fintype.card (Classes M q) : ℤ) = planeSize s := by
  have e := g.fibres (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,g.card,card_univ] at e
  have c := splitCard M univ univ q
  rw [g.cardH,g.na] at c
  apply mul_right_cancel₀ g.dpos.ne'
  unfold side planeSize at *
  linarith only [e,c]

def cls (M : α → β → ℤ) (q : ℤ) {i : α} (hi : i ∈ low M q) : Classes M q :=
  ⟨part M q i, mem_image_of_mem _ hi⟩

theorem Large.unique (g : Large M q s) {i : α} (hi : i ∈ low M q)
    (c : Classes M q) : i ∈ c.val ↔ cls M q hi = c :=
  (g.member c).trans ⟨fun e => Subtype.ext e.2,fun e => ⟨hi,congrArg Subtype.val e⟩⟩

theorem Large.incSum (g : Large M q s) (i : α) (f : Classes M q → ℤ) :
    ∑ c, inc M q i c * f c =
      if hi : i ∈ low M q then f (cls M q hi) else 0 := by
  by_cases hi : i ∈ low M q
  · rw [dite_eq_left hi]
    simp [inc,g.unique hi,ite_mul]
  · rw [dite_eq_right hi]; apply sum_eq_zero; intro c _
    have hn : i ∉ c.val := fun h => hi ((g.member c).mp h).1
    simp [inc,hn]

theorem Large.incDeg (g : Large M q s) (i : α) :
    ∑ c, inc M q i c = 1-flag M q i := by
  have e := g.incSum i (fun _ => 1)
  simp only [mul_one] at e
  rw [e]; split <;> rename_i h
  · rw [flag0 h]; decide
  · have hp : i ∈ high M q := mem_filter.mpr ⟨mem_univ _,by simpa [low,light] using h⟩
    rw [flag1 hp]; decide

theorem Large.incDot (g : Large M q s) (i j : α) :
    ∑ c, inc M q i c * inc M q j c = W M q i j := by
  rw [g.incSum i (inc M q j)]
  split
  · simp only [inc,cls,memPart]
    rcases g.wbit i j with h|h <;> simp [h]
  · rename_i hi
    exact (g.wzero _ _ (flag1 (show i ∈ high M q by simpa [high,heavy,low,light] using hi))).symm

theorem Large.byClass (g : Large M q s) (c : Classes M q) {i} (hi : i ∈ c.val)
    (f : α → ℤ) : ∑ t ∈ c.val, f t = ∑ t, W M q i t * f t := by
  rw [← ((g.member c).mp hi).2, part, sum_filter]
  exact sum_congr rfl fun t _ => by rcases g.wbit i t with h|h <;> simp [h]

theorem Large.colClass (g : Large M q s) (c : Classes M q) (j : β)
    (hj : j ∈ high (swap M) q) : ∑ i ∈ c.val, M i j = 1 := by
  obtain ⟨i,hi⟩ := g.pick c
  rw [g.byClass c hi,g.wheavy i j (flag1 hj),flag0 ((g.member c).mp hi).1]
  decide

theorem Large.oneClass (g : Large M q s) (c : Classes M q) {i k : α}
    (hi : i ∈ c.val) (hk : k ∈ c.val) {j : β} (e : M i j = 1) (f : M k j = 1) :
    i = k := by
  by_contra ne
  have w : W M q i k = 1 := memPart.mp (by rw [((g.member c).mp hi).2]; exact hk)
  have z : M i j*M k j ≤ hit M i k := single_le_sum
    (fun l _ => mul_nonneg (g.free.nonneg _ l) (g.free.nonneg _ l)) (mem_univ j)
  simp [W,ne] at w
  rw [e,f] at z
  linarith

theorem Large.balance (g : Large M q s) (c : Classes M q) (t : Classes (swap M) q)
    {i j} (hi : i ∈ c.val) (hj : j ∈ t.val) :
    ∑ k ∈ c.val, M k j = ∑ l ∈ t.val, M i l := by
  rw [g.byClass c hi,g.flip.byClass t hj,g.comm,
    flag0 ((g.member c).mp hi).1,flag0 ((g.flip.member t).mp hj).1,add_zero,sub_zero]
  exact sum_congr rfl fun l _ => by rw [Wsym _ _ l j,mul_comm]

theorem Large.blockVal (g : Large M q s) (c : Classes M q) (t : Classes (swap M) q)
    {i} (hi : i ∈ c.val) : ∑ l ∈ t.val, M i l = onBlock M q c t := by
  unfold onBlock
  split
  · rename_i e
    obtain ⟨k,hk,j,hj,h⟩ := e
    rw [←g.balance c t hi hj, sum_eq_single_of_mem k hk, h]
    intro x hx ne
    rcases g.free.bit x j with v|v
    · exact v
    exact (ne (g.oneClass c hx hk v h)).elim
  · rename_i e
    apply sum_eq_zero; intro l hl
    rcases g.free.bit i l with v|v
    · exact v
    exact (e ⟨i,hi,l,hl,v⟩).elim

theorem onFlip (c : Classes M q) (t : Classes (swap M) q) :
    onBlock (swap M) q t c = onBlock M q c t := by
  unfold onBlock swap
  split_ifs <;> grind

theorem Large.blockSum (g : Large M q s) (c : Classes M q) :
    ∑ t, onBlock M q c t = s^2 := by
  obtain ⟨i,hi⟩ := g.pick c
  simp_rw [← g.blockVal c _ hi]
  rw [g.flip.fibres]
  exact g.flip.lightdeg i (flag0 ((g.member c).mp hi).1)

end ZarRamsey
