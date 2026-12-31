import AnyDeletion.One

/-!
# Eleven rays are not enough (064j section 4)
-/

open scoped InnerProductSpace
open TriangleRules CosineField OneFailure SignField

namespace AnyDeletion

variable {V : Type} {x : V → E} {T : Set V} {v : V} {F : Fin 3 → V}

/-- **The product argument of section 4.**  A path `w₁, w₂, w₃, w₄` of right angles with centres `s₁, s₂, s₃`; `D` is at a right angle to both ends, and `f, g, k` are orthogonal axes with
`f ⊥ s₁`, `g ⊥ s₂`, `k ⊥ s₃`.  Then `g` is not at a right angle to `D`. -/
theorem fourth_not_middle {w₁ w₂ w₃ w₄ s₁ s₂ s₃ D f g k : E} (n1 : w₁ ≠ 0) (n2 : w₂ ≠ 0) (n3 : w₃ ≠ 0) (ns : s₂ ≠ 0) (nD : D ≠ 0) (nf : f ≠ 0) (ng : g ≠ 0) (nk : k ≠ 0)
    (n14 : ∀ r : ℝ, w₄ ≠ r • w₁) (h12 : ⟪w₁, w₂⟫_ℝ = 0) (h23 : ⟪w₂, w₃⟫_ℝ = 0) (h34 : ⟪w₃, w₄⟫_ℝ = 0)
    (a1 : ⟪s₁, w₁⟫_ℝ = 0) (a2 : ⟪s₁, w₂⟫_ℝ = 0) (b2 : ⟪s₂, w₂⟫_ℝ = 0) (b3 : ⟪s₂, w₃⟫_ℝ = 0) (c3 : ⟪s₃, w₃⟫_ℝ = 0) (c4 : ⟪s₃, w₄⟫_ℝ = 0)
    (o1 : ⟪s₁, s₂⟫_ℝ ≠ 0) (o3 : ⟪s₃, s₂⟫_ℝ ≠ 0) (d1 : ⟪D, w₁⟫_ℝ = 0) (d4 : ⟪D, w₄⟫_ℝ = 0)
    (fg : ⟪f, g⟫_ℝ = 0) (fk : ⟪f, k⟫_ℝ = 0) (gk : ⟪g, k⟫_ℝ = 0) (f1 : ⟪f, s₁⟫_ℝ = 0) (g2 : ⟪g, s₂⟫_ℝ = 0) (k3 : ⟪k, s₃⟫_ℝ = 0) : ⟪g, D⟫_ℝ ≠ 0 := by
  intro gD
  have ss : 0 < ⟪s₂, s₂⟫_ℝ := real_inner_self_pos.2 ns
  have sy : ∀ {a b : E}, ⟪a, b⟫_ℝ = 0 → ⟪b, a⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  -- rescale `s₁`, `s₃`
  let A : E := (⟪s₂, s₂⟫_ℝ / ⟪s₁, s₂⟫_ℝ) • s₁
  let C : E := (⟪s₂, s₂⟫_ℝ / ⟪s₃, s₂⟫_ℝ) • s₃
  have As : ⟪A, s₂⟫_ℝ = ⟪s₂, s₂⟫_ℝ := by simp only [A, real_inner_smul_left]; field_simp
  have Cs : ⟪C, s₂⟫_ℝ = ⟪s₂, s₂⟫_ℝ := by simp only [C, real_inner_smul_left]; field_simp
  have A1 : ⟪A, w₁⟫_ℝ = 0 := by simp only [A, real_inner_smul_left, a1, mul_zero]
  have A2 : ⟪A, w₂⟫_ℝ = 0 := by simp only [A, real_inner_smul_left, a2, mul_zero]
  have C3 : ⟪C, w₃⟫_ℝ = 0 := by simp only [C, real_inner_smul_left, c3, mul_zero]
  have C4 : ⟪C, w₄⟫_ℝ = 0 := by simp only [C, real_inner_smul_left, c4, mul_zero]
  have fA : ⟪f, A⟫_ℝ = 0 := by simp only [A, real_inner_smul_right, f1, mul_zero]
  have kC : ⟪k, C⟫_ℝ = 0 := by simp only [C, real_inner_smul_right, k3, mul_zero]
  have ps := fun p q => parseval n2 n3 ns h23 (sy b2) (sy b3) p q
  have AC : ⟪A, C⟫_ℝ = ⟪s₂, s₂⟫_ℝ := by
    rw [ps, A2, sy C3, As, real_inner_comm C s₂, Cs]; field_simp; ring
  -- `A + C - s₂` is at a right angle to both ends
  have q1 : ⟪A + C - s₂, w₁⟫_ℝ = 0 := by
    have : ⟪C - s₂, w₁⟫_ℝ = 0 := by
      rw [ps, sy h12, inner_sub_left C s₂ w₃, C3, b3, inner_sub_left C s₂ s₂, Cs]; ring
    rw [add_sub_assoc, inner_add_left, A1, this, add_zero]
  have q4 : ⟪A + C - s₂, w₄⟫_ℝ = 0 := by
    have : ⟪A - s₂, w₄⟫_ℝ = 0 := by
      rw [ps, h34, inner_sub_left A s₂ w₂, A2, b2, inner_sub_left A s₂ s₂, As]; ring
    rw [add_sub_right_comm, inner_add_left, C4, this, add_zero]
  obtain ⟨r, hr⟩ := BowTies.perp_unique n1 nD n14 d1 d4 q1 q4
  have g0 : ⟪g, A⟫_ℝ + ⟪g, C⟫_ℝ = 0 := by
    have : ⟪g, A + C - s₂⟫_ℝ = 0 := by rw [hr, real_inner_smul_right, gD, mul_zero]
    rw [inner_sub_right, inner_add_right, g2] at this; linarith
  have e := parseval nf ng nk fg fk gk A C
  rw [sy fA, kC, AC, real_inner_comm g A] at e
  have gg : 0 < ⟪g, g⟫_ℝ := real_inner_self_pos.2 ng
  have : ⟪g, A⟫_ℝ * ⟪g, C⟫_ℝ / ⟪g, g⟫_ℝ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by rw [show ⟪g, C⟫_ℝ = -⟪g, A⟫_ℝ by linarith]; nlinarith [sq_nonneg ⟪g, A⟫_ℝ]) gg.le
  rw [zero_mul, zero_div, mul_zero, zero_div] at e
  linarith

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
/-- The three edges on four points: a star or a path. -/
theorem star_or_path : ∀ a a' b b' c c' : Fin 4, a ≠ a' → b ≠ b' → c ≠ c' → (∀ w, w = a ∨ w = a' ∨ w = b ∨ w = b' ∨ w = c ∨ w = c') →
    ¬(a = b ∧ a' = b') → ¬(a = b' ∧ a' = b) → ¬(a = c ∧ a' = c') → ¬(a = c' ∧ a' = c) → ¬(b = c ∧ b' = c') → ¬(b = c' ∧ b' = c) →
    ∃ p q r : Bool, (cond p a a' = cond q b b' ∧ cond q b b' = cond r c c') ∨ (cond p a a' = cond q b b' ∧ cond (!q) b b' = cond r c c') ∨
      (cond p b b' = cond q a a' ∧ cond (!q) a a' = cond r c c') ∨ (cond p a a' = cond q c c' ∧ cond (!q) c c' = cond r b b') := by decide +kernel

/-- The path of section 4. -/
structure Path (x : V → E) (T : Set V) (F : Fin 3 → V) (D : V) (s : Fin 3 → V) (i j k : Fin 3) (w₁ w₂ w₃ w₄ : V) : Prop where
  idx : i ≠ j ∧ i ≠ k ∧ j ≠ k
  one : Pair x T F (s i) w₁ w₂
  two : Pair x T F (s j) w₂ w₃
  three : Pair x T F (s k) w₃ w₄
  end₁ : (orthGraph x).Adj D w₁
  end₂ : (orthGraph x).Adj D w₄
  ne : w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₄

/-- The setting: one missed base, one blocker `s i` of each axis, `D` the only further ray of `T`. -/
structure Setting (x : V → E) (T : Set V) (v : V) (F : Fin 3 → V) (D : V) (s : Fin 3 → V) : Prop where
  ins : Inside x T v
  one : IsOneFailure (orthGraph x) T F
  zero : F 0 = v
  block : ∀ i, (orthGraph x).Adj (F i) (s i)
  mem : ∀ i, s i ∈ T
  memD : D ∈ T
  neD : ∀ i, D ≠ s i
  all : ∀ t ∈ T, t = D ∨ ∃ i, t = s i

variable {D : V} {s : Fin 3 → V} (Z : Setting x T v F D s)

include Z in
theorem Setting.inj : Function.Injective s := fun i j e => by
  by_contra hij
  exact blocker_one Z.ins.sq Z.one (Z.mem i) hij (Z.block i) (e ▸ Z.block j)

/-- Every ray is in `T`, an axis, or one of the interior rays `W`. -/
def Covers (x : V → E) (T : Set V) (F : Fin 3 → V) (W : V → Prop) : Prop := (∀ w, w ∈ T ∨ (∃ i, w = F i) ∨ W w) ∧ ∀ w, W w → w ∉ T ∧ Interior (orthGraph x) F w

include Z in
/-- The leaves of a base with centre in `T`, in which an axis does not occur with another axis: both are interior. -/
theorem Setting.leaves {W : V → Prop} (hW : Covers x T F W) {t y z : V} (ht : t ∈ T) (hb : Base (orthGraph x) t y z) : W y ∧ W z := by
  have key : ∀ {y z}, Base (orthGraph x) t y z → W y := fun {y z} hb => by
    rcases hW.1 y with m | ⟨i, rfl⟩ | m
    · exact absurd hb.1 (Z.one.indep t ht y m)
    · exfalso
      rcases hW.1 z with m | ⟨j, rfl⟩ | m
      · exact Z.one.indep t ht z m hb.2.1
      · have ij : i ≠ j := fun e => hb.2.2.ne (by rw [e])
        exact blocker_one Z.ins.sq Z.one ht ij hb.1.symm hb.2.1.symm
      · exact ((hW.2 z m).2 i).2 hb.2.2.symm
    · exact m
  exact ⟨key hb, key (Base.swap hb)⟩

include Z in
/-- An interior ray outside `T` has a third neighbour: `D`, another centre, or an interior ray. -/
theorem Setting.third {W : V → Prop} (hW : Covers x T F W) {i : Fin 3} {y z : V} (P : Pair x T F (s i) y z) (hs : ∀ j, j ≠ i → ¬(orthGraph x).Adj y (s j))
    (hw : ∀ w, W w → w ≠ z → ¬(orthGraph x).Adj y w) : (orthGraph x).Adj D y := by
  obtain ⟨c, yc, cz, cs⟩ := Z.ins.third y P.left.1 (fun e => (P.left.2 0).1 (e.trans Z.zero.symm)) z (s i)
  rcases hW.1 c with m | ⟨j, rfl⟩ | m
  · rcases Z.all c m with rfl | ⟨j, rfl⟩
    · exact yc.symm
    · exact absurd yc (hs j fun e => cs (by rw [e]))
  · exact absurd yc (P.left.2 j).2
  · exact absurd yc (hw c m cz)

theorem Path.symm {i j k : Fin 3} {w₁ w₂ w₃ w₄ : V} (P : Path x T F D s i j k w₁ w₂ w₃ w₄) : Path x T F D s k j i w₄ w₃ w₂ w₁ where
  idx := ⟨P.idx.2.2.symm, P.idx.2.1.symm, P.idx.1.symm⟩
  one := ⟨P.three.mem, Base.swap P.three.base, P.three.right, P.three.left⟩
  two := ⟨P.two.mem, Base.swap P.two.base, P.two.right, P.two.left⟩
  three := ⟨P.one.mem, Base.swap P.one.base, P.one.right, P.one.left⟩
  end₁ := P.end₂
  end₂ := P.end₁
  ne := ⟨P.ne.2.2.symm, P.ne.2.1.symm, P.ne.1.symm⟩

section
variable {i j k : Fin 3} {w₁ w₂ w₃ w₄ : V} (hW : Covers x T F fun w => w = w₁ ∨ w = w₂ ∨ w = w₃ ∨ w = w₄)

include Z in
/-- No further right angles between the four interior rays. -/
theorem Setting.no_chord (one : Pair x T F (s i) w₁ w₂) (two : Pair x T F (s j) w₂ w₃) (three : Pair x T F (s k) w₃ w₄) (n13 : w₁ ≠ w₃) (n24 : w₂ ≠ w₄) :
    ¬(orthGraph x).Adj w₁ w₃ ∧ ¬(orthGraph x).Adj w₂ w₄ ∧ ¬(orthGraph x).Adj w₁ w₄ :=
  ⟨fun a => no_tri Z.one one.left.1 one.right.1 two.right.1 ⟨one.left.2, one.right.2, two.right.2⟩ ⟨one.base.2.2, a, two.base.2.2⟩,
   fun a => no_tri Z.one two.left.1 two.right.1 three.right.1 ⟨two.left.2, two.right.2, three.right.2⟩ ⟨two.base.2.2, a, three.base.2.2⟩,
   fun a => Z.ins.sq w₁ w₂ w₃ w₄ n13 n24 one.base.2.2 two.base.2.2 three.base.2.2 a.symm⟩

include Z hW in
/-- The bases at the rays of `T` are the three of the path. -/
theorem Setting.only (P : Path x T F D s i j k w₁ w₂ w₃ w₄) {t y z : V} (ht : t ∈ T) (hb : Base (orthGraph x) t y z) :
    (t = s i ∧ (y = w₁ ∨ z = w₁) ∧ (y = w₂ ∨ z = w₂)) ∨ (t = s j ∧ (y = w₂ ∨ z = w₂)) ∨ t = s k := by
  obtain ⟨c13, c24, c14⟩ := Z.no_chord P.one P.two P.three P.ne.1 P.ne.2.2
  have sq := Z.ins.sq
  have b1 := P.one.base; have b2 := P.two.base; have b3 := P.three.base
  obtain ⟨hy, hz⟩ := Z.leaves hW ht hb
  have key : ∀ {y z}, Base (orthGraph x) t y z → (y = w₁ ∧ z = w₂ → t = s i) ∧ (y = w₂ ∧ z = w₃ → t = s j) ∧ (y = w₃ ∧ z = w₄ → t = s k) := fun {y z} hb =>
    ⟨by rintro ⟨rfl, rfl⟩; exact apex sq hb.2.2 hb.1 hb.2.1 b1.1 b1.2.1, by rintro ⟨rfl, rfl⟩; exact apex sq hb.2.2 hb.1 hb.2.1 b2.1 b2.2.1,
     by rintro ⟨rfl, rfl⟩; exact apex sq hb.2.2 hb.1 hb.2.1 b3.1 b3.2.1⟩
  have k1 := key hb
  have k2 := key (Base.swap hb)
  have a := hb.2.2
  rcases hy with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl a.ne | exact absurd a c13 | exact absurd a c24 | exact absurd a c14 | exact absurd a.symm c13 | exact absurd a.symm c24 | exact absurd a.symm c14 | skip
  · exact Or.inl ⟨k1.1 ⟨rfl, rfl⟩, Or.inl rfl, Or.inr rfl⟩
  · exact Or.inl ⟨k2.1 ⟨rfl, rfl⟩, Or.inr rfl, Or.inl rfl⟩
  · exact Or.inr (Or.inl ⟨k1.2.1 ⟨rfl, rfl⟩, Or.inl rfl⟩)
  · exact Or.inr (Or.inl ⟨k2.2.1 ⟨rfl, rfl⟩, Or.inr rfl⟩)
  · exact Or.inr (Or.inr (k1.2.2 ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inr (k2.2.2 ⟨rfl, rfl⟩))

include Z in
/-- `w₁` is not at a right angle to the two other centres. -/
theorem Setting.far (P : Path x T F D s i j k w₁ w₂ w₃ w₄) : ¬(orthGraph x).Adj w₁ (s j) ∧ ¬(orthGraph x).Adj w₁ (s k) ∧ ¬(orthGraph x).Adj w₂ (s k) ∧ ¬(orthGraph x).Adj w₂ D := by
  have sq := Z.ins.sq
  have b1 := P.one.base; have b2 := P.two.base; have b3 := P.three.base
  refine ⟨fun a => P.idx.1 (Z.inj (apex sq b1.2.2 b1.1 b1.2.1 a.symm b2.1)), fun a => ?_, fun a => P.idx.2.2 (Z.inj (apex sq b2.2.2 b2.1 b2.2.1 a.symm b3.1)),
    fun a => Z.neD i (apex sq b1.2.2 P.end₁ a.symm b1.1 b1.2.1)⟩
  exact sq w₁ (s k) w₃ w₂ P.ne.1 (fun e => P.one.right.1 (e ▸ Z.mem k)) a b3.1 b2.2.2.symm b1.2.2.symm

/-- Independence of four listed rays. -/
theorem four_indep {G : SimpleGraph V} {a b c d : V} (h1 : ¬G.Adj a b) (h2 : ¬G.Adj a c) (h3 : ¬G.Adj a d) (h4 : ¬G.Adj b c) (h5 : ¬G.Adj b d) (h6 : ¬G.Adj c d) :
    ∀ p ∈ ({a, b, c, d} : Set V), ∀ q ∈ ({a, b, c, d} : Set V), ¬G.Adj p q := by
  rintro p (rfl | rfl | rfl | rfl) q (rfl | rfl | rfl | rfl) k <;>
    first | exact k.ne rfl | exact h1 k | exact h2 k | exact h3 k | exact h4 k | exact h5 k | exact h6 k | exact h1 k.symm | exact h2 k.symm | exact h3 k.symm | exact h4 k.symm | exact h5 k.symm | exact h6 k.symm

include Z hW in
/-- `v` is not the axis of an end of the path. -/
theorem Setting.not_end (P : Path x T F D s i j k w₁ w₂ w₃ w₄) : F i ≠ v := fun e => by
  obtain ⟨f1, f2, -, -⟩ := Z.far P
  obtain ⟨p, p0, p1, p2⟩ := exists_perp (x (s i)) (x D)
  have bl : ∀ l, i ≠ l → ¬(orthGraph x).Adj (F i) (s l) := fun l n a => blocker_one Z.ins.sq Z.one (Z.mem l) n a (Z.block l)
  obtain ⟨a, b, d, hb, ha, hb', hd⟩ := Z.ins.hard {F i, w₁, s j, s k} (four_indep (fun a => (P.one.left.2 i).2 a.symm) (bl j P.idx.1) (bl k P.idx.2.1) f1 f2 (Z.one.indep _ (Z.mem j) _ (Z.mem k)))
    p p0 (by
      intro n hn nc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at nc
      rw [real_inner_comm]
      rcases hn with hn | rfl
      · rcases Z.all n hn with rfl | ⟨l, rfl⟩
        · exact p2
        · have : l = i := by
            by_contra n
            have : l = j ∨ l = k := by have := P.idx; omega
            rcases this with rfl | rfl
            exacts [nc.2.2.1 rfl, nc.2.2.2 rfl]
          rw [this]; exact p1
      · exact absurd e.symm nc.1)
  obtain ⟨t, y, z, tT, hb, ht, hy, hz, -⟩ := unhit Z.ins Z.one (i := i) (by simp) hb ha hb' hd
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht hy hz
  rcases Z.only hW P tT hb with ⟨-, m | m, -⟩ | ⟨m, -⟩ | m
  exacts [hy.2.1 m, hz.2.1 m, ht.2.2.1 m, ht.2.2.2 m]

include Z hW in
/-- `v` is not the axis of the middle of the path. -/
theorem Setting.not_middle (P : Path x T F D s i j k w₁ w₂ w₃ w₄) : F j ≠ v := fun e => by
  obtain ⟨-, -, f3, f4⟩ := Z.far P
  obtain ⟨p, p0, p1, p2⟩ := exists_perp (x (s i)) (x (s j))
  have hx := Z.ins.rays
  have b1 := P.one.base; have b2 := P.two.base; have b3 := P.three.base
  have nD : ¬(orthGraph x).Adj (F j) D := fun a =>
    fourth_not_middle (f := x (F i)) (g := x (F j)) (k := x (F k)) (hx.ne_zero w₁) (hx.ne_zero w₂) (hx.ne_zero w₃) (hx.ne_zero (s j)) (hx.ne_zero D) (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _)
      (hx.not_parallel w₁ w₄ P.ne.2.1) b1.2.2.2 b2.2.2.2 b3.2.2.2 b1.1.2 b1.2.1.2 b2.1.2 b2.2.1.2 b3.1.2 b3.2.1.2 (oblique hx Z.one.indep (Z.mem i) (Z.mem j))
      (oblique hx Z.one.indep (Z.mem k) (Z.mem j)) P.end₁.2 P.end₂.2 (Z.one.base i j P.idx.1).2 (Z.one.base i k P.idx.2.1).2 (Z.one.base j k P.idx.2.2).2 (Z.block i).2 (Z.block j).2 (Z.block k).2 a.2
  obtain ⟨a, b, d, hb, ha, hb', hd⟩ := Z.ins.hard {F j, w₂, s k, D} (four_indep (fun a => (P.one.right.2 j).2 a.symm)
      (fun a => blocker_one Z.ins.sq Z.one (Z.mem k) P.idx.2.2 a (Z.block k)) nD f3 f4 (Z.one.indep _ (Z.mem k) _ Z.memD)) p p0 (by
      intro n hn nc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at nc
      rw [real_inner_comm]
      rcases hn with hn | rfl
      · rcases Z.all n hn with rfl | ⟨l, rfl⟩
        · exact absurd rfl nc.2.2.2
        · have : l = i ∨ l = j := by
            by_contra n
            have : l = k := by have := P.idx; omega
            exact nc.2.2.1 (by rw [this])
          rcases this with rfl | rfl
          exacts [p1, p2]
      · exact absurd e.symm nc.1)
  obtain ⟨t, y, z, tT, hb, ht, hy, hz, -⟩ := unhit Z.ins Z.one (i := j) (by simp) hb ha hb' hd
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht hy hz
  rcases Z.only hW P tT hb with ⟨-, -, m | m⟩ | ⟨-, m | m⟩ | m
  exacts [hy.2.1 m, hz.2.1 m, hy.2.1 m, hz.2.1 m, ht.2.2.1 m]

include Z hW in
/-- **No path.** -/
theorem Setting.no_path (ix : i ≠ j ∧ i ≠ k ∧ j ≠ k) (one : Pair x T F (s i) w₁ w₂) (two : Pair x T F (s j) w₂ w₃) (three : Pair x T F (s k) w₃ w₄) (n13 : w₁ ≠ w₃) (n14 : w₁ ≠ w₄) (n24 : w₂ ≠ w₄) : False := by
  have sq := Z.ins.sq
  obtain ⟨c13, c24, c14⟩ := Z.no_chord one two three n13 n24
  have b1 := one.base; have b2 := two.base; have b3 := three.base
  have trip : ∀ l, l = i ∨ l = j ∨ l = k := fun l => by omega
  have e1 : (orthGraph x).Adj D w₁ := Z.third hW one (fun l li a => by
      rcases trip l with rfl | rfl | rfl
      · exact li rfl
      · exact li (Z.inj (apex sq b1.2.2 a.symm b2.1 b1.1 b1.2.1))
      · exact sq w₁ (s l) w₃ w₂ n13 (fun e => one.right.1 (e ▸ Z.mem l)) a b3.1 b2.2.2.symm b1.2.2.symm) (by
      rintro w (rfl | rfl | rfl | rfl) n a
      exacts [a.ne rfl, n rfl, c13 a, c14 a])
  have e2 : (orthGraph x).Adj D w₄ := Z.third hW (z := w₃) ⟨three.mem, Base.swap b3, three.right, three.left⟩ (fun l li a => by
      rcases trip l with rfl | rfl | rfl
      · exact sq w₄ (s l) w₂ w₃ n24.symm (fun e => three.left.1 (e ▸ Z.mem l)) a b1.2.1 b2.2.2 b3.2.2
      · exact li (Z.inj (apex sq b3.2.2 b2.2.1 a.symm b3.1 b3.2.1))
      · exact li rfl) (by
      rintro w (rfl | rfl | rfl | rfl) n a
      exacts [c14 a.symm, c24 a.symm, n rfl, a.ne rfl])
  have P : Path x T F D s i j k w₁ w₂ w₃ w₄ := ⟨ix, one, two, three, e1, e2, n13, n14, n24⟩
  have hW' : Covers x T F fun w => w = w₄ ∨ w = w₃ ∨ w = w₂ ∨ w = w₁ := by
    exact ⟨fun w => (hW.1 w).imp_right (Or.imp_right fun m => by rcases m with m | m | m | m <;> simp [m]), fun w hw => hW.2 w (by rcases hw with m | m | m | m <;> simp [m])⟩
  rcases trip 0 with e | e | e
  · exact Z.not_end hW P (e ▸ Z.zero)
  · exact Z.not_middle hW P (e ▸ Z.zero)
  · exact Z.not_end hW' P.symm (e ▸ Z.zero)

include Z in
/-- **No star.** -/
theorem Setting.no_star {c l₀ l₁ l₂ : V} (hW : Covers x T F fun w => w = c ∨ w = l₀ ∨ w = l₁ ∨ w = l₂) (p₀ : Pair x T F (s 0) l₀ c) (p₁ : Pair x T F (s 1) l₁ c)
    (p₂ : Pair x T F (s 2) l₂ c) (n : l₀ ≠ l₁) : False := by
  have sq := Z.ins.sq
  have b0 := p₀.base; have b1 := p₁.base; have b2 := p₂.base
  have tri : ∀ {i j a b}, Pair x T F (s i) a c → Pair x T F (s j) b c → ¬(orthGraph x).Adj a b := fun {i j a b} p q k =>
    no_tri Z.one p.left.1 q.left.1 p.right.1 ⟨p.left.2, q.left.2, p.right.2⟩ ⟨k, p.base.2.2, q.base.2.2⟩
  have cen : ∀ {i j a b}, Pair x T F (s i) a c → Pair x T F (s j) b c → (orthGraph x).Adj a (s j) → j = i := fun {i j a b} p q k =>
    Z.inj (apex sq p.base.2.2 k.symm q.base.2.1 p.base.1 p.base.2.1)
  have three : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have e0 : (orthGraph x).Adj D l₀ := Z.third hW p₀ (fun j ne a => by
      rcases three j with rfl | rfl | rfl
      exacts [ne rfl, ne (cen p₀ p₁ a), ne (cen p₀ p₂ a)]) (by
      rintro w (rfl | rfl | rfl | rfl) ne a
      exacts [ne rfl, a.ne rfl, tri p₀ p₁ a, tri p₀ p₂ a])
  have e1 : (orthGraph x).Adj D l₁ := Z.third hW p₁ (fun j ne a => by
      rcases three j with rfl | rfl | rfl
      exacts [ne (cen p₁ p₀ a), ne rfl, ne (cen p₁ p₂ a)]) (by
      rintro w (rfl | rfl | rfl | rfl) ne a
      exacts [ne rfl, tri p₁ p₀ a, a.ne rfl, tri p₁ p₂ a])
  exact sq l₀ c l₁ D n (fun e => p₀.right.1 (e ▸ Z.memD)) b0.2.2 b1.2.2.symm e1.symm e0

end

end AnyDeletion
