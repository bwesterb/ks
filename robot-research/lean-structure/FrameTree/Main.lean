import FrameTree.Subtree
import Mathlib.Data.ZMod.Basic

/-!
# At every valuation the denominator distances of frames form a tree (math-model 111)

READ THIS.  `tree`, `dist_rays`, `frame_point`, `frame_dist`, `frame_block`, `four_point`, `chordal`, `integral_at_frame`, `share_one`, `separator`.

`K` is any field with a real valued valuation `v`, with `2 ≠ 0` and a root `I` of `-1` (for instance a subfield of the complex numbers that contains the coordinates).
Rays are given by unit vectors; `v (c) / 2 = v (ip x y)` for the squared cosine `c`.
-/

open Finset
namespace FrameTree
variable {K : Type*} [Field K] {v : K → ℝ}

/-- Three unit vectors at right angles. -/
def IsFrame (F : Fin 3 → Fin 3 → K) : Prop := (∀ i, ip (F i) (F i) = 1) ∧ ∀ i j, i ≠ j → ip (F i) (F j) = 0

/-- Unit vectors with squared inner product one are equal up to sign.  True for real vectors (`genuine_of_real`); over `K` alone it can fail because of isotropic vectors. -/
def Genuine (x y : Fin 3 → K) : Prop := ip x y ^ 2 = 1 → x = y ∨ x = -y

/-- `x` is one of the rays of the frame. -/
def Uses (F : Fin 3 → Fin 3 → K) (x : Fin 3 → K) : Prop := ∃ i, x = F i ∨ x = -F i

theorem genuine_of_real {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (f : R →+* K) {x y : Fin 3 → R} (hx : ip x x = 1) (hy : ip y y = 1) : Genuine (fun i => f (x i)) (fun i => f (y i)) := by
  intro h
  have e : ip (fun i => f (x i)) (fun i => f (y i)) = f (ip x y) := by unfold ip; simp
  rw [e, ← map_pow, ← map_one f] at h
  have h := f.injective h
  unfold ip at *
  have key : ∀ σ : R, σ = 1 ∨ σ = -1 → x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = σ → ∀ i, x i = σ * y i := fun σ s e i => by
    have s2 : σ ^ 2 = 1 := by rcases s with s | s <;> rw [s] <;> norm_num
    have q : (x 0 - σ * y 0) ^ 2 + (x 1 - σ * y 1) ^ 2 + (x 2 - σ * y 2) ^ 2 = 0 := by linear_combination hx + σ ^ 2 * hy - 2 * σ * e - s2
    have a := sq_nonneg (x 0 - σ * y 0); have b := sq_nonneg (x 1 - σ * y 1); have c := sq_nonneg (x 2 - σ * y 2)
    have a' : (x 0 - σ * y 0) ^ 2 = 0 := by linarith
    have b' : (x 1 - σ * y 1) ^ 2 = 0 := by linarith
    have c' : (x 2 - σ * y 2) ^ 2 = 0 := by linarith
    fin_cases i
    exacts [sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 a'), sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 b'), sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 c')]
  rcases (show (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 1 ∨ x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = -1) by rcases mul_eq_zero.1 (show (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 - 1) * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + 1) = 0 by linear_combination h) with q | q; exacts [Or.inl (by linear_combination q), Or.inr (by linear_combination q)]) with s | s
  · left; ext i; have := key 1 (Or.inl rfl) s i; change f (x i) = f (y i); rw [this, one_mul]
  · right; ext i; have := key (-1) (Or.inr rfl) s i; simp only [Pi.neg_apply]; rw [this]; simp

/-- **The distance (2) of two frames, from the nine squared cosines only.** -/
noncomputable def D (v : K → ℝ) (F G : Fin 3 → Fin 3 → K) : ℝ := (univ : Finset (Fin 3 × Fin 3)).sup' univ_nonempty fun p => gap v (ip (F p.1) (G p.2))

section
variable (hv : IsVal v)
include hv

/-- **The space of points is a tree**: a metric with the four-point property in which any two points are joined by a path. -/
theorem tree : (∀ p q : Pt v, 0 ≤ d p q ∧ d p q = d q p) ∧ (∀ p : Pt v, d p p = 0) ∧ (∀ p q r : Pt v, d p r ≤ d p q + d q r) ∧
    (∀ p q r t : Pt v, d p q + d r t ≤ max (d p r + d q t) (d p t + d q r)) ∧ ∀ (p q : Pt v) (α : ℝ), 0 ≤ α → α ≤ d p q → ∃ w, d p w = α ∧ d w q = d p q - α :=
  ⟨fun p q => ⟨d_nonneg p q, d_comm hv p q⟩, d_self, d_tri hv, d_four hv, fun p q _ => geodesic hv p q⟩

variable (two : (2 : K) ≠ 0) {I : K} (hI : I ^ 2 = -1)
include two hI

/-- Helly: three subtrees that meet pairwise have a common point. -/
theorem helly {x y z : Fin 3 → K} (hx : ip x x = 1) (hy : ip y y = 1) (hz : ip z z = 1) {p q r : Pt v} (p1 : p ∈ S v I x) (p2 : p ∈ S v I y) (q1 : q ∈ S v I x) (q2 : q ∈ S v I z) (r1 : r ∈ S v I y) (r2 : r ∈ S v I z) :
    ∃ w, w ∈ S v I x ∧ w ∈ S v I y ∧ w ∈ S v I z ∧ d p w + d w q = d p q := by
  obtain ⟨w, a, b, c⟩ := median hv p q r
  exact ⟨w, S_convex hv two hI hx p1 q1 a, S_convex hv two hI hy p2 r1 b, S_convex hv two hI hz q2 r2 c, a⟩

/-- **Frames are points.** -/
theorem frame_point {F : Fin 3 → Fin 3 → K} (hF : IsFrame F) : ∃ t : Pt v, (∀ i, t ∈ S v I (F i)) ∧ ∀ i j, i ≠ j → ∀ p, p ∈ S v I (F i) → p ∈ S v I (F j) → d p t = 0 := by
  obtain ⟨⟨p, p1, p2⟩, -⟩ := perp_one hv two hI (hF.1 0) (hF.1 1) (hF.2 0 1 (by decide))
  obtain ⟨⟨q, q1, q2⟩, -⟩ := perp_one hv two hI (hF.1 0) (hF.1 2) (hF.2 0 2 (by decide))
  obtain ⟨⟨r, r1, r2⟩, -⟩ := perp_one hv two hI (hF.1 1) (hF.1 2) (hF.2 1 2 (by decide))
  obtain ⟨t, t0, t1, t2, -⟩ := helly hv two hI (hF.1 0) (hF.1 1) (hF.1 2) p1 p2 q1 q2 r1 r2
  have T : ∀ i, t ∈ S v I (F i) := fun i => by fin_cases i; exacts [t0, t1, t2]
  exact ⟨t, T, fun i j ne p p1 p2 => (perp_one hv two hI (hF.1 i) (hF.1 j) (hF.2 i j ne)).2 p t p1 p2 (T i) (T j)⟩

/-- The point of a frame. -/
def At (I : K) (F : Fin 3 → Fin 3 → K) (t : Pt v) : Prop := ∀ i, t ∈ S v I (F i)

/-- A subtree that contains the point `t` contains every point at distance zero. -/
theorem S_zero {x : Fin 3 → K} (hx : ip x x = 1) {p q : Pt v} (hp : p ∈ S v I x) (h : d p q = 0) : q ∈ S v I x := by
  obtain ⟨a, b, e⟩ := exists_ends hv two hI hx
  rw [mem_S hv two hI hx e] at *
  have := dl_lip hv a b p q; linarith

/-- Two perpendicular subtrees have only the point of the frame in common. -/
theorem at_one {F : Fin 3 → Fin 3 → K} (hF : IsFrame F) {t : Pt v} (T : At I F t) {i j : Fin 3} (ne : i ≠ j) {p : Pt v} (p1 : p ∈ S v I (F i)) (p2 : p ∈ S v I (F j)) : d p t = 0 :=
  (perp_one hv two hI (hF.1 i) (hF.1 j) (hF.2 i j ne)).2 p t p1 p2 (T i) (T j)

/-- A ray is *along* the path from `t` to `u` if its subtree contains a later point of it. -/
def Along (I : K) (x : Fin 3 → K) (t u : Pt v) : Prop := ∃ z ∈ S v I x, 0 < d t z ∧ d t z + d z u = d t u

omit two hI in
/-- Two points on a path, in order. -/
theorem ordered {t u z z' : Pt v} (b : d t z + d z u = d t u) (b' : d t z' + d z' u = d t u) (le : d t z ≤ d t z') : d t z + d z z' = d t z' ∧ d z z' + d z' u = d z u := by
  have f := d_four hv z z' t u
  have : d t z + d z z' = d t z' := by
    refine le_antisymm ?_ (d_tri hv _ _ _)
    rw [d_comm hv z t, d_comm hv z' t] at f
    rcases le_max_iff.1 f with f | f <;> linarith
  exact ⟨this, by linarith⟩

/-- At most one ray of a frame is along a given path. -/
theorem along_one {F : Fin 3 → Fin 3 → K} (hF : IsFrame F) {t u : Pt v} (T : At I F t) {i j : Fin 3} (h : Along I (F i) t u) (k : Along I (F j) t u) : i = j := by
  by_contra ne
  have key : ∀ {i j : Fin 3}, i ≠ j → ∀ {z z' : Pt v}, z ∈ S v I (F i) → z' ∈ S v I (F j) → 0 < d t z → d t z + d z u = d t u → d t z' + d z' u = d t u → d t z ≤ d t z' → False := by
    intro i j ne z z' h1 h2 pos b b' le
    have := (ordered hv b b' le).1
    have := at_one hv two hI hF T ne h1 (S_convex hv two hI (hF.1 j) (T j) h2 this)
    rw [d_comm hv] at this; linarith
  obtain ⟨z, h1, h2, h3⟩ := h; obtain ⟨z', k1, k2, k3⟩ := k
  rcases le_total (d t z) (d t z') with le | le
  · exact key ne h1 k1 h2 h3 k3 le
  · exact key (Ne.symm ne) k1 h1 k2 k3 h3 le

/-- If neither ray is along the path, their subtrees are as far apart as the two points. -/
theorem far {x y : Fin 3 → K} (hx : ip x x = 1) (hy : ip y y = 1) {t u p q : Pt v} (tx : t ∈ S v I x) (uy : u ∈ S v I y) (n1 : ¬ Along I x t u) (n2 : ¬ Along I y u t) (hp : p ∈ S v I x) (hq : q ∈ S v I y) : d t u ≤ d p q := by
  obtain ⟨z, z1, z2, z3⟩ := median hv t u p
  obtain ⟨w, w1, w2, w3⟩ := median hv u t q
  have a : d t z = 0 := by
    by_contra n; exact n1 ⟨z, S_convex hv two hI hx tx hp z2, lt_of_le_of_ne (d_nonneg _ _) (Ne.symm n), z1⟩
  have b : d u w = 0 := by
    by_contra n; exact n2 ⟨w, S_convex hv two hI hy uy hq w2, lt_of_le_of_ne (d_nonneg _ _) (Ne.symm n), w1⟩
  have f := d_four hv p u q t
  have c1 := d_comm hv z u; have c2 := d_comm hv w t
  rw [d_comm hv p u, d_comm hv q t, d_comm hv p t, d_comm hv u t] at f
  have := d_nonneg p q; have := d_nonneg t p; have := d_nonneg u q; have := d_nonneg t u
  rw [d_comm hv u t] at w1
  rcases le_max_iff.1 f with f | f <;> linarith

theorem gap_le {x y : Fin 3 → K} (hx : ip x x = 1) (hy : ip y y = 1) {p q : Pt v} (hp : p ∈ S v I x) (hq : q ∈ S v I y) : gap v (ip x y) ≤ d p q := by
  by_cases ne : ip x y ^ 2 = 1
  · have : gap v (ip x y) = 0 := by
      have z : ip x y ≠ 0 := fun z => by rw [z] at ne; norm_num at ne
      have := hv.sq z; rw [ne, hv.one] at this
      exact gap_eq_zero.2 (Or.inr (by linarith))
    rw [this]; exact d_nonneg _ _
  · exact (dist_rays hv two hI hx hy ne).2 p hp q hq

/-- **(2), with the block**: no slot pair is farther apart than the two frame points, and two slots of each frame form a block in which all four pairs have exactly this distance. -/
theorem frame_block {F G : Fin 3 → Fin 3 → K} (hF : IsFrame F) (hG : IsFrame G) (r : ∀ i j, Genuine (F i) (G j)) {t u : Pt v} (T : At I F t) (U : At I G u) :
    (∀ i j, gap v (ip (F i) (G j)) ≤ d t u) ∧ ∃ i₀ j₀, ∀ i j, i ≠ i₀ → j ≠ j₀ → gap v (ip (F i) (G j)) = d t u := by
  refine ⟨fun i j => gap_le hv two hI (hF.1 i) (hG.1 j) (T i) (U j), ?_⟩
  have pick : ∀ {F : Fin 3 → Fin 3 → K}, IsFrame F → ∀ {t u : Pt v}, At I F t → ∃ i₀, ∀ i, i ≠ i₀ → ¬ Along I (F i) t u := fun {F} hF {t u} T => by
    by_cases h : ∃ i, Along I (F i) t u
    · obtain ⟨i₀, h⟩ := h; exact ⟨i₀, fun i ne k => ne (along_one hv two hI hF T k h)⟩
    · exact ⟨0, fun i _ k => h ⟨i, k⟩⟩
  obtain ⟨i₀, h⟩ := pick hF (u := u) T; obtain ⟨j₀, k⟩ := pick hG (u := t) U
  refine ⟨i₀, j₀, fun i j hi hj => le_antisymm (gap_le hv two hI (hF.1 i) (hG.1 j) (T i) (U j)) ?_⟩
  by_cases ne : ip (F i) (G j) ^ 2 = 1
  · -- the same ray in both frames
    have e : S v I (G j) = S v I (F i) := by rcases r i j ne with e | e; exacts [by rw [e], by rw [e, S_neg hv]]
    have := far hv two hI (hF.1 i) (hG.1 j) (T i) (U j) (h i hi) (k j hj) (T i) (by rw [e]; exact T i)
    rw [d_self] at this; exact this.trans (gap_nonneg _)
  · obtain ⟨⟨p, p1, q, q1, e⟩, -⟩ := dist_rays hv two hI (hF.1 i) (hG.1 j) ne
    rw [← e]; exact far hv two hI (hF.1 i) (hG.1 j) (T i) (U j) (h i hi) (k j hj) p1 q1

/-- **(2)**: the distance of two frame points is the maximum over the nine pairs. -/
theorem frame_dist {F G : Fin 3 → Fin 3 → K} (hF : IsFrame F) (hG : IsFrame G) (r : ∀ i j, Genuine (F i) (G j)) {t u : Pt v} (T : At I F t) (U : At I G u) : d t u = D v F G := by
  obtain ⟨a, i₀, j₀, b⟩ := frame_block hv two hI hF hG r T U
  refine le_antisymm ?_ (sup'_le _ _ fun p _ => a p.1 p.2)
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ≠ i₀ := exists_ne i₀
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ j₀ := exists_ne j₀
  rw [← b i j hi hj]; exact le_sup' (fun p : Fin 3 × Fin 3 => gap v (ip (F p.1) (G p.2))) (mem_univ (i, j))

/-- **The tree four-point property** of the distance of frames: of the three sums the two largest agree (each is at most the maximum of the other two, for every order of the four frames). -/
theorem four_point {F : Fin 4 → Fin 3 → Fin 3 → K} (hF : ∀ k, IsFrame (F k)) (r : ∀ k l i j, Genuine (F k i) (F l j)) (k l m n : Fin 4) :
    D v (F k) (F l) + D v (F m) (F n) ≤ max (D v (F k) (F m) + D v (F l) (F n)) (D v (F k) (F n) + D v (F l) (F m)) := by
  choose t T _ using fun k => frame_point hv two hI (hF k)
  have e : ∀ k l, D v (F k) (F l) = d (t k) (t l) := fun k l => (frame_dist hv two hI (hF k) (hF l) (r k l) (T k) (T l)).symm
  simp only [e]; exact d_four hv _ _ _ _

theorem uses_mem {F : Fin 3 → Fin 3 → K} {t : Pt v} (T : At I F t) {x : Fin 3 → K} (h : Uses F x) : t ∈ S v I x := by
  obtain ⟨i, e | e⟩ := h
  · rw [e]; exact T i
  · rw [e, S_neg hv]; exact T i

/-- **Integral coordinates in a frame**: exactly the rays whose subtree contains the point of the frame. -/
theorem integral_at_frame {F : Fin 3 → Fin 3 → K} (hF : IsFrame F) {t : Pt v} (T : At I F t) {x : Fin 3 → K} (hx : ip x x = 1) (r : ∀ i, Genuine x (F i)) :
    t ∈ S v I x ↔ ∀ i, Ge v 0 (ip x (F i)) := by
  constructor
  · intro h i
    have := gap_le hv two hI hx (hF.1 i) h (T i)
    rw [d_self] at this; exact gap_eq_zero.1 (le_antisymm this (gap_nonneg _))
  · intro h
    by_cases same : ∃ i, ip x (F i) ^ 2 = 1
    · obtain ⟨i, e⟩ := same; exact uses_mem hv two hI T ⟨i, r i e⟩
    have same := not_exists.1 same
    have meetup : ∀ i, ∃ p, p ∈ S v I x ∧ p ∈ S v I (F i) := fun i => by
      obtain ⟨⟨p, p1, q, q1, e⟩, -⟩ := dist_rays hv two hI hx (hF.1 i) (same i)
      rw [gap_eq_zero.2 (h i)] at e
      exact ⟨p, p1, S_zero hv two hI (hF.1 i) q1 (by rw [d_comm hv, e])⟩
    obtain ⟨p, p1, p2⟩ := meetup 0; obtain ⟨q, q1, q2⟩ := meetup 1
    obtain ⟨w, w0, w1, w2, -⟩ := helly hv two hI hx (hF.1 0) (hF.1 1) p1 p2 q1 q2 (T 0) (T 1)
    exact S_zero hv two hI hx w0 (at_one hv two hI hF T (by decide) w1 w2)

/-- Two frames that share two rays have the same point. -/
theorem share_one {F G : Fin 3 → Fin 3 → K} (hF : IsFrame F) (hG : IsFrame G) (r : ∀ i j, Genuine (F i) (G j)) {x y : Fin 3 → K} (o : ip x y = 0) (x1 : Uses F x) (x2 : Uses G x) (y1 : Uses F y) (y2 : Uses G y) : D v F G = 0 := by
  obtain ⟨t, T, -⟩ := frame_point hv two hI hF; obtain ⟨u, U, -⟩ := frame_point hv two hI hG
  rw [← frame_dist hv two hI hF hG r T U]
  have unit : ∀ {z}, Uses F z → ip z z = 1 := fun {z} ⟨i, e⟩ => by
    have := hF.1 i; rcases e with e | e <;> rw [e]
    · exact this
    · unfold ip at *; simp only [Pi.neg_apply]; linear_combination this
  exact (perp_one hv two hI (unit x1) (unit y1) o).2 t u (uses_mem hv two hI T x1) (uses_mem hv two hI T y1) (uses_mem hv two hI U x2) (uses_mem hv two hI U y2)

/-- **The separator condition (3)**, without the tree: the frames `F, F'` lie on one side and `G, G'` on the other side of a cut of length `L > 0`.  Two different rays `x` (in `F` and `G`) and `y` (in `F'` and `G'`)
are not perpendicular, and `v (1 - c) ≥ L + min L (v 2)`. -/
theorem separator {F F' G G' : Fin 3 → Fin 3 → K} (hF : IsFrame F) (hF' : IsFrame F') (hG : IsFrame G) (hG' : IsFrame G')
    (r1 : ∀ i j, Genuine (F i) (G j)) (r2 : ∀ i j, Genuine (F' i) (G' j)) (r3 : ∀ i j, Genuine (F i) (F' j)) (r4 : ∀ i j, Genuine (G i) (G' j))
    {L : ℝ} (L0 : 0 < L) (cut : D v F F' + D v G G' + 2 * L ≤ D v F G + D v F' G') {x y : Fin 3 → K} (hx : ip x x = 1) (hy : ip y y = 1) (ne : ip x y ^ 2 ≠ 1)
    (x1 : Uses F x) (x2 : Uses G x) (y1 : Uses F' y) (y2 : Uses G' y) : ip x y ≠ 0 ∧ L + min L (v 2) ≤ v (1 - ip x y ^ 2) := by
  obtain ⟨a, A, -⟩ := frame_point hv two hI hF; obtain ⟨a', A', -⟩ := frame_point hv two hI hF'
  obtain ⟨b, B, -⟩ := frame_point hv two hI hG; obtain ⟨b', B', -⟩ := frame_point hv two hI hG'
  rw [← frame_dist hv two hI hF hF' r3 A A', ← frame_dist hv two hI hG hG' r4 B B', ← frame_dist hv two hI hF hG r1 A B, ← frame_dist hv two hI hF' hG' r2 A' B'] at cut
  have f1 := d_four hv a b a' b'; have f2 := d_four hv a b' a' b
  rw [d_comm hv b a'] at f1; rw [d_comm hv b' b] at f2; rw [d_comm hv b' a'] at f2
  have eq : d a b' + d a' b = d a b + d a' b' := by
    have f1 : d a b + d a' b' ≤ d a b' + d a' b := by rcases le_max_iff.1 f1 with f | f <;> [linarith; linarith [d_comm hv b a']]
    refine le_antisymm ?_ f1
    rcases le_max_iff.1 f2 with f | f
    · linarith
    · linarith
  obtain ⟨z, z1, z2, z3⟩ := median hv a a' b
  obtain ⟨w, w1, w2, w3⟩ := median hv b b' a
  have c1 := d_comm hv z a'; have c2 := d_comm hv w b'; have c3 := d_comm hv b a; have c4 := d_comm hv b' a; have c5 := d_comm hv w a; have c6 := d_comm hv w b; have c7 := d_comm hv z b
  have g1 := d_four hv z b' a a'; have g2 := d_four hv w a' b b'
  rw [d_comm hv z a, c1, d_comm hv b' a', c4] at g1
  rw [c6, c2, d_comm hv a' b] at g2
  have t1 := d_tri hv a' z b'; have t2 := d_tri hv a' w b'
  have bz : d a' z + d z b' = d a' b' := by
    refine le_antisymm ?_ t1
    rcases le_max_iff.1 g1 with f | f <;> linarith
  have bw : d a' w + d w b' = d a' b' := by
    refine le_antisymm ?_ t2
    have := d_comm hv w a'; have := d_comm hv b a'
    rcases le_max_iff.1 g2 with f | f <;> linarith
  have long : L ≤ d z w := by
    have s1 := d_tri hv a z w; have s2 := d_tri hv a w b
    linarith
  have zx := S_convex hv two hI hx (uses_mem hv two hI A x1) (uses_mem hv two hI B x2) z2
  have wx := S_convex hv two hI hx (uses_mem hv two hI A x1) (uses_mem hv two hI B x2) (w := w) (by linarith)
  have zy := S_convex hv two hI hy (uses_mem hv two hI A' y1) (uses_mem hv two hI B' y2) bz
  have wy := S_convex hv two hI hy (uses_mem hv two hI A' y1) (uses_mem hv two hI B' y2) bw
  have O := overlap_rays hv two hI hx hy ne zx zy wx wy
  have t := two_nonneg hv two
  have O' : L + min L (v 2) ≤ v (1 - ip x y ^ 2) := by
    rcases min_le_iff.1 O with O | O
    · have := min_le_left L (v 2); linarith
    · have := min_le_right L (v 2); linarith
  refine ⟨fun o => ?_, O'⟩
  rw [o, show (1 : K) - 0 ^ 2 = 1 by ring, hv.one] at O'
  have := le_min L0.le t; linarith

/-- The point of a subtree nearest to `o`; every path from `o` into the subtree passes it. -/
theorem gate {x : Fin 3 → K} (hx : ip x x = 1) (o : Pt v) : ∃ r ∈ S v I x, ∀ q ∈ S v I x, d o r + d r q = d o q := by
  obtain ⟨a, b, h⟩ := exists_ends hv two hI hx
  have ab := ends_ne two h
  have t := two_nonneg hv two
  by_cases le : dl a b o ≤ v 2 / 2
  · exact ⟨o, (mem_S hv two hI hx h).2 le, fun q _ => by rw [d_self, zero_add]⟩
  have le := not_le.1 le
  obtain ⟨p, p1, p2⟩ := dl_proj hv ab o
  obtain ⟨r, r1, r2⟩ := geodesic hv o p (α := dl a b o - v 2 / 2) (by linarith) (by linarith)
  have rS : r ∈ S v I x := (mem_S hv two hI hx h).2 (by have := dl_lip hv a b p r; rw [d_comm hv p r] at this; linarith)
  refine ⟨r, rS, fun q qS => ?_⟩
  obtain ⟨w, w1, w2, w3⟩ := median hv o r q
  have wS := (mem_S hv two hI hx h).1 (S_convex hv two hI hx rS qS w3)
  have l := dl_lip hv a b w o; rw [d_comm hv w o] at l
  have := d_nonneg w r; have := d_comm hv r w; linarith

/-- **Chordality**: a cycle of at least four rays with integral consecutive squared cosines has an integral diagonal (between the two neighbours of some ray). -/
theorem chordal {n : ℕ} (hn : 4 ≤ n) (x : ZMod n → Fin 3 → K) (hx : ∀ i, ip (x i) (x i) = 1) (ne : ∀ i, ip (x i) (x (i + 1)) ^ 2 ≠ 1) (int : ∀ i, Ge v 0 (ip (x i) (x (i + 1)))) :
    ∃ i, i - 1 ≠ i + 1 ∧ i - 1 + 1 ≠ i + 1 ∧ i + 1 + 1 ≠ i - 1 ∧ Ge v 0 (ip (x (i - 1)) (x (i + 1))) := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨a, -, -⟩ := exists_ends hv two hI (hx 0)
  let o : Pt v := ⟨a, 0, le_rfl⟩
  choose r r1 r2 using fun i => gate hv two hI (hx i) o
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => d o (r i)
  have common : ∀ i, ∃ q, q ∈ S v I (x i) ∧ q ∈ S v I (x (i + 1)) := fun i => by
    obtain ⟨⟨p, p1, q, q1, e⟩, -⟩ := dist_rays hv two hI (hx i) (hx (i + 1)) (ne i)
    rw [gap_eq_zero.2 (int i)] at e
    exact ⟨p, p1, S_zero hv two hI (hx (i + 1)) q1 (by rw [d_comm hv, e])⟩
  have top : ∀ j q, q ∈ S v I (x i) → q ∈ S v I (x j) → r i ∈ S v I (x j) := fun j q q1 q2 =>
    S_convex hv two hI (hx j) (r1 j) q2 (ordered hv (r2 j q q2) (r2 i q q1) (hi j)).2
  have small : ∀ k : ℕ, 0 < k → k < n → ((k : ℕ) : ZMod n) ≠ 0 := fun k k0 kn z => by
    have := Nat.le_of_dvd k0 ((ZMod.natCast_eq_zero_iff k n).1 z); omega
  refine ⟨i, fun e => small 2 (by omega) (by omega) ?_, fun e => small 1 (by omega) (by omega) ?_, fun e => small 3 (by omega) (by omega) ?_, ?_⟩
  · push_cast; linear_combination -e
  · push_cast; linear_combination -e
  · push_cast; linear_combination e
  · obtain ⟨q, q1, q2⟩ := common i
    obtain ⟨p, p1, p2⟩ := common (i - 1)
    rw [sub_add_cancel] at p2
    have := gap_le hv two hI (hx (i - 1)) (hx (i + 1)) (top _ p p2 p1) (top _ q q1 q2)
    rw [d_self] at this; exact gap_eq_zero.1 (le_antisymm this (gap_nonneg _))
end
end FrameTree
