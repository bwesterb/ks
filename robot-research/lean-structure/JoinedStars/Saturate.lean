import JoinedStars.Charge
import JoinedStars.Heights

/-!
# Loose bases that saturate a star (math-model 023b)

`SatB x T l l' o`: the loose base `o` has an extra pair with each of the three pairs of mates of `v`.
`hgt x v n i`: the squared height over `v` of the ray `n i` of a numbered base.  `jo o o'`: number of extra pairs between two bases.
-/

open scoped InnerProductSpace

namespace JoinedStars

open Classical TriangleRules
open NoFourfold StarBases
open TwoStarsOut (Par ON half turn half_inner half_half half_smul)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

lemma _root_.TwoStarsOut.Par.symm {a b : E} (h : Par a b) : Par b a := by
  obtain ⟨r, r0, rfl⟩ := h
  exact ⟨r⁻¹, inv_ne_zero r0, by rw [smul_smul, inv_mul_cancel₀ r0, one_smul]⟩

lemma _root_.TwoStarsOut.Par.trans {a b c : E} (h : Par a b) (k : Par b c) : Par a c := by
  obtain ⟨r, r0, rfl⟩ := h
  obtain ⟨s, s0, rfl⟩ := k
  exact ⟨r * s, mul_ne_zero r0 s0, by rw [smul_smul]⟩

lemma _root_.TwoStarsOut.Par.half {a b : E} (h : Par a b) (v : E) : Par (half v a) (half v b) := by
  obtain ⟨r, r0, rfl⟩ := h
  exact ⟨r, r0, half_smul _ _ _⟩

lemma un_ray {p : V} (h : x p ≠ 0) (z : E) : ⟪un (x p), z⟫_ℝ = 0 ↔ ⟪x p, z⟫_ℝ = 0 := by
  unfold un; rw [inner_smul_left]
  have : ‖x p‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 h)
  simp [h]

lemma un_ray' {p : V} (h : x p ≠ 0) (z : E) : ⟪z, un (x p)⟫_ℝ = 0 ↔ ⟪z, x p⟫_ℝ = 0 := by
  rw [real_inner_comm, un_ray h, real_inner_comm]

lemma par_eq (hx : BowTies.IsRays x) {a b : V} (h : Par (un (x a)) (un (x b))) : a = b := by
  by_contra hne
  obtain ⟨r, -, hr⟩ := h
  unfold un at hr
  refine hx.not_parallel b a (Ne.symm hne) (‖x a‖ * (r * ‖x b‖⁻¹)) ?_
  have := congrArg (fun z => ‖x a‖ • z) hr
  simp only [smul_smul] at this
  rwa [mul_inv_cancel₀ (norm_ne_zero_iff.2 (hx.ne_zero _)), one_smul] at this

/-- `o` has an extra pair with each pair of mates of the star. -/
def SatB (x : V → E) (T : Finset (Finset V)) (l l' : Fin 3 → V) (o : Finset V) : Prop :=
  ∀ i, ed x T (l i) o + ed x T (l' i) o = 1

/-- A numbering of a saturating base: the ray number `i` meets the pair number `i`. -/
structure Num (x : V → E) (T : Finset (Finset V)) (l l' : Fin 3 → V) (o : Finset V) (n : Fin 3 → V) : Prop where
  mem : ∀ i, n i ∈ o
  all : ∀ z ∈ o, ∃ i, z = n i
  inj : Function.Injective n
  ext : ∀ i, Extra (orthGraph x) T (n i) (l i) ∨ Extra (orthGraph x) T (n i) (l' i)

/-- The squared height of the ray number `i` over `v`. -/
noncomputable def hgt (x : V → E) (v : V) (n : Fin 3 → V) (i : Fin 3) : ℝ := ⟪un (x v), un (x (n i))⟫_ℝ ^ 2

/-- The number of extra pairs between two bases. -/
noncomputable def jo (x : V → E) (T : Finset (Finset V)) (o o' : Finset V) : ℕ := e (orthGraph x) T o o'

lemma jo_comm (o o' : Finset V) : jo x T o o' = jo x T o' o := e_comm _ _

lemma jo_pos {o o' : Finset V} : 1 ≤ jo x T o o' ↔ ∃ a ∈ o, ∃ b ∈ o', Extra (orthGraph x) T a b := by
  unfold jo; rw [e_eq_sum]
  constructor
  · intro h
    by_contra hno
    push Not at hno
    have : ∑ a ∈ o, ed x T a o' = 0 := Finset.sum_eq_zero fun a ha => by
      by_contra h0
      obtain ⟨b, hb, hab⟩ := ed_pos.1 (Nat.one_le_iff_ne_zero.2 h0)
      exact hno a ha b hb hab
    omega
  · rintro ⟨a, ha, b, hb, hab⟩
    exact (ed_pos.2 ⟨b, hb, hab⟩).trans (Finset.single_le_sum (f := fun a => ed x T a o')
      (fun _ _ => Nat.zero_le _) ha)

namespace Conf
variable {v w y : V} {l l' m m' : Fin 3 → V} (h : Conf x T v w y l l' m m')
include h

lemma star : Star (un (x v)) (fun i => x (l i)) (fun i => x (l' i)) := by
  have nz := h.rays.ne_zero
  exact ⟨by rw [real_inner_self_eq_norm_sq, norm_un (nz v)]; norm_num, fun i => nz _, fun i => nz _,
    fun i => (un_ray (nz v) _).2 (h.adj₁ i).2, fun i => (un_ray (nz v) _).2 (h.adj₂ i).2,
    fun i => (h.adj₃ i).2⟩

/-- A saturating base can be numbered. -/
lemma num {o : Finset V} (ho : o ∈ loose T v w) (hs : SatB x T l l' o) : ∃ n, Num x T l l' o n := by
  obtain ⟨hoT, vo, -⟩ := mem_loose.1 ho
  have H : ∀ i, ∃ b ∈ o, Extra (orthGraph x) T b (l i) ∨ Extra (orthGraph x) T b (l' i) := by
    intro i
    have := hs i
    rcases Nat.eq_zero_or_pos (ed x T (l i) o) with h0 | h0
    · obtain ⟨b, hb, hh⟩ := ed_pos.1 (show 1 ≤ ed x T (l' i) o by omega)
      exact ⟨b, hb, Or.inr hh.symm⟩
    · obtain ⟨b, hb, hh⟩ := ed_pos.1 h0
      exact ⟨b, hb, Or.inl hh.symm⟩
  choose n hn hx using H
  have leaf : ∀ i, ∃ a, (a = l i ∨ a = l' i) ∧ (orthGraph x).Adj (n i) a := fun i => by
    rcases hx i with k | k
    exacts [⟨_, Or.inl rfl, k.1⟩, ⟨_, Or.inr rfl, k.1⟩]
  have inj : Function.Injective n := by
    intro i j hij
    obtain ⟨a, ha, ka⟩ := leaf i
    obtain ⟨b, hb, kb⟩ := leaf j
    rw [← hij] at kb
    have va : (orthGraph x).Adj v a := by rcases ha with rfl | rfl; exacts [h.adj₁ i, h.adj₂ i]
    have vb : (orthGraph x).Adj v b := by rcases hb with rfl | rfl; exacts [h.adj₁ j, h.adj₂ j]
    rcases h.ns v a (n i) b va ka.symm kb vb.symm with k | k
    · exact absurd (k ▸ hn i) vo
    · subst k
      exact h.sv.inj i j (two_common h.ns h.base (h.sv.mem i) (h.sv.mem j) va.ne (by simp)
        (by rcases ha with rfl | rfl <;> simp) (by simp) (by rcases hb with hb | hb <;> simp [← hb]))
  refine ⟨n, hn, fun z hz => ?_, inj, hx⟩
  have : Finset.univ.image n = o := Finset.eq_of_subset_of_card_le
    (fun z hz => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz; exact hn i)
    (by rw [Finset.card_image_of_injective _ inj, (h.base o hoT).card_eq]; simp)
  rw [← this] at hz
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
  exact ⟨i, rfl⟩

lemma num_sat {o : Finset V} (ho : o ∈ loose T v w) (hs : SatB x T l l' o) {n : Fin 3 → V}
    (hn : Num x T l l' o n) : Sat (un (x v)) (fun i => x (l i)) (fun i => x (l' i)) fun i => un (x (n i)) := by
  have nz := h.rays.ne_zero
  obtain ⟨hoT, vo, -⟩ := mem_loose.1 ho
  refine ⟨fun i j => ?_, fun i h0 => ?_, fun i => ?_⟩
  · split_ifs with hij
    · rw [hij, real_inner_self_eq_norm_sq, norm_un (nz _)]; norm_num
    · exact inner_un ((h.base o hoT).isClique (hn.mem i) (hn.mem j) fun k => hij (hn.inj k)).2
  · rw [un_ray (nz _), un_ray' (nz _)] at h0
    have : 1 ≤ ed x T v o := ed_pos.2 ⟨n i, hn.mem i, ⟨fun k => vo (k ▸ hn.mem i), h0⟩, fun t ht vt hit => by
      obtain ⟨j, rfl⟩ := h.sv.all t ht vt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hit
      rcases hit with k | k
      · exact vo (k ▸ hn.mem i)
      · exact h.not_leaf k ho (hn.mem i)⟩
    have r := h.rule i ho
    have := hs i
    omega
  · rcases hn.ext i with k | k
    · exact Or.inl ((un_ray (nz _) _).2 k.1.2)
    · exact Or.inr ((un_ray (nz _) _).2 k.1.2)

/-- Which mate in the common base the ray number 0 meets. -/
lemma cls {o : Finset V} (hs : SatB x T l l' o) {n : Fin 3 → V} (hn : Num x T l l' o n) :
    (1 ≤ ed x T y o → Extra (orthGraph x) T (n 0) y) ∧ (1 ≤ ed x T w o → Extra (orthGraph x) T (n 0) w) := by
  have s := hs 0
  have k := hn.ext 0
  rw [h.l0, h.l0'] at s k
  constructor
  · intro h1
    refine k.resolve_left fun hh => ?_
    have := ed_pos.2 ⟨n 0, hn.mem 0, hh.symm⟩; omega
  · intro h1
    refine k.resolve_right fun hh => ?_
    have := ed_pos.2 ⟨n 0, hn.mem 0, hh.symm⟩; omega

/-- The two saturating bases meet the same mate in the common base. -/
def SameC (x : V → E) (T : Finset (Finset V)) (w y : V) (o o' : Finset V) : Prop :=
  (1 ≤ ed x T y o ∧ 1 ≤ ed x T y o') ∨ (1 ≤ ed x T w o ∧ 1 ≤ ed x T w o')

lemma opp {o o' : Finset V} (ho : o ∈ loose T v w) (ho' : o' ∈ loose T v w) (hne : o ≠ o')
    (hs : SatB x T l l' o) (hs' : SatB x T l l' o') (hc : SameC x T w y o o') {n n' : Fin 3 → V}
    (hn : Num x T l l' o n) (hn' : Num x T l l' o' n') (i : Fin 3) :
    Par (un (x (n' i))) (half (un (x v)) (un (x (n i)))) := by
  have nz := h.rays.ne_zero
  have p := h.star.pair 0
  simp only [h.l0, h.l0'] at p
  have key : (∀ i, Par (un (x (n' i))) (un (x (n i)))) ∨
      ∀ i, Par (un (x (n' i))) (half (un (x v)) (un (x (n i)))) := by
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact same h.star (h.num_sat ho hs hn) (h.num_sat ho' hs' hn') p.symm
        ((un_ray (nz _) _).2 ((h.cls hs hn).1 h1).1.2) ((un_ray (nz _) _).2 ((h.cls hs' hn').1 h2).1.2)
    · exact same h.star (h.num_sat ho hs hn) (h.num_sat ho' hs' hn') p
        ((un_ray (nz _) _).2 ((h.cls hs hn).2 h1).1.2) ((un_ray (nz _) _).2 ((h.cls hs' hn').2 h2).1.2)
  refine key.resolve_left (fun k => ?_) i
  have := par_eq h.rays (k 0)
  exact Finset.disjoint_left.1 (h.loose_ne ho ho' hne) (hn.mem 0) (this ▸ hn'.mem 0)

/-- **At most two** saturating bases meet the same mate. -/
lemma two_same {A : Finset (Finset V)} (hA : ∀ o ∈ A, o ∈ loose T v w ∧ SatB x T l l' o)
    (hc : ∀ o ∈ A, ∀ o' ∈ A, SameC x T w y o o') : A.card ≤ 2 := by
  by_contra hno
  obtain ⟨a, b, c, ha, hb, hc', ab, ac, bc⟩ := Finset.two_lt_card_iff.1 (not_le.1 hno)
  obtain ⟨n, hn⟩ := h.num (hA a ha).1 (hA a ha).2
  obtain ⟨p, hp⟩ := h.num (hA b hb).1 (hA b hb).2
  obtain ⟨q, hq⟩ := h.num (hA c hc').1 (hA c hc').2
  have k1 := h.opp (hA a ha).1 (hA b hb).1 ab (hA a ha).2 (hA b hb).2 (hc a ha b hb) hn hp 0
  have k2 := h.opp (hA a ha).1 (hA c hc').1 ac (hA a ha).2 (hA c hc').2 (hc a ha c hc') hn hq 0
  have := par_eq h.rays (k1.trans k2.symm)
  exact Finset.disjoint_left.1 (h.loose_ne (hA b hb).1 (hA c hc').1 bc) (hp.mem 0) (this ▸ hq.mem 0)

/-- The heights do not depend on the saturating base. -/
lemma hgt_eq {o o' : Finset V} (ho : o ∈ loose T v w) (ho' : o' ∈ loose T v w)
    (hs : SatB x T l l' o) (hs' : SatB x T l l' o') {n n' : Fin 3 → V}
    (hn : Num x T l l' o n) (hn' : Num x T l l' o' n') (i : Fin 3) : hgt x v n' i = hgt x v n i :=
  heights h.star (h.num_sat ho hs hn) (h.num_sat ho' hs' hn') i

lemma hgt_three {o : Finset V} (ho : o ∈ loose T v w) (hs : SatB x T l l' o) {n : Fin 3 → V}
    (hn : Num x T l l' o n) : Three (hgt x v n) :=
  three_of h.star.one (h.num_sat ho hs hn).on (h.num_sat ho hs hn).ne

omit h in
lemma join_inner {o o' : Finset V} {n n' : Fin 3 → V} (hn : Num x T l l' o n) (hn' : Num x T l l' o' n')
    (hj : 1 ≤ jo x T o o') : ∃ i j, ⟪un (x (n i)), un (x (n' j))⟫_ℝ = 0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := jo_pos.1 hj
  obtain ⟨i, rfl⟩ := hn.all a ha
  obtain ⟨j, rfl⟩ := hn'.all b hb
  exact ⟨i, j, inner_un hab.1.2⟩

/-- A join between opposite bases: a height 1/2. -/
lemma opp_join {o o' : Finset V} (ho : o ∈ loose T v w) (ho' : o' ∈ loose T v w) (hne : o ≠ o')
    (hs : SatB x T l l' o) (hs' : SatB x T l l' o') (hc : SameC x T w y o o') {n : Fin 3 → V}
    (hn : Num x T l l' o n) (hj : 1 ≤ jo x T o o') : ∃ i, hgt x v n i = 1 / 2 := by
  obtain ⟨n', hn'⟩ := h.num ho' hs'
  exact half_join (h.num_sat ho hs hn).on (h.num_sat ho hs hn).ne
    (fun i => h.opp ho ho' hne hs hs' hc hn hn' i) (join_inner hn hn' hj)

/-- A join between adjacent bases. -/
lemma adj_join {o o' : Finset V} (ho : o ∈ loose T v w) (ho' : o' ∈ loose T v w)
    (hs : SatB x T l l' o) (hs' : SatB x T l l' o') (h1 : 1 ≤ ed x T y o) (h2 : 1 ≤ ed x T w o') {n : Fin 3 → V}
    (hn : Num x T l l' o n) (hj : 1 ≤ jo x T o o') : Adj (hgt x v n) := by
  have nz := h.rays.ne_zero
  obtain ⟨n', hn'⟩ := h.num ho' hs'
  have p := h.star.pair 0
  simp only [h.l0, h.l0'] at p
  obtain ⟨u, hu, hp⟩ := diff h.star (h.num_sat ho hs hn) (h.num_sat ho' hs' hn') p.symm
    ((un_ray (nz _) _).2 ((h.cls hs hn).1 h1).1.2) ((un_ray (nz _) _).2 ((h.cls hs' hn').2 h2).1.2)
  exact turn_join h.star.one (h.num_sat ho hs hn).on (h.num_sat ho hs hn).ne hu hp (join_inner hn hn' hj)

/-- `v`, `w`, `y` as unit vectors. -/
lemma frame : Polygon.Frame (un (x v)) (un (x w)) (un (x y)) := by
  have nz := h.rays.ne_zero
  have hc := h.base _ h.common
  exact ⟨norm_un (nz _), norm_un (nz _), norm_un (nz _),
    inner_un (hc.isClique (by simp) (by simp) h.vw).2, inner_un (hc.isClique (by simp) (by simp) h.vy).2,
    inner_un (hc.isClique (by simp) (by simp) h.wy).2⟩

/-- **A base that saturates both stars and meets `y`**: the same ray meets `y` in both numberings, and its
squared heights over `v` and `w` sum to 1. -/
lemma common_sum {D : Finset V} (hD : D ∈ loose T v w) (hs : SatB x T l l' D) (hs' : SatB x T m m' D)
    (hy : 1 ≤ ed x T y D) {n p : Fin 3 → V} (hn : Num x T l l' D n) (hp : Num x T m m' D p) :
    p 0 = n 0 ∧ hgt x v n 0 + hgt x w p 0 = 1 := by
  have nz := h.rays.ne_zero
  have a := ((h.cls hs hn).1 hy).symm
  have b := ((h.swap.cls hs' hp).1 hy).symm
  obtain ⟨hDT, vD, wD⟩ := mem_loose.1 hD
  have yD : Disjoint ({v, w, y} : Finset V) D := by
    refine Finset.disjoint_left.2 fun u hu huD => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact vD huD
    · exact wD huD
    · exact h.not_leaf (i := 0) (Or.inr h.l0'.symm) hD huD
  have e0 := (unique h.ns h.base h.common hDT yD (by simp) (hp.mem 0) (by simp) (hn.mem 0) b a).2
  refine ⟨e0, ?_⟩
  have fr := h.frame
  have s := norm_sq_frame fr.na fr.nb fr.nc fr.ab fr.ac fr.bc (un (x (n 0))) (un (x (n 0)))
  rw [real_inner_self_eq_norm_sq, norm_un (nz _), inner_un (v := x (n 0)) (w := x y) a.1.symm.2] at s
  unfold hgt
  rw [e0, real_inner_comm (un (x (n 0))) (un (x v)), real_inner_comm (un (x (n 0))) (un (x w))]
  linarith

/-- **Two bases that saturate both stars and meet `y`**: the two rays not orthogonal to `y` have equal
heights, over `v` and over `w`. -/
lemma common_equal {D D' : Finset V} (hD : D ∈ loose T v w) (hD' : D' ∈ loose T v w) (hne : D ≠ D')
    (hs : SatB x T l l' D) (hs' : SatB x T m m' D) (ks : SatB x T l l' D') (ks' : SatB x T m m' D')
    (hy : 1 ≤ ed x T y D) (hy' : 1 ≤ ed x T y D') {n p : Fin 3 → V} (hn : Num x T l l' D n)
    (hp : Num x T m m' D p) : hgt x v n 1 = hgt x v n 2 ∧ hgt x w p 1 = hgt x w p 2 := by
  have nz := h.rays.ne_zero
  have hD2 : D ∈ loose T w v := by obtain ⟨a, b, c⟩ := mem_loose.1 hD; exact mem_loose.2 ⟨a, c, b⟩
  have hD2' : D' ∈ loose T w v := by obtain ⟨a, b, c⟩ := mem_loose.1 hD'; exact mem_loose.2 ⟨a, c, b⟩
  obtain ⟨n', hn'⟩ := h.num hD' ks
  obtain ⟨p', hp'⟩ := h.swap.num hD2' ks'
  obtain ⟨e0, -⟩ := h.common_sum hD hs hs' hy hn hp
  have fr := h.frame
  have se := h.num_sat hD hs hn
  have k1 := h.opp hD hD' hne hs ks (Or.inl ⟨hy, hy'⟩) hn hn' 1
  obtain ⟨k, hk⟩ := hp'.all _ (hn'.mem 1)
  have k2 := h.swap.opp hD2 hD2' hne hs' ks' (Or.inl ⟨hy, hy'⟩) hp hp' k
  obtain ⟨j, hj⟩ := hn.all _ (hp.mem k)
  rw [hk] at k1
  have k3 := (k1.symm.half (un (x w))).trans (k2.half (un (x w)))
  rw [half_half h.swap.star.one, hj] at k3
  have y0 : ⟪un (x y), un (x (n 0))⟫_ℝ = 0 := inner_un ((h.cls hs hn).1 hy).symm.1.2
  obtain ⟨r1, r2⟩ := half_half_heights (e := fun i => un (x (n i))) h.star.one h.swap.star.one
    (by rw [real_inner_self_eq_norm_sq, norm_un (nz _)]; norm_num) fr.ab fr.ac fr.bc se.on se.ne y0 k3
  refine ⟨r1, ?_⟩
  obtain ⟨a, ha⟩ := hn.all _ (hp.mem 1)
  obtain ⟨b, hb⟩ := hn.all _ (hp.mem 2)
  have a0 : a ≠ 0 := by rintro rfl; exact absurd (hp.inj (ha.trans e0.symm)) (by decide)
  have b0 : b ≠ 0 := by rintro rfl; exact absurd (hp.inj (hb.trans e0.symm)) (by decide)
  have val : ∀ c : Fin 3, c ≠ 0 → ⟪un (x w), un (x (n c))⟫_ℝ ^ 2 = ⟪un (x w), un (x (n 2))⟫_ℝ ^ 2 := by
    intro c hc
    have : c = 1 ∨ c = 2 := (by decide : ∀ c : Fin 3, c ≠ 0 → c = 1 ∨ c = 2) c hc
    rcases this with rfl | rfl
    exacts [r2, rfl]
  unfold hgt
  rw [ha, hb, val a a0, val b b0]

end Conf

end JoinedStars
