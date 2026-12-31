import OutsideTwoPlanes.Twelve
import OutsideTwoPlanes.General
import Exchange.Examples

/-! # Controls: the hypotheses can be met, (2) is sharp, and uncolourability is needed -/

open scoped InnerProductSpace
open TriangleRules BowTies TwoThreefold
open FifteenActive (Active)
open Exchange.Examples (ck ck_isKS ck_orth z dot vec inner_vec)

namespace OutsideTwoPlanes.Examples

/-- The two bases inside `F` and the one `b` pair of `two_sharp`. -/
def S1 : Finset (Fin 31) := {4, 19, 28}
def S2 : Finset (Fin 31) := {9, 16, 23}
def S3 : Finset (Fin 31) := {11, 14, 25}

/-- `v` is counted for `X = z 0`, `Y = z 21`. -/
def Cnt (v : Fin 31) : Prop := dot (z v) (z 0) ≠ 0 ∧ dot (z v) (z 21) ≠ 0 ∧ v ≠ 0 ∧ v ≠ 21
instance (v : Fin 31) : Decidable (Cnt v) := by unfold Cnt; infer_instance

theorem key_triples : ∀ a : Fin 31, Cnt a → ∀ b : Fin 31, dot (z a) (z b) = 0 → Cnt b → a ≠ b → ∀ c : Fin 31, dot (z a) (z c) = 0 →
    dot (z b) (z c) = 0 → Cnt c → a ≠ c → b ≠ c → ({a, b, c} : Finset (Fin 31)) = S1 ∨ ({a, b, c} : Finset (Fin 31)) = S2 := by decide +kernel

theorem key_pairs : ∀ l : Fin 31, dot (z l) (z 21) = 0 → dot (z l) (z 0) ≠ 0 → ∀ a : Fin 31, dot (z l) (z a) = 0 → Cnt a →
    ∀ b : Fin 31, dot (z l) (z b) = 0 → dot (z a) (z b) = 0 → Cnt b → a ≠ b → ({l, a, b} : Finset (Fin 31)) = S3 := by decide +kernel

open Classical

lemma base_form {V : Type} [Fintype V] {x : V → E} {s : Finset V} (h : s ∈ bases (orthGraph x)) : ∃ a b c, (orthGraph x).Adj a b ∧ (orthGraph x).Adj a c ∧
    (orthGraph x).Adj b c ∧ s = {a, b, c} := SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 h)

lemma pair_form {V : Type} [Fintype V] {x : V → E} {X Y : E} {s : Finset V} (h : s ∈ pairs x X Y) : s ∈ bases (orthGraph x) ∧
    ∃ c u v, s = {c, u, v} ∧ u ≠ v ∧ ⟪x c, X⟫_ℝ = 0 ∧ u ∈ off x X Y ∧ v ∈ off x X Y := paired_form (Finset.mem_union_left _ h)

lemma vec_ne {p : ℤ × ℤ × ℤ} (h : dot p p ≠ 0) : vec p ≠ 0 := fun e => h (by
  have := inner_vec p p
  rw [e, inner_zero_left] at this
  exact_mod_cast this.symm)

/-- Two whole-number vectors are not parallel if `(p·q)² ≠ (p·p)(q·q)`. -/
lemma vec_par {p q : ℤ × ℤ × ℤ} (h : dot p q * dot p q ≠ dot p p * dot q q) (r : ℝ) : vec p ≠ r • vec q := fun e => h (by
  have a := inner_vec p q
  have b := inner_vec p p
  have c := inner_vec q q
  rw [e, real_inner_smul_left] at a
  rw [e, real_inner_smul_left, real_inner_smul_right] at b
  have : ((dot p q * dot p q : ℤ) : ℝ) = ((dot p p * dot q q : ℤ) : ℝ) := by push_cast; rw [← a, ← b, ← c]; ring
  exact_mod_cast this)

lemma ck_inner (i : Fin 31) (p : ℤ × ℤ × ℤ) : ⟪ck i, vec p⟫_ℝ = 0 ↔ dot (z i) p = 0 := by
  unfold ck; rw [inner_vec]; exact_mod_cast Iff.rfl

/-- The directions `(3,1,2)` and `(3,1,-2)`. -/
def p : ℤ × ℤ × ℤ := (3, 1, 2)
def q : ℤ × ℤ × ℤ := (3, 1, -2)

lemma absent_of {p : ℤ × ℤ × ℤ} (h : ∀ i : Fin 31, dot (z i) p * dot (z i) p ≠ dot (z i) (z i) * dot p p) : Absent ck (vec p) := fun i r => vec_par (h i) r

/-- **The hypotheses can be met**: the 31 rays of Conway and Kochen with two absent nonorthogonal directions; the assumptions of (1) hold,
there are three `X`-leaves, and 25 rays are counted. -/
theorem met : IsKS ck ∧ Dirs ck (vec p) (vec q) ∧ Absent ck (vec p) ∧ Absent ck (vec q) ∧ Covered ck (vec p) (vec q) ∧
    (leaves ck (vec p) (vec q)).card = 3 ∧ (off ck (vec p) (vec q)).card = 25 := by
  have ap : Absent ck (vec p) := absent_of (by decide +kernel)
  have aq : Absent ck (vec q) := absent_of (by decide +kernel)
  have el : leaves ck (vec p) (vec q) = Finset.univ.filter fun i : Fin 31 => dot (z i) p = 0 ∧ ¬dot (z i) q = 0 := by
    ext i; simp only [mem_leaves, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ck_inner]
  have eo : off ck (vec p) (vec q) = Finset.univ.filter fun i : Fin 31 => ¬dot (z i) p = 0 ∧ ¬dot (z i) q = 0 := by
    ext i; simp only [mem_off, Active, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ck_inner]
    exact ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, ap i⟩, h.2, aq i⟩⟩
  refine ⟨ck_isKS, ⟨ck_isKS.isRays, ?_, vec_par (by decide +kernel)⟩, ap, aq, covered_of ap fun v => ?_, ?_, ?_⟩
  · rw [inner_vec]; norm_num [dot, p, q]
  · have : ∀ v : Fin 31, ∃ a b, v ≠ a ∧ v ≠ b ∧ a ≠ b ∧ dot (z v) (z a) = 0 ∧ dot (z v) (z b) = 0 ∧ dot (z a) (z b) = 0 := by decide +kernel
    obtain ⟨a, b, h1, h2, h3, o1, o2, o3⟩ := this v
    exact ⟨_, triangle (G := orthGraph ck) ⟨h1, ck_orth.2 o1⟩ ⟨h2, ck_orth.2 o2⟩ ⟨h3, ck_orth.2 o3⟩, by simp⟩
  · rw [el, ← Fintype.card_subtype]; convert (by decide +kernel : Fintype.card {i : Fin 31 // dot (z i) p = 0 ∧ ¬dot (z i) q = 0} = 3)
  · rw [eo, ← Fintype.card_subtype]; convert (by decide +kernel : Fintype.card {i : Fin 31 // ¬dot (z i) p = 0 ∧ ¬dot (z i) q = 0} = 25)

/-- **Inequality (2) is sharp**: equality `t + b + δ = 4` for Conway and Kochen's rays with `X = (0,0,1)`, `Y = (1,1,1)` (both in the family). -/
theorem two_sharp : (triples ck (ck 0) (ck 21)).card + (pairs ck (ck 21) (ck 0)).card + delta ck (ck 0) (ck 21) = 4 := by
  have S : Dirs ck (ck 0) (ck 21) := ⟨ck_isKS.isRays, fun h => absurd (ck_orth.1 h) (by decide +kernel), ck_isKS.not_parallel 0 21 (by decide)⟩
  have lower := two ck_isKS S
  have F : ∀ v, v ∈ off ck (ck 0) (ck 21) → Cnt v := fun v hv => by
    obtain ⟨⟨a, b⟩, c, d⟩ := mem_off.1 hv
    refine ⟨fun h => a (ck_orth.2 h), fun h => c (ck_orth.2 h), ?_, ?_⟩
    · rintro rfl; exact b 1 (one_smul _ _).symm
    · rintro rfl; exact d 1 (one_smul _ _).symm
  have t2 : triples ck (ck 0) (ck 21) ⊆ {S1, S2} := fun s hs => by
    obtain ⟨b, sub⟩ := mem_triples.1 hs
    obtain ⟨a, b', c, h1, h2, h3, rfl⟩ := base_form b
    have := key_triples a (F a (sub (by simp))) b' (ck_orth.1 h1.2) (F b' (sub (by simp))) h1.1 c (ck_orth.1 h2.2) (ck_orth.1 h3.2) (F c (sub (by simp))) h2.1 h3.1
    rw [Finset.mem_insert, Finset.mem_singleton]
    convert this
  have b1 : pairs ck (ck 21) (ck 0) ⊆ {S3} := fun s hs => by
    obtain ⟨b, c, u, v, e, uv, cY, uF, vF⟩ := pair_form hs
    subst e
    rw [off_symm] at uF vF
    obtain ⟨-, l, ls, hl, sub⟩ := mem_pairs.1 hs
    have lc : l = c := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ls
      rcases ls with h | h | h
      · exact h
      · subst h; exact absurd (mem_leaves.1 hl).1 (mem_off.1 uF).2.1
      · subst h; exact absurd (mem_leaves.1 hl).1 (mem_off.1 vF).2.1
    subst lc
    obtain ⟨h1, h2, h3⟩ := CommonMate.triad b
    have := key_pairs l (ck_orth.1 (mem_leaves.1 hl).1) (fun h => (mem_leaves.1 hl).2 (ck_orth.2 h)) u (ck_orth.1 h1.2) (F u uF) v (ck_orth.1 h2.2)
      (ck_orth.1 h3.2) (F v vF) uv
    rw [Finset.mem_singleton]
    convert this
  have c1 := (Finset.card_le_card t2).trans Finset.card_le_two
  have c2 := Finset.card_le_card b1
  rw [Finset.card_singleton] at c2
  have c3 := delta_le (x := ck) (X := ck 0) (Y := ck 21)
  omega

/-! ### One base: uncolourability is needed -/

/-- The three axes. -/
def ax : Fin 3 → ℤ × ℤ × ℤ := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]
/-- One base, a colourable family. -/
noncomputable def one3 (i : Fin 3) : E := vec (ax i)

/-- **"Uncolourable" is needed in (1) and in the theorem**: one base, `X = (0,1,1)`, `Y = (1,1,0)`, both absent.  All other assumptions hold,
the base is of the kind `s`, and only one ray is counted: `s + a + e + 3 ≤ |F|` and `11 ≤ |F|` fail. -/
theorem uncolourable_needed : Dirs one3 (vec (0, 1, 1)) (vec (1, 1, 0)) ∧ Absent one3 (vec (0, 1, 1)) ∧ Absent one3 (vec (1, 1, 0)) ∧
    Covered one3 (vec (0, 1, 1)) (vec (1, 1, 0)) ∧ 1 ≤ (singles one3 (vec (0, 1, 1)) (vec (1, 1, 0))).card ∧
    (off one3 (vec (0, 1, 1)) (vec (1, 1, 0))).card = 1 := by
  have i0 : ∀ i p, ⟪one3 i, vec p⟫_ℝ = 0 ↔ dot (ax i) p = 0 := fun i p => by unfold one3; rw [inner_vec]; exact_mod_cast Iff.rfl
  have aX : Absent one3 (vec (0, 1, 1)) := fun i => vec_par (by revert i; decide)
  have aY : Absent one3 (vec (1, 1, 0)) := fun i => vec_par (by revert i; decide)
  have adj : ∀ i j : Fin 3, i ≠ j → (orthGraph one3).Adj i j := fun i j h => ⟨h, (i0 i (ax j)).2 (by revert i j; decide)⟩
  have b : ({0, 2, 1} : Finset (Fin 3)) ∈ bases (orthGraph one3) := by
    convert triangle (adj 0 2 (by decide)) (adj 0 1 (by decide)) (adj 2 1 (by decide))
  have o1 : ∀ i, i ∈ off one3 (vec (0, 1, 1)) (vec (1, 1, 0)) ↔ i = 1 := fun i => by
    have : ∀ i : Fin 3, (¬dot (ax i) (0, 1, 1) = 0 ∧ ¬dot (ax i) (1, 1, 0) = 0) ↔ i = 1 := by decide
    rw [← this i, mem_off, Active, Active, ne_eq, ne_eq, i0, i0]
    exact ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, aX i⟩, h.2, aY i⟩⟩
  refine ⟨⟨⟨fun i => vec_ne (by revert i; decide), fun i j h => vec_par (by revert i j; decide)⟩, ?_, vec_par (by decide)⟩, aX, aY,
    covered_of aX fun v => ⟨_, b, by revert v; decide⟩, Finset.card_pos.2 ⟨_, mem_singles.2 ⟨b, 0, by simp, 2, by simp, 1, by simp,
      mem_leaves.2 ⟨(i0 _ _).2 (by decide), (i0 _ _).not.2 (by decide)⟩, mem_leaves.2 ⟨(i0 _ _).2 (by decide), (i0 _ _).not.2 (by decide)⟩,
      (o1 1).2 rfl⟩⟩, ?_⟩
  · rw [inner_vec]; norm_num [dot]
  · rw [Finset.card_eq_one]; exact ⟨1, by ext i; rw [o1, Finset.mem_singleton]⟩

end OutsideTwoPlanes.Examples
