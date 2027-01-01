import FivePath.Rules
import FivePath.Starts

/-!
# Every system falls under a starting form (087, section 2)

READ THIS.  `Tagged place t u`: the word number `u` is the word of the base `t`, with its plane.  `falls`: a graph with frame data that satisfies `Rules` determines three components and a word (`Fits`) that pass the test of the
text; so (`start_of_rules`) one of the 42,809 forms of `starts` is in their class.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate
open SixResidual hiding mult
open OrdinaryMatching (mem_adj)

set_option maxRecDepth 100000

namespace FivePath

open Place

/-- `u` is the word of the base `t`, and its plane is that of the side `t`. -/
def Tagged (place : Fin 29 → Place) (t : Finset (Fin 29)) (u : Fin 10) : Prop := octs u = word place t ∧ ∀ i, planeOf u = some i ↔ ∃ v ∈ t, ∃ s, place v = plane i s

/-- The component `c` describes the two bases `s`, `t` with the common ray `r`: their words, and the octant of `r`, or `none` if `r` is a normal in the plane of `z`. -/
def Fits (place : Fin 29 → Place) (s t : Finset (Fin 29)) (r : Fin 29) (c : Comp) : Prop :=
  (Tagged place s c.1 ∧ Tagged place t c.2.1 ∨ Tagged place s c.2.1 ∧ Tagged place t c.1) ∧
  match c.2.2 with
  | some q => place r = inner q
  | none => ∃ s, place r = plane 2 s

theorem word_of_side : ∀ (i : Fin 3) (s : Bool), ∃ u : Fin 10, (∀ q, q ∈ octs u ↔ pos q i = s) ∧ planeOf u = some i := by decide +kernel
theorem word_of_triple : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ∃ u : Fin 10, (∀ q, q ∈ octs u ↔ q = a ∨ q = b ∨ q = c) ∧ planeOf u = none := by decide +kernel
theorem word_A : ∀ u : Fin 10, octs u = {0, 1} → u = 4 := by
  have : ∀ u : Fin 10, (∀ q, q ∈ octs u ↔ q = 0 ∨ q = 1) → u = 4 := by decide +kernel
  exact fun u h => this u fun q => by rw [h]; simp
theorem word_B : ∀ u : Fin 10, octs u = {0, 2} → u = 6 := by
  have : ∀ u : Fin 10, (∀ q, q ∈ octs u ↔ q = 0 ∨ q = 2) → u = 6 := by decide +kernel
  exact fun u h => this u fun q => by rw [h]; simp
theorem same_side : ∀ u v : Fin 10, planeOf u = some 2 → planeOf v = some 2 → ∀ s, (∀ q, q ∈ octs u ↔ pos q 2 = s) → (∀ q, q ∈ octs v ↔ pos q 2 = s) → u = v := by decide +kernel

section
variable {G : SimpleGraph (Fin 29)} (hb : bases G = list33.toFinset) {place : Fin 29 → Place} {l : Fin 3 → Fin 29 → ℝ} (P : Placed G place axes l)
include hb P

/-- **The ten words** (section 1): every base without an axis has one, the word of an interior triple or of a side. -/
theorem tagged {t : Finset (Fin 29)} (ht : t ∈ bases G) (off : ∀ j, axes j ∉ t) : ∃ u, Tagged place t u := by
  by_cases h : ∃ v ∈ t, ∃ i s, place v = plane i s
  · obtain ⟨v, hv, i, s, pv⟩ := h
    obtain ⟨u, h1, h2⟩ := word_of_side i s
    refine ⟨u, by rw [word_side hb P ht off hv pv]; ext q; rw [h1]; simp, fun j => ?_⟩
    rw [h2, Option.some_inj]
    constructor
    · rintro rfl; exact ⟨v, hv, s, pv⟩
    · rintro ⟨w, hw, r, pw⟩
      by_cases e : w = v
      · subst e; rw [pv] at pw; injection pw
      · obtain ⟨q, k, -⟩ := side_inner P ht off hv pv hw e
        rw [pw] at k; cases k
  · push Not at h
    have inn : ∀ v ∈ t, ∃ q, place v = inner q := fun v hv => by
      rcases e : place v with j | ⟨j, s⟩ | q
      · exact absurd ((P.axis_iff j v).1 e ▸ hv) (off j)
      · exact absurd e (h v hv j s)
      · exact ⟨q, rfl⟩
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 (mem_bases.1 ht).2
    obtain ⟨qa, pa⟩ := inn a (by simp); obtain ⟨qb, pb⟩ := inn b (by simp); obtain ⟨qc, pc⟩ := inn c (by simp)
    have adj := (mem_bases.1 ht).1
    obtain ⟨u, h1, h2⟩ := word_of_triple qa qb qc (P.inner_adj a b _ _ (adj a (by simp) b (by simp) ab) pa pb) (P.inner_adj a c _ _ (adj a (by simp) c (by simp) ac) pa pc)
      (P.inner_adj b c _ _ (adj b (by simp) c (by simp) bc) pb pc)
    refine ⟨u, ?_, fun j => ?_⟩
    · ext q; rw [h1]
      simp only [word, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, pa, pb, pc, Place.inner.injEq, @eq_comm _ q]
    · rw [h2]; exact ⟨fun k => (by cases k), fun ⟨v, hv, s, k⟩ => absurd k (h v hv j s)⟩

/-- **The rule for the shared ray** (section 2). -/
theorem joins (pn : ∀ v i s, i ≠ 2 → place v = plane i s → v ∉ old → mul G v = 1) {s t : Finset (Fin 29)} (hs : s ∈ bases G) (ht : t ∈ bases G) (os : ∀ j, axes j ∉ s) (ot : ∀ j, axes j ∉ t) (st : s ≠ t)
    {r : Fin 29} (rs : r ∈ s) (rt : r ∈ t) (ro : r ∉ old) (r2 : num r = 2) : ∃ i, Fits place s t r (comp i) := by
  obtain ⟨u, hu⟩ := tagged hb P hs os; obtain ⟨v, hv⟩ := tagged hb P ht ot
  suffices h : ∃ c, Joins c ∧ Fits place s t r c by
    obtain ⟨c, h1, h2⟩ := h
    obtain ⟨i, rfl⟩ := comp_onto h1
    exact ⟨i, h2⟩
  rcases pr : place r with j | ⟨j, e⟩ | q
  · exact absurd ((P.axis_iff j r).1 pr ▸ rs) (os j)
  · obtain rfl : j = 2 := by
      by_contra n
      have := pn r j e n pr ro
      rw [mul_num hb, r2] at this; omega
    have pu := (hu.2 2).2 ⟨r, rs, e, pr⟩; have pv := (hv.2 2).2 ⟨r, rt, e, pr⟩
    have wu : ∀ q, q ∈ octs u ↔ pos q 2 = e := fun q => by rw [hu.1, word_side hb P hs os rs pr]; simp
    have wv : ∀ q, q ∈ octs v ↔ pos q 2 = e := fun q => by rw [hv.1, word_side hb P ht ot rt pr]; simp
    obtain rfl := same_side u v pu pv e wu wv
    exact ⟨(u, u, none), ⟨rfl, pu⟩, Or.inl ⟨hu, hv⟩, e, pr⟩
  · have qu : q ∈ octs u := by rw [hu.1]; simp only [word, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨r, rs, pr⟩
    have qv : q ∈ octs v := by rw [hv.1]; simp only [word, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨r, rt, pr⟩
    -- two sides in one plane have no common interior ray
    have np : planeOf u = none ∨ planeOf u ≠ planeOf v := by
      rcases e : planeOf u with _ | i
      · exact Or.inl rfl
      refine Or.inr fun k => ?_
      obtain ⟨h, hh, a, ph⟩ := (hu.2 i).1 e; obtain ⟨h', hh', a', ph'⟩ := (hv.2 i).1 k.symm
      have rh : r ≠ h := by rintro rfl; rw [pr] at ph; cases ph
      have rh' : r ≠ h' := by rintro rfl; rw [pr] at ph'; cases ph'
      have a1 := mem_adj hs rs hh rh; have a2 := mem_adj ht rt hh' rh'
      by_cases e : h = h'
      · subst e; exact st (base_eq P.sq hs ht rh rs hh rt hh')
      · have pr' : axes i ≠ r := by rintro rfl; rw [(P.axis_iff i _).2 rfl] at pr; cases pr
        exact P.square (axes i) h r h' pr' e ((P.axis_adj i h).2 (Or.inr ⟨a, ph⟩)) a1.symm a2 ((P.axis_adj i h').2 (Or.inr ⟨a', ph'⟩)).symm
    rcases le_total u v with h | h
    · exact ⟨(u, v, some q), ⟨h, qu, qv, np⟩, Or.inl ⟨hu, hv⟩, pr⟩
    · refine ⟨(v, u, some q), ⟨h, qv, qu, ?_⟩, Or.inr ⟨hu, hv⟩, pr⟩
      by_cases k : planeOf v = none
      · exact Or.inl k
      · refine Or.inr fun e => ?_
        rcases np with n | n
        exacts [k (e.trans n), n e.symm]

end

/-- The nine bases away from the frame, in the order of the list. -/
def nine : Fin 9 → Finset (Fin 29) := ![{3, 7, 8}, {5, 9, 10}, {11, 12, 13}, {11, 14, 15}, {16, 17, 18}, {16, 19, 20}, {21, 22, 23}, {21, 24, 25}, {26, 27, 28}]

theorem nine_mem : ∀ n, nine n ∈ list33 := by decide +kernel
theorem nine_off : ∀ n j, axes j ∉ nine n := by decide +kernel
theorem nine_inj : Function.Injective nine := by
  have : ∀ n m : Fin 9, (∀ v, v ∈ nine n → v ∈ nine m) → n = m := by decide +kernel
  exact fun n m h => this n m fun v hv => h ▸ hv
theorem nine_all : ∀ t ∈ list33, (∀ j, axes j ∉ t) → ∃ n, nine n = t := by
  have : list33 = [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}] ++ (List.finRange 9).map nine := by decide +kernel
  intro t ht off
  rw [this, List.mem_append] at ht
  rcases ht with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    exacts [absurd (by decide : axes 0 ∈ ({0, 1, 2} : Finset (Fin 29))) (off 0), absurd (by decide : axes 0 ∈ ({0, 3, 4} : Finset (Fin 29))) (off 0), absurd (by decide : axes 1 ∈ ({1, 5, 6} : Finset (Fin 29))) (off 1)]
  · obtain ⟨n, -, h⟩ := List.mem_map.1 h; exact ⟨n, h⟩

/-- **The test for the nine words of a system** is what `Rules` says about the sides and about the repair. -/
theorem allowed_of {G : SimpleGraph (Fin 29)} {place : Fin 29 → Place} {l : Fin 3 → Fin 29 → ℝ} (R : Rules G place l) {U : Fin 9 → Fin 10} (hU : ∀ n, Tagged place (nine n) (U n)) :
    Allowed ((List.finRange 9).map U) := by
  refine ⟨fun i => ?_, fun q i => ?_⟩
  · have e : ((List.finRange 9).map U).countP (fun u => planeOf u = some i) = (sides G place axes i).card := by
      have s : sides G place axes i = (Finset.univ.filter fun n => planeOf (U n) = some i).map ⟨nine, nine_inj⟩ := by
        ext t
        rw [mem_sides, Finset.mem_map]
        constructor
        · rintro ⟨h1, h2, h3⟩
          obtain ⟨n, rfl⟩ := nine_all t ((mem_list R.pattern).1 h1) h2
          exact ⟨n, Finset.mem_filter.2 ⟨Finset.mem_univ _, ((hU n).2 i).2 h3⟩, rfl⟩
        · rintro ⟨n, hn, rfl⟩
          exact ⟨(mem_list R.pattern).2 (nine_mem n), nine_off n, ((hU n).2 i).1 (Finset.mem_filter.1 hn).2⟩
      rw [s, Finset.card_map, List.countP_map, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 9).filter _)]
      congr 1; ext n; simp
    rw [e]; exact R.sides_range i
  · obtain ⟨t, h1, h2, h3, h4⟩ := R.repair q i
    obtain ⟨n, rfl⟩ := nine_all t ((mem_list R.pattern).1 h1) h2
    refine ⟨U n, List.mem_map_of_mem (List.mem_finRange n), ?_, by rw [(hU n).1]; exact h4⟩
    rcases e : planeOf (U n) with _ | j
    · exact Or.inl rfl
    · obtain ⟨v, hv, s, pv⟩ := ((hU n).2 j).1 e
      exact Or.inr (by rw [h3 v hv j s pv])

/-- The form `f` describes the system: its three components the three pairs, its word the isolated base. -/
def Describes (place : Fin 29 → Place) (f : Form) : Prop :=
  Fits place {11, 12, 13} {11, 14, 15} 11 (comp f.1) ∧ Fits place {16, 17, 18} {16, 19, 20} 16 (comp f.2.1) ∧ Fits place {21, 22, 23} {21, 24, 25} 21 (comp f.2.2.1) ∧ Tagged place {26, 27, 28} f.2.2.2

theorem tagged_unique {place : Fin 29 → Place} {t : Finset (Fin 29)} {u v : Fin 10} (hu : Tagged place t u) (hv : Tagged place t v) : u = v := by
  have : ∀ u v : Fin 10, (∀ q, q ∈ octs u ↔ q ∈ octs v) → u = v := by decide +kernel
  exact this u v fun q => by rw [hu.1, hv.1]

/-- **Every system has a form that passes the test.** -/
theorem falls {G : SimpleGraph (Fin 29)} {place : Fin 29 → Place} {l : Fin 3 → Fin 29 → ℝ} (R : Rules G place l) : ∃ f : Form, Describes place f ∧ Allowed (wordsOf f.1 f.2.1 f.2.2.1 f.2.2.2) := by
  have P := R.placed; have hb := R.pattern
  have B : ∀ n, nine n ∈ bases G := fun n => (mem_list hb).2 (nine_mem n)
  choose U hU using fun n => tagged hb P (B n) (nine_off n)
  have key := allowed_of R hU
  have u0 : U 0 = 4 := word_A _ ((hU 0).1.trans R.word_A)
  have u1 : U 1 = 6 := word_B _ ((hU 1).1.trans R.word_B)
  obtain ⟨i, hi⟩ := joins hb P R.private_normal (B 2) (B 3) (nine_off 2) (nine_off 3) (fun h => absurd (nine_inj h) (by decide)) (r := 11) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨j, hj⟩ := joins hb P R.private_normal (B 4) (B 5) (nine_off 4) (nine_off 5) (fun h => absurd (nine_inj h) (by decide)) (r := 16) (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨k, hk⟩ := joins hb P R.private_normal (B 6) (B 7) (nine_off 6) (nine_off 7) (fun h => absurd (nine_inj h) (by decide)) (r := 21) (by decide) (by decide) (by decide) (by decide +kernel)
  refine ⟨(i, j, k, U 8), ⟨hi, hj, hk, hU 8⟩, key.perm ?_⟩
  have pr : ∀ {s t r c} (n m : Fin 9), Fits place s t r c → s = nine n → t = nine m → U n = c.1 ∧ U m = c.2.1 ∨ U n = c.2.1 ∧ U m = c.1 := fun n m h e e' => by
    subst e; subst e'
    rcases h.1 with ⟨a, b⟩ | ⟨a, b⟩
    exacts [Or.inl ⟨tagged_unique (hU n) a, tagged_unique (hU m) b⟩, Or.inr ⟨tagged_unique (hU n) a, tagged_unique (hU m) b⟩]
  have e : (List.finRange 9).map U = [U 0, U 1, U 2, U 3, U 4, U 5, U 6, U 7, U 8] := rfl
  rw [e, u0, u1]
  unfold wordsOf
  refine List.Perm.cons _ (List.Perm.cons _ ?_)
  refine (two_perm (pr 2 3 hi rfl rfl) _).trans (List.Perm.cons _ (List.Perm.cons _ ?_))
  refine (two_perm (pr 4 5 hj rfl rfl) _).trans (List.Perm.cons _ (List.Perm.cons _ ?_))
  exact two_perm (pr 6 7 hk rfl rfl) _

/-- **Every system falls under one of the 42,809 starting forms**: exactly one listed form is in the class of its form (`unique`). -/
theorem start_of_rules {G : SimpleGraph (Fin 29)} {place : Fin 29 → Place} {l : Fin 3 → Fin 29 → ℝ} (R : Rules G place l) : ∃ f g : Form, Describes place f ∧ g ∈ starts ∧ Same g f := by
  obtain ⟨f, h1, h2⟩ := falls R
  obtain ⟨g, h3, h4⟩ := representative h2
  exact ⟨f, g, h1, by unfold starts; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩, h4⟩

end FivePath
