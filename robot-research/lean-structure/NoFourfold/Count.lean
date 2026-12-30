import NoFourfold.Select
import TakeOver.Numbers

/-!
# Counting the extra pairs around a ray in many bases

Pure combinatorics of a graph without a ring of four (`NoSquare`) and a list `T` of triangles.
`v` a vertex, *star*: the listed bases through `v` (`through T v`), *leaves*: their other rays;
`O` = `away T v`: the listed bases without `v`; `out T v`: their rays.
`e P Q`: number of extra pairs from `P` to `Q`.
-/

namespace NoFourfold

open Classical

section
variable {V : Type}

/-- The number of pairs `(a, b)` in `P × Q` that are extra. -/
noncomputable def e (G : SimpleGraph V) (T : Finset (Finset V)) (P Q : Finset V) : ℕ :=
  ∑ a ∈ P, ∑ b ∈ Q, if Extra G T a b then 1 else 0

noncomputable def away (T : Finset (Finset V)) (v : V) : Finset (Finset V) := {t ∈ T | v ∉ t}
noncomputable def out (T : Finset (Finset V)) (v : V) : Finset V := (away T v).biUnion id
noncomputable def leaves (T : Finset (Finset V)) (v : V) : Finset V :=
  ((through T v).biUnion id).erase v

/-- The listed bases without a common ray with the star. -/
noncomputable def free (T : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  (away T v).filter fun o => ∀ s ∈ through T v, Disjoint s o

variable {G : SimpleGraph V} {T : Finset (Finset V)}

lemma mem_free {v : V} {o : Finset V} : o ∈ free T v ↔ o ∈ away T v ∧ ∀ s ∈ through T v, Disjoint s o :=
  Finset.mem_filter
lemma free_card_le (v : V) : (free T v).card ≤ (away T v).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

lemma mem_through {v : V} {t : Finset V} : t ∈ through T v ↔ t ∈ T ∧ v ∈ t := Finset.mem_filter
lemma mem_away {v : V} {t : Finset V} : t ∈ away T v ↔ t ∈ T ∧ v ∉ t := Finset.mem_filter
lemma mem_out {v w : V} : w ∈ out T v ↔ ∃ t ∈ T, v ∉ t ∧ w ∈ t := by
  simp [out, mem_away, and_assoc]
lemma mem_leaves {v w : V} : w ∈ leaves T v ↔ w ≠ v ∧ ∃ t ∈ T, v ∈ t ∧ w ∈ t := by
  simp [leaves, mem_through, and_assoc]

lemma Extra.symm {a b : V} (h : Extra G T a b) : Extra G T b a :=
  ⟨h.1.symm, fun t ht hb ha => h.2 t ht ha hb⟩

lemma extra_comm (a b : V) : Extra G T a b ↔ Extra G T b a := ⟨Extra.symm, Extra.symm⟩

/-! ### Rules for `e` -/

lemma e_comm (P Q : Finset V) : e G T P Q = e G T Q P := by
  unfold e; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [extra_comm]

lemma e_mono_right {P Q Q' : Finset V} (h : Q ⊆ Q') : e G T P Q ≤ e G T P Q' :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset h

lemma e_mono_left {P P' Q : Finset V} (h : P ⊆ P') : e G T P Q ≤ e G T P' Q :=
  Finset.sum_le_sum_of_subset h

lemma e_union_right (P Q Q' : Finset V) : e G T P (Q ∪ Q') ≤ e G T P Q + e G T P Q' := by
  unfold e; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_union_inter]; exact Nat.le_add_right _ _

lemma e_zero {P Q : Finset V} (h : ∀ a ∈ P, ∀ b ∈ Q, ¬Extra G T a b) : e G T P Q = 0 :=
  Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => by rw [ite_eq_right (h a ha b hb)]

lemma e_biUnion_right (P : Finset V) (O : Finset (Finset V)) :
    e G T P (O.biUnion id) ≤ ∑ o ∈ O, e G T P o := by
  induction O using Finset.induction_on with
  | empty => simp [e]
  | insert o O ho ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ho]
    exact (e_union_right P _ _).trans (Nat.add_le_add_left ih _)

lemma e_biUnion_left (Q : Finset V) (O : Finset (Finset V)) :
    e G T (O.biUnion id) Q ≤ ∑ o ∈ O, e G T o Q := by
  rw [e_comm]
  exact (e_biUnion_right Q O).trans (le_of_eq (Finset.sum_congr rfl fun o _ => e_comm _ _))

lemma e_le_one {P Q : Finset V} (h : ∀ a ∈ P, ∀ b ∈ Q, ∀ a' ∈ P, ∀ b' ∈ Q, Extra G T a b →
    Extra G T a' b' → a = a' ∧ b = b') : e G T P Q ≤ 1 := by
  have : e G T P Q = ((P ×ˢ Q).filter fun q => Extra G T q.1 q.2).card := by
    rw [Finset.card_filter, Finset.sum_product]; rfl
  rw [this]
  refine Finset.card_le_one.2 fun q hq r hr => ?_
  simp only [Finset.mem_filter, Finset.mem_product] at hq hr
  obtain ⟨h1, h2⟩ := h _ hq.1.1 _ hq.1.2 _ hr.1.1 _ hr.1.2 hq.2 hr.2
  exact Prod.ext h1 h2

/-! ### What the absence of a ring of four gives -/

variable (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t)
include hN hT

/-- Two listed bases with two common rays are equal. -/
lemma two_common {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) {a b : V} (hab : a ≠ b) (as : a ∈ s)
    (bs : b ∈ s) (at' : a ∈ t) (bt : b ∈ t) : s = t := by
  obtain ⟨c, ac, bc, rfl⟩ := TakeOver.third (hT s hs) as bs hab
  obtain ⟨d, ad, bd, rfl⟩ := TakeOver.third (hT t ht) at' bt hab
  rcases hN c a d b ac.symm ad bd.symm bc with h | h
  · rw [h]
  · exact absurd h hab

/-- No extra pair between two bases with a common ray. -/
lemma meet {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) {z a b : V} (zs : z ∈ s) (zt : z ∈ t)
    (as : a ∈ s) (bt : b ∈ t) : ¬Extra G T a b := by
  intro h
  have az : a ≠ z := by rintro rfl; exact h.2 t ht zt bt
  have bz : b ≠ z := by rintro rfl; exact h.2 s hs as zs
  obtain ⟨c, zc, ac, e⟩ := TakeOver.third (hT s hs) zs as az.symm
  have zb : G.Adj b z := (hT t ht).isClique bt zt bz
  rcases hN c a b z ac.symm h.1 zb zc with h' | h'
  · exact h.2 s hs as (h' ▸ e.symm.subset (by simp))
  · exact az h'

/-- At most one extra pair between two bases without a common ray. -/
lemma unique {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) (hd : Disjoint s t) {a b a' b' : V}
    (as : a ∈ s) (bt : b ∈ t) (as' : a' ∈ s) (bt' : b' ∈ t) (h : Extra G T a b)
    (h' : Extra G T a' b') : a = a' ∧ b = b' := by
  have nst : ∀ {p q}, p ∈ s → q ∈ t → p ≠ q := fun hp hq => Finset.disjoint_iff_ne.1 hd _ hp _ hq
  by_cases haa : a = a'
  · subst haa
    refine ⟨rfl, by_contra fun hbb => ?_⟩
    obtain ⟨r, br, br', e⟩ := TakeOver.third (hT t ht) bt bt' hbb
    rcases hN a b r b' h.1 br br'.symm h'.1.symm with h2 | h2
    · exact nst as (e.symm.subset (by simp)) h2
    · exact hbb h2
  · exfalso
    have aa := (hT s hs).isClique as as' haa
    by_cases hbb : b = b'
    · subst hbb
      obtain ⟨r, ar, ar', e⟩ := TakeOver.third (hT s hs) as as' haa
      rcases hN b a r a' h.1.symm ar ar'.symm h'.1 with h2 | h2
      · exact nst (e.symm.subset (by simp)) bt h2.symm
      · exact haa h2
    · have bb := (hT t ht).isClique bt' bt (Ne.symm hbb)
      rcases hN a a' b' b aa h'.1 bb h.1.symm with h2 | h2
      · exact nst as bt' h2
      · exact nst as' bt h2

lemma e_base_le {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) :
    e G T s t ≤ if Disjoint s t then 1 else 0 := by
  split_ifs with hd
  · exact e_le_one fun a as b bt a' as' b' bt' h h' => unique hN hT hs ht hd as bt as' bt' h h'
  · obtain ⟨z, zs, zt⟩ := Finset.not_disjoint_iff.1 hd
    exact (e_zero fun a as b bt => meet hN hT hs ht zs zt as bt).le

/-! ### The star of `v` -/

/-- No extra pair inside the star. -/
lemma star_star {v a b : V} (ha : a = v ∨ a ∈ leaves T v) (hb : b = v ∨ b ∈ leaves T v)
    (hv : Covered T v) : ¬Extra G T a b := by
  have key : ∀ {c}, (c = v ∨ c ∈ leaves T v) → ∃ t ∈ T, v ∈ t ∧ c ∈ t := by
    rintro c (rfl | h)
    · obtain ⟨t, ht, h⟩ := hv; exact ⟨t, ht, h, h⟩
    · exact (mem_leaves.1 h).2
  obtain ⟨s, hs, vs, as⟩ := key ha
  obtain ⟨t, ht, vt, bt⟩ := key hb
  exact meet hN hT hs ht vs vt as bt

/-- A base away from `v` that meets the star has no extra pair with the star. -/
lemma star_meet {v z : V} {s o : Finset V} (hs : s ∈ T) (vs : v ∈ s) (ho : o ∈ T) (vo : v ∉ o)
    (zs : z ∈ s) (zo : z ∈ o) {a b : V} (ha : a = v ∨ a ∈ leaves T v) (hb : b ∈ o) :
    ¬Extra G T a b := by
  intro h
  rcases ha with rfl | ha
  · exact meet hN hT hs ho zs zo vs hb h
  obtain ⟨av, s', hs', vs', as'⟩ := mem_leaves.1 ha
  by_cases hbz : b = z
  · subst hbz; exact meet hN hT hs' hs vs' vs as' zs h
  · have zv : v ≠ z := by rintro rfl; exact vo zo
    rcases hN a v z b ((hT s' hs').isClique as' vs' av) ((hT s hs).isClique vs zs zv)
      ((hT o ho).isClique zo hb (Ne.symm hbz)) h.1.symm with h2 | h2
    · subst h2; exact h.2 o ho zo hb
    · subst h2; exact vo hb

/-- **One base away from `v`**: at most three extra pairs with the leaves, none if it has one with `v`,
and none at all if it meets the star. -/
lemma star_base {v : V} (hv : Covered T v) {o : Finset V} (ho : o ∈ T) (vo : v ∉ o) :
    e G T (leaves T v) o + 3 * e G T {v} o ≤ if ∀ s ∈ through T v, Disjoint s o then 3 else 0 := by
  split_ifs with hd
  · by_cases h : ∃ b ∈ o, Extra G T v b
    · obtain ⟨b, hb, hvb⟩ := h
      have h1 : e G T (leaves T v) o = 0 := e_zero fun a ha b' hb' h' => by
        obtain ⟨av, s, hs, vs, as⟩ := mem_leaves.1 ha
        exact av (unique hN hT hs ho (hd s (mem_through.2 ⟨hs, vs⟩)) vs hb as hb' hvb h').1.symm
      have h2 : e G T {v} o ≤ 1 := by
        obtain ⟨s, hs, vs⟩ := hv
        have := e_base_le hN hT hs ho
        rw [ite_eq_left (hd s (mem_through.2 ⟨hs, vs⟩))] at this
        exact (e_mono_left (Finset.singleton_subset_iff.2 vs)).trans this
      omega
    · push Not at h
      have h1 : e G T {v} o = 0 := e_zero fun a ha b hb => by
        rw [Finset.mem_singleton.1 ha]; exact h b hb
      have h2 : e G T (leaves T v) o ≤ o.card := by
        unfold e; rw [Finset.sum_comm, Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun b hb => ?_
        rw [← Finset.card_filter]
        refine Finset.card_le_one.2 fun a ha a' ha' => ?_
        obtain ⟨ha, e1⟩ := Finset.mem_filter.1 ha
        obtain ⟨ha', e2⟩ := Finset.mem_filter.1 ha'
        obtain ⟨av, s, hs, vs, as⟩ := mem_leaves.1 ha
        obtain ⟨av', s', hs', vs', as'⟩ := mem_leaves.1 ha'
        rcases hN v a b a' ((hT s hs).isClique vs as av.symm) e1.1 e2.1.symm
          ((hT s' hs').isClique as' vs' av') with h3 | h3
        · subst h3; exact absurd hb vo
        · exact h3
      rw [(hT o ho).card_eq] at h2
      omega
  · push Not at hd
    obtain ⟨s, hs, hd⟩ := hd
    obtain ⟨hs, vs⟩ := mem_through.1 hs
    obtain ⟨z, zs, zo⟩ := Finset.not_disjoint_iff.1 hd
    rw [e_zero fun a ha b hb => star_meet hN hT hs vs ho vo zs zo (Or.inr ha) hb,
      e_zero fun a ha b hb => star_meet hN hT hs vs ho vo zs zo
        (Or.inl (Finset.mem_singleton.1 ha)) hb]

/-- **The star against the rest** (any list of bases, any `v`): the extra pairs of the leaves, plus
three times those of `v`, are at most three per base that is disjoint from the star. -/
theorem star_out {v : V} (hv : Covered T v) :
    e G T (leaves T v) (out T v) + 3 * e G T {v} (out T v) ≤
      3 * (free T v).card := by
  have h1 := e_biUnion_right (G := G) (T := T) (leaves T v) (away T v)
  have h2 := e_biUnion_right (G := G) (T := T) {v} (away T v)
  have h3 := Finset.sum_le_sum fun o (ho : o ∈ away T v) =>
    star_base hN hT hv (mem_away.1 ho).1 (mem_away.1 ho).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul] at h3
  have h4 : (free T v).card * 3 = ((away T v).filter fun o => ∀ s ∈ through T v, Disjoint s o).card * 3 := by
    unfold free; congr!
  unfold out
  omega

/-- **Inside the rest**: at most two (ordered) pairs for two disjoint bases. -/
theorem out_out (v : V) : e G T (out T v) (out T v) ≤
    ((away T v ×ˢ away T v).filter fun q => Disjoint q.1 q.2).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine (e_biUnion_left _ _).trans (Finset.sum_le_sum fun o ho => ?_)
  refine (e_biUnion_right _ _).trans (Finset.sum_le_sum fun o' ho' => ?_)
  exact e_base_le hN hT (mem_away.1 ho).1 (mem_away.1 ho').1

omit hN hT in
/-- All covered rays: `v`, the leaves outside `out`, and `out`. -/
lemma cover {v : V} : T.biUnion id ⊆ {v} ∪ (leaves T v \ out T v) ∪ out T v := by
  intro w hw
  obtain ⟨t, ht, hw⟩ := Finset.mem_biUnion.1 hw
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff]
  by_cases h : w ∈ out T v
  · exact Or.inr h
  · by_cases hwv : w = v
    · exact Or.inl (Or.inl hwv)
    · refine Or.inl (Or.inr ⟨mem_leaves.2 ⟨hwv, t, ht, ?_, hw⟩, h⟩)
      by_contra hv; exact h (mem_out.2 ⟨t, ht, hv, hw⟩)

/-- The extra pairs of a part of the star, with all rays. -/
lemma star_all {v : V} (hv : Covered T v) {P : Finset V} (hP : ∀ a ∈ P, a = v ∨ a ∈ leaves T v) :
    e G T P (T.biUnion id) ≤ e G T P (out T v) := by
  refine (e_mono_right (cover (v := v))).trans ((e_union_right _ _ _).trans ?_)
  rw [e_zero (Q := {v} ∪ (leaves T v \ out T v)) fun a ha b hb => star_star hN hT (hP a ha) ?_ hv,
    zero_add]
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff] at hb
  exact hb.imp id And.left

omit hN hT in
/-- The extra pairs of the rays outside, with all rays. -/
lemma out_all (v : V) : e G T (out T v) (T.biUnion id) ≤
    e G T {v} (out T v) + e G T (leaves T v \ out T v) (out T v) + e G T (out T v) (out T v) := by
  refine (e_mono_right (cover (v := v))).trans ((e_union_right _ _ _).trans ?_)
  have := e_union_right (G := G) (T := T) (out T v) {v} (leaves T v \ out T v)
  rw [e_comm _ {v}, e_comm _ (leaves T v \ out T v)] at this
  omega

/-! ### Numbers of rays -/

omit hN in
/-- Leaves other than `x`, and rays outside other than `x`. -/
lemma card_leaves (v x : V) (hx : x ≠ v) : ((leaves T v).erase x).card +
    ((through T v).filter fun s => x ∈ s).card ≤ 2 * (through T v).card := by
  have h1 : (leaves T v).erase x ⊆ (through T v).biUnion fun s => (s.erase v).erase x := by
    intro w hw
    obtain ⟨wx, hw⟩ := Finset.mem_erase.1 hw
    obtain ⟨wv, t, ht, vt, wt⟩ := mem_leaves.1 hw
    exact Finset.mem_biUnion.2 ⟨t, mem_through.2 ⟨ht, vt⟩, by simp [*]⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  have h3 : ∑ s ∈ through T v, (((s.erase v).erase x).card + if x ∈ s then 1 else 0)
      = 2 * (through T v).card := by
    rw [Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, smul_eq_mul, mul_comm]
    intro s hs
    obtain ⟨hs, vs⟩ := mem_through.1 hs
    have h4 : (s.erase v).card = 2 := by rw [Finset.card_erase_of_mem vs, (hT s hs).card_eq]
    split_ifs with h
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hx, h⟩), h4]
    · rw [Finset.erase_eq_of_notMem (fun h' => h (Finset.mem_of_mem_erase h')), h4]
  rw [Finset.sum_add_distrib, ← Finset.card_filter] at h3
  omega

omit hN in
lemma card_out (v x : V) : ((out T v).erase x).card + ((away T v).filter fun s => x ∈ s).card
    ≤ 3 * (away T v).card := by
  have h1 : (out T v).erase x ⊆ (away T v).biUnion fun s => s.erase x := by
    intro w hw
    obtain ⟨wx, hw⟩ := Finset.mem_erase.1 hw
    obtain ⟨t, ht, vt, wt⟩ := mem_out.1 hw
    exact Finset.mem_biUnion.2 ⟨t, mem_away.2 ⟨ht, vt⟩, by simp [*]⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  have h3 : ∑ s ∈ away T v, ((s.erase x).card + if x ∈ s then 1 else 0)
      = 3 * (away T v).card := by
    rw [Finset.sum_congr rfl (g := fun _ => 3), Finset.sum_const, smul_eq_mul, mul_comm]
    intro s hs
    have h4 := (hT s (mem_away.1 hs).1).card_eq
    split_ifs with h
    · rw [Finset.card_erase_of_mem h, h4]
    · rw [Finset.erase_eq_of_notMem h, h4]
  rw [Finset.sum_add_distrib, ← Finset.card_filter] at h3
  omega

omit hN in
/-- Every ray counted with its number of bases: three per base. -/
lemma sum_through : ∑ w ∈ T.biUnion id, (through T w).card = 3 * T.card := by
  have : ∀ w, (through T w).card = ∑ t ∈ T, if w ∈ t then 1 else 0 := fun w => by
    rw [through, Finset.card_filter]
  rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_comm,
    Finset.sum_congr rfl (g := fun _ => 3), Finset.sum_const, smul_eq_mul, mul_comm]
  intro t ht
  rw [← Finset.card_filter, ← (hT t ht).card_eq]
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_biUnion, id]
  exact ⟨And.right, fun h => ⟨⟨t, ht, h⟩, h⟩⟩

omit hN hT in
lemma mem_union_iff {w : V} : w ∈ T.biUnion id ↔ Covered T w := by simp [Covered]

omit hN hT in
lemma through_pos {w : V} (h : w ∈ T.biUnion id) : 1 ≤ (through T w).card := by
  obtain ⟨t, ht, h⟩ := mem_union_iff.1 h
  exact Finset.card_pos.2 ⟨t, mem_through.2 ⟨ht, h⟩⟩

omit hN hT in
lemma shared_iff {w : V} : Shared T w ↔ 2 ≤ (through T w).card := by
  rw [show 2 ≤ (through T w).card ↔ 1 < (through T w).card from Iff.rfl, Finset.one_lt_card]
  simp only [Shared, mem_through]
  constructor
  · rintro ⟨s, hs, t, ht, h, a, b⟩; exact ⟨s, ⟨hs, a⟩, t, ⟨ht, b⟩, h⟩
  · rintro ⟨s, ⟨hs, a⟩, t, ⟨ht, b⟩, h⟩; exact ⟨s, hs, t, ht, h, a, b⟩

omit hN in
/-- **Eleven bases on at least 29 rays, `v` in at least four**: `v` is the only shared ray (and lies in at
most five), or `v` lies in four and there is exactly one more shared ray, in two bases. -/
lemma shapes (h11 : T.card = 11) (h29 : 29 ≤ (T.biUnion id).card) {v : V}
    (hv : 4 ≤ (through T v).card) :
    ((through T v).card ≤ 5 ∧ ∀ w, Shared T w → w = v) ∨
    ((through T v).card = 4 ∧ ∃ x, x ≠ v ∧ (through T x).card = 2 ∧ ∀ w, Shared T w → w = v ∨ w = x) := by
  have sum := sum_through hT
  rw [h11] at sum
  have cov : ∀ w, 1 ≤ (through T w).card → w ∈ T.biUnion id := fun w hw => by
    obtain ⟨t, ht⟩ := Finset.card_pos.1 hw
    exact mem_union_iff.2 ⟨t, mem_through.1 ht⟩
  have vU := cov v (by omega)
  have s1 := Finset.add_sum_erase _ (fun w => (through T w).card) vU
  have c1 := Finset.card_erase_of_mem vU
  have low : ∀ P ⊆ T.biUnion id, P.card ≤ ∑ w ∈ P, (through T w).card := fun P hP => by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun w hw => through_pos (hP hw)
  have l1 := low _ (Finset.erase_subset v _)
  beta_reduce at s1
  by_cases h : ∀ w, Shared T w → w = v
  · exact Or.inl ⟨by omega, h⟩
  · push Not at h
    obtain ⟨x, hx, xv⟩ := h
    have hx2 := shared_iff.1 hx
    have xU := Finset.mem_erase.2 ⟨xv, cov x (by omega)⟩
    have s2 := Finset.add_sum_erase _ (fun w => (through T w).card) xU
    have c2 := Finset.card_erase_of_mem xU
    have l2 := low _ ((Finset.erase_subset x _).trans (Finset.erase_subset v _))
    beta_reduce at s2
    refine Or.inr ⟨by omega, x, xv, by omega, fun w hw => ?_⟩
    by_contra hno
    push Not at hno
    have hw2 := shared_iff.1 hw
    have wU := Finset.mem_erase.2 ⟨hno.2, Finset.mem_erase.2 ⟨hno.1, cov w (by omega)⟩⟩
    have s3 := Finset.add_sum_erase _ (fun w => (through T w).card) wU
    have c3 := Finset.card_erase_of_mem wU
    have l3 := low _ ((Finset.erase_subset w _).trans
      ((Finset.erase_subset x _).trans (Finset.erase_subset v _)))
    beta_reduce at s3
    omega

omit hN hT in
lemma card_split (v : V) : (through T v).card + (away T v).card = T.card :=
  Finset.card_filter_add_card_filter_not _

/-! ### The numbers of rays that may beat -/

variable [Fintype V]

omit hN hT in
/-- A ray that is not shared is beaten only by extra neighbours. -/
lemma beaters_private {w : V} (h : ¬Shared T w) : beaters G T w ≤ e G T {w} (T.biUnion id) := by
  unfold beaters e
  rw [Finset.sum_singleton, ← Finset.card_filter]
  refine Finset.card_le_card fun u hu => ?_
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hu
  exact Finset.mem_filter.2 ⟨mem_union_iff.2 h2, h1, h3.resolve_right fun h' => h h'.1⟩

omit hN hT in
/-- If `x` is the only other shared ray, one more can beat `w`, and only if they share a base. -/
lemma beaters_shared {w x : V} (h : ∀ u, Shared T u → u = w ∨ u = x) :
    beaters G T w ≤ e G T {w} (T.biUnion id) + if ∃ t ∈ T, w ∈ t ∧ x ∈ t then 1 else 0 := by
  unfold beaters e
  rw [Finset.sum_singleton, ← Finset.card_filter]
  split_ifs with hx
  · refine (Finset.card_le_card (t := insert x ((T.biUnion id).filter (Extra G T w)))
      fun u hu => ?_).trans (Finset.card_insert_le _ _)
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hu
    rcases h3 with h3 | h3
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨mem_union_iff.2 h2, h1, h3⟩)
    · exact Finset.mem_insert.2 (Or.inl ((h u h3.2).resolve_left h1.ne'))
  · refine Finset.card_le_card fun u hu => ?_
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hu
    refine Finset.mem_filter.2 ⟨mem_union_iff.2 h2, h1, h3.elim id fun h3 t ht hw hu => ?_⟩
    rw [(h u h3.2).resolve_left h1.ne'] at hu
    exact hx ⟨t, ht, hw, hu⟩

end

end NoFourfold
