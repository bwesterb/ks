import JoinedStars.Single
import NoFourfold.Main
import BowTies.General

/-!
# The parts of two joined stars, and the extra pairs between them (math-model 023b, "Geometry and counting")

`StarAt T v l l'`: the listed bases through `v` are `{v, l i, l' i}`, `i = 0, 1, 2`.  In `Conf` the base number 0
of both stars is the common one, `{v, w, y}`.  `ed a o`: number of extra pairs between the ray `a` and
the base `o`.
-/

open scoped InnerProductSpace

namespace JoinedStars

open Classical TriangleRules
open NoFourfold
open PatternRule (dir)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The listed bases through `v`, numbered, with the two mates of `v` in each. -/
structure StarAt (T : Finset (Finset V)) (v : V) (l l' : Fin 3 → V) : Prop where
  mem : ∀ i, ({v, l i, l' i} : Finset V) ∈ T
  all : ∀ t ∈ T, v ∈ t → ∃ i, t = {v, l i, l' i}
  inj : ∀ i j, ({v, l i, l' i} : Finset V) = {v, l j, l' j} → i = j
  ne : ∀ i, v ≠ l i
  ne' : ∀ i, v ≠ l' i
  mates : ∀ i, l i ≠ l' i

/-- Two joined stars with all rays named. -/
structure Conf (x : V → E) (T : Finset (Finset V)) (v w y : V) (l l' m m' : Fin 3 → V) : Prop where
  rays : BowTies.IsRays x
  base : ∀ t ∈ T, (orthGraph x).IsNClique 3 t
  sv : StarAt T v l l'
  sw : StarAt T w m m'
  l0 : l 0 = w
  l0' : l' 0 = y
  m0 : m 0 = v
  m0' : m' 0 = y
  only : ∀ u, Shared T u → u = v ∨ u = w
  six : (loose T v w).card = 6

section Build
variable {v w y : V}

lemma exact (h : IsJoinedStars x T v w y) : (through T v).card = 3 ∧ (through T w).card = 3 ∧
    ∀ u, Shared T u → u = v ∨ u = w := by
  have sum := sum_through h.base
  rw [h.eleven] at sum
  have cov : ∀ w, 1 ≤ (through T w).card → w ∈ T.biUnion id := fun w hw => by
    obtain ⟨t, ht⟩ := Finset.card_pos.1 hw
    exact mem_union_iff.2 ⟨t, mem_through.1 ht⟩
  have low : ∀ P ⊆ T.biUnion id, P.card ≤ ∑ w ∈ P, (through T w).card := fun P hP => by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun w hw => through_pos (hP hw)
  have a1 := h.three₁; have a2 := h.three₂; have a3 := h.cover
  have vU := cov v (by omega)
  have wU := Finset.mem_erase.2 ⟨h.ne.symm, cov w (by omega)⟩
  have s1 := Finset.add_sum_erase _ (fun w => (through T w).card) vU
  have s2 := Finset.add_sum_erase _ (fun w => (through T w).card) wU
  have c1 := Finset.card_erase_of_mem vU
  have c2 := Finset.card_erase_of_mem wU
  have l2 := low _ ((Finset.erase_subset w _).trans (Finset.erase_subset v _))
  beta_reduce at s1 s2
  refine ⟨by omega, by omega, fun u hu => ?_⟩
  by_contra hno
  push Not at hno
  have hu2 := shared_iff.1 hu
  have uU := Finset.mem_erase.2 ⟨hno.2, Finset.mem_erase.2 ⟨hno.1, cov u (by omega)⟩⟩
  have s3 := Finset.add_sum_erase _ (fun w => (through T w).card) uU
  have c3 := Finset.card_erase_of_mem uU
  have l3 := low _ ((Finset.erase_subset u _).trans ((Finset.erase_subset w _).trans (Finset.erase_subset v _)))
  beta_reduce at s3
  omega

lemma star_of (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (h3 : (through T v).card = 3)
    (h0 : ({v, w, y} : Finset V) ∈ T) (vw : v ≠ w) (vy : v ≠ y) (wy : w ≠ y) :
    ∃ l l' : Fin 3 → V, StarAt T v l l' ∧ l 0 = w ∧ l' 0 = y := by
  have m0 : ({v, w, y} : Finset V) ∈ through T v := mem_through.2 ⟨h0, by simp⟩
  have c := Finset.card_erase_of_mem m0
  rw [h3] at c
  obtain ⟨s, t, hst, e⟩ := Finset.card_eq_two.1 c
  have hs : s ∈ (through T v).erase {v, w, y} := by rw [e]; simp
  have ht : t ∈ (through T v).erase {v, w, y} := by rw [e]; simp
  obtain ⟨s0, hs⟩ := Finset.mem_erase.1 hs
  obtain ⟨t0, ht⟩ := Finset.mem_erase.1 ht
  obtain ⟨hs, vs⟩ := mem_through.1 hs
  obtain ⟨ht, vt⟩ := mem_through.1 ht
  obtain ⟨a, a', h1, h2, h3', es⟩ := TakeOver.others (hT s hs) vs
  obtain ⟨b, b', k1, k2, k3, et⟩ := TakeOver.others (hT t ht) vt
  have E0 : ∀ i : Fin 3, ({v, ![w, a, b] i, ![y, a', b'] i} : Finset V) = ![{v, w, y}, s, t] i := by
    intro i; fin_cases i
    · rfl
    · exact es.symm
    · exact et.symm
  refine ⟨![w, a, b], ![y, a', b'], ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro i; rw [E0]; fin_cases i
    exacts [h0, hs, ht]
  · intro r hr vr
    have : r ∈ insert ({v, w, y} : Finset V) ({s, t} : Finset (Finset V)) := by
      rw [← e, Finset.insert_erase m0]; exact mem_through.2 ⟨hr, vr⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact ⟨0, (E0 0).symm⟩
    · exact ⟨1, (E0 1).symm⟩
    · exact ⟨2, (E0 2).symm⟩
  · intro i j hij
    rw [E0, E0] at hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i
    exacts [vw, h1.ne, k1.ne]
  · intro i; fin_cases i
    exacts [vy, h2.ne, k2.ne]
  · intro i; fin_cases i
    exacts [wy, h3'.ne, k3.ne]

theorem conf_of (h : IsJoinedStars x T v w y) : ∃ l l' m m', Conf x T v w y l l' m m' := by
  obtain ⟨a1, a2, only⟩ := exact h
  have c3 := (h.base _ h.common).card_eq
  have vw := h.ne
  have vy : v ≠ y := by
    rintro rfl
    have : ({v, w, v} : Finset V) = {v, w} := by ext; simp; tauto
    rw [this] at c3; have := Finset.card_le_two (a := v) (b := w); omega
  have wy : w ≠ y := by
    rintro rfl
    have : ({v, w, w} : Finset V) = {v, w} := by ext; simp
    rw [this] at c3; have := Finset.card_le_two (a := v) (b := w); omega
  obtain ⟨l, l', s1, e1, e2⟩ := star_of h.base a1 h.common vw vy wy
  have h0 : ({w, v, y} : Finset V) ∈ T := by
    rw [show ({w, v, y} : Finset V) = {v, w, y} by ext; simp; tauto]; exact h.common
  obtain ⟨m, m', s2, e3, e4⟩ := star_of h.base a2 h0 vw.symm wy vy
  refine ⟨l, l', m, m', h.rays, h.base, s1, s2, e1, e2, e3, e4, only, ?_⟩
  have e : T = (through T v ∪ through T w) ∪ loose T v w := by
    ext t; simp only [through, loose, Finset.mem_union, Finset.mem_filter]; tauto
  have d2 : Disjoint (through T v ∪ through T w) (loose T v w) := by
    refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 h2
    rcases Finset.mem_union.1 h1 with h1 | h1
    exacts [h3 (mem_through.1 h1).2, h4 (mem_through.1 h1).2]
  have i1 : through T v ∩ through T w = {{v, w, y}} := by
    ext t
    simp only [Finset.mem_inter, mem_through, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨ht, vt⟩, -, wt⟩
      exact two_common (noSquare h.rays) h.base ht h.common vw vt wt (by simp) (by simp)
    · rintro rfl; exact ⟨⟨h.common, by simp⟩, h.common, by simp⟩
  have c := congrArg Finset.card e
  have c' := Finset.card_union_add_card_inter (through T v) (through T w)
  rw [i1, Finset.card_singleton] at c'
  rw [Finset.card_union_of_disjoint d2, h.eleven] at c
  omega
end Build

/-! ### Extra pairs -/

/-- The number of extra pairs of `a` with rays of `o`. -/
noncomputable def ed (x : V → E) (T : Finset (Finset V)) (a : V) (o : Finset V) : ℕ :=
  e (orthGraph x) T {a} o

lemma e_eq_sum (P Q : Finset V) : e (orthGraph x) T P Q = ∑ a ∈ P, ed x T a Q := by
  unfold ed e; simp

lemma ed_pos {a : V} {o : Finset V} : 1 ≤ ed x T a o ↔ ∃ b ∈ o, Extra (orthGraph x) T a b := by
  unfold ed e; rw [Finset.sum_singleton, ← Finset.card_filter]
  exact ⟨fun h => by
    obtain ⟨b, hb⟩ := Finset.card_pos.1 h
    exact ⟨b, (Finset.mem_filter.1 hb).1, (Finset.mem_filter.1 hb).2⟩,
    fun ⟨b, hb, hab⟩ => Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨hb, hab⟩⟩⟩

lemma ed_union (a : V) (P Q : Finset V) : ed x T a (P ∪ Q) ≤ ed x T a P + ed x T a Q := e_union_right _ _ _

lemma ed_biUnion (a : V) (O : Finset (Finset V)) : ed x T a (O.biUnion id) ≤ ∑ o ∈ O, ed x T a o :=
  e_biUnion_right _ _

lemma sum_ed_comm (P Q : Finset V) : ∑ a ∈ P, ed x T a Q = ∑ b ∈ Q, ed x T b P := by
  rw [← e_eq_sum, ← e_eq_sum, e_comm]

namespace Conf
variable {v w y : V} {l l' m m' : Fin 3 → V} (h : Conf x T v w y l l' m m')
include h

lemma swap : Conf x T w v y m m' l l' :=
  ⟨h.rays, h.base, h.sw, h.sv, h.m0, h.m0', h.l0, h.l0', fun u hu => (h.only u hu).symm, by
    rw [← h.six]; congr 1; unfold loose; exact Finset.filter_congr fun t _ => and_comm⟩

lemma ns : NoSquare (orthGraph x) := noSquare h.rays
lemma pos : TakeOver.Position (orthGraph x) x := position h.rays

lemma adj₁ (i : Fin 3) : (orthGraph x).Adj v (l i) :=
  (h.base _ (h.sv.mem i)).isClique (by simp) (by simp) (h.sv.ne i)
lemma adj₂ (i : Fin 3) : (orthGraph x).Adj v (l' i) :=
  (h.base _ (h.sv.mem i)).isClique (by simp) (by simp) (h.sv.ne' i)
lemma adj₃ (i : Fin 3) : (orthGraph x).Adj (l i) (l' i) :=
  (h.base _ (h.sv.mem i)).isClique (by simp) (by simp) (h.sv.mates i)

lemma cov : Covered T v := ⟨_, h.sv.mem 0, by simp⟩

lemma vw : v ≠ w := by have := h.sv.ne 0; rwa [h.l0] at this
lemma vy : v ≠ y := by have := h.sv.ne' 0; rwa [h.l0'] at this
lemma wy : w ≠ y := by have := h.sv.mates 0; rwa [h.l0, h.l0'] at this
lemma common : ({v, w, y} : Finset V) ∈ T := by have := h.sv.mem 0; rwa [h.l0, h.l0'] at this

omit h in
lemma mem_loose {o : Finset V} : o ∈ loose T v w ↔ o ∈ T ∧ v ∉ o ∧ w ∉ o := Finset.mem_filter

/-- A leaf lies in one base only, unless it is `w`. -/
lemma leaf_one {i : Fin 3} {a : V} (ha : a = l i ∨ a = l' i) (aw : a ≠ w) {t : Finset V} (ht : t ∈ T)
    (hat : a ∈ t) : t = {v, l i, l' i} := by
  have av : a ≠ v := by
    rcases ha with rfl | rfl
    exacts [(h.sv.ne i).symm, (h.sv.ne' i).symm]
  by_contra hne
  exact (h.only a ⟨t, ht, _, h.sv.mem i, hne, hat, by rcases ha with rfl | rfl <;> simp⟩).elim av aw

/-- Loose bases contain no ray of the stars. -/
lemma not_leaf {i : Fin 3} {a : V} (ha : a = l i ∨ a = l' i) {o : Finset V} (ho : o ∈ loose T v w) : a ∉ o := by
  intro hao
  obtain ⟨ho, vo, wo⟩ := mem_loose.1 ho
  have := h.leaf_one ha (by rintro rfl; exact wo hao) ho hao
  exact vo (by rw [this]; simp)

lemma loose_ne {o o' : Finset V} (ho : o ∈ loose T v w) (ho' : o' ∈ loose T v w) (hne : o ≠ o') :
    Disjoint o o' := by
  refine Finset.disjoint_left.2 fun u us ut => ?_
  obtain ⟨h1, h2, h3⟩ := mem_loose.1 ho
  obtain ⟨h1', -, -⟩ := mem_loose.1 ho'
  rcases h.only u ⟨o, h1, o', h1', hne, us, ut⟩ with rfl | rfl
  exacts [h2 us, h3 us]

/-- **One loose base and one base of the star**: at most one extra pair. -/
lemma rule (i : Fin 3) {o : Finset V} (ho : o ∈ loose T v w) :
    ed x T v o + (ed x T (l i) o + ed x T (l' i) o) ≤ 1 := by
  have k := e_base_le h.ns h.base (h.sv.mem i) (mem_loose.1 ho).1
  rw [e_eq_sum, Finset.sum_insert (by simp [h.sv.ne i, h.sv.ne' i]), Finset.sum_pair (h.sv.mates i)] at k
  exact k.trans (by split_ifs <;> norm_num)

/-- The rays of the stars. -/
noncomputable def starRays (v w : V) (l l' m m' : Fin 3 → V) : Finset V :=
  {v} ∪ Finset.univ.image l ∪ Finset.univ.image l' ∪ ({w} ∪ Finset.univ.image m ∪ Finset.univ.image m')

/-- No extra pair inside the two stars. -/
lemma inner_none {a b : V} (ha : a ∈ starRays v w l l' m m') (hb : b ∈ starRays v w l l' m m') :
    ¬Extra (orthGraph x) T a b := by
  have lv : ∀ {c}, c ∈ ({v} ∪ Finset.univ.image l ∪ Finset.univ.image l' : Finset V) →
      c = v ∨ c ∈ leaves T v := by
    intro c hc
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hc
    rcases hc with (rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (mem_leaves.2 ⟨(h.sv.ne i).symm, _, h.sv.mem i, by simp, by simp⟩)
    · exact Or.inr (mem_leaves.2 ⟨(h.sv.ne' i).symm, _, h.sv.mem i, by simp, by simp⟩)
  have lw : ∀ {c}, c ∈ ({w} ∪ Finset.univ.image m ∪ Finset.univ.image m' : Finset V) →
      c = w ∨ c ∈ leaves T w := by
    intro c hc
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hc
    rcases hc with (rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (mem_leaves.2 ⟨(h.sw.ne i).symm, _, h.sw.mem i, by simp, by simp⟩)
    · exact Or.inr (mem_leaves.2 ⟨(h.sw.ne' i).symm, _, h.sw.mem i, by simp, by simp⟩)
  have vw' : v ∈ leaves T w := mem_leaves.2 ⟨h.vw, _, h.common, by simp, by simp⟩
  have wv' : w ∈ leaves T v := mem_leaves.2 ⟨h.vw.symm, _, h.common, by simp, by simp⟩
  have cross : ∀ {a b}, (a = v ∨ a ∈ leaves T v) → (b = w ∨ b ∈ leaves T w) → ¬Extra (orthGraph x) T a b := by
    intro a b ha hb hab
    by_cases aw : a = w
    · exact star_star h.ns h.base (Or.inl aw) hb h.swap.cov hab
    by_cases av : a = v
    · exact star_star h.ns h.base (Or.inr (av ▸ vw')) hb h.swap.cov hab
    by_cases bv : b = v
    · exact star_star h.ns h.base ha (Or.inl bv) h.cov hab
    by_cases bw : b = w
    · exact star_star h.ns h.base ha (Or.inr (bw ▸ wv')) h.cov hab
    obtain ⟨-, s, hs, vs, as⟩ := mem_leaves.1 (ha.resolve_left av)
    obtain ⟨-, t, ht, wt, bt⟩ := mem_leaves.1 (hb.resolve_left bw)
    rcases h.ns a b w v hab.1 ((h.base t ht).isClique bt wt bw)
      ((h.base _ h.common).isClique (by simp) (by simp) h.vw.symm)
      ((h.base s hs).isClique vs as (Ne.symm av)) with k | k
    exacts [aw k, bv k]
  rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
  · exact star_star h.ns h.base (lv ha) (lv hb) h.cov
  · exact cross (lv ha) (lw hb)
  · exact fun hab => cross (lv hb) (lw ha) hab.symm
  · exact star_star h.ns h.base (lw ha) (lw hb) h.swap.cov

/-- All covered rays. -/
lemma cover : T.biUnion id ⊆ starRays v w l l' m m' ∪ (loose T v w).biUnion id := by
  intro u hu
  obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.1 hu
  simp only [id] at hu
  unfold starRays
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_biUnion, id]
  by_cases vt : v ∈ t
  · obtain ⟨i, rfl⟩ := h.sv.all t ht vt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
  · by_cases wt : w ∈ t
    · obtain ⟨i, rfl⟩ := h.sw.all t ht wt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl (Or.inr (Or.inl (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨i, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inr ⟨i, rfl⟩))
    · exact Or.inr ⟨t, mem_loose.2 ⟨ht, vt, wt⟩, hu⟩

/-- The degree of a ray. -/
lemma deg_star {a : V} (ha : a ∈ starRays v w l l' m m') :
    ed x T a (T.biUnion id) ≤ ∑ o ∈ loose T v w, ed x T a o := by
  refine (e_mono_right h.cover).trans ((ed_union a _ _).trans ?_)
  have : ed x T a (starRays v w l l' m m') = 0 := e_zero fun b hb c hc => by
    rw [Finset.mem_singleton.1 hb]; exact h.inner_none ha hc
  rw [this, zero_add]; exact ed_biUnion _ _

omit h in
/-- A sum over all rays of the stars, each named once. -/
lemma sum_star {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {g : V → M}
    (hg : ∀ u, 0 ≤ g u) (e1 : l 0 = w) (e2 : l' 0 = y) (e3 : m 0 = v) (e4 : m' 0 = y) :
    ∑ u ∈ starRays v w l l' m m', g u ≤ g v + g w + g y + (g (l 1) + g (l' 1) + (g (l 2) + g (l' 2))) +
      (g (m 1) + g (m' 1) + (g (m 2) + g (m' 2))) := by
  have sub : starRays v w l l' m m' ⊆
      ({v, w, y} ∪ {l 1, l' 1, l 2, l' 2}) ∪ ({m 1, m' 1, m 2, m' 2} : Finset V) := by
    intro u hu
    unfold starRays at hu
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and,
      Fin.exists_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false,
      e1, e2, e3, e4] at hu
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have u1 : ∀ P Q : Finset V, ∑ u ∈ P ∪ Q, g u ≤ ∑ u ∈ P, g u + ∑ u ∈ Q, g u := fun P Q => by
    rw [← Finset.sum_union_inter]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hg _)
  have u2 : ∀ a (Q : Finset V), ∑ u ∈ insert a Q, g u ≤ g a + ∑ u ∈ Q, g u := fun a Q => by
    by_cases ha : a ∈ Q
    · rw [Finset.insert_eq_of_mem ha]; exact le_add_of_nonneg_left (hg a)
    · rw [Finset.sum_insert ha]
  have three : ∀ a b c, ∑ u ∈ ({a, b, c} : Finset V), g u ≤ g a + g b + g c := fun a b c => by
    refine (u2 _ _).trans ?_
    rw [add_assoc]; refine add_le_add_right ((u2 _ _).trans ?_) _
    rw [Finset.sum_singleton]
  have four : ∀ a b c d, ∑ u ∈ ({a, b, c, d} : Finset V), g u ≤ g a + g b + (g c + g d) := fun a b c d => by
    refine (u2 _ _).trans ?_
    rw [add_assoc, ← add_assoc (g b)]; exact add_le_add_right (three _ _ _) _
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => hg _).trans ((u1 _ _).trans ?_)
  exact add_le_add ((u1 _ _).trans (add_le_add (three _ _ _) (four _ _ _ _))) (four _ _ _ _)

end Conf

end JoinedStars
