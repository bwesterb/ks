import TwoOmitted.Statement
import Mathlib.Tactic

/-!
# Section 1: the criterion
-/

set_option linter.unusedSectionVars false

open Classical
open TriangleRules (GraphUncolourable)

namespace TwoOmitted

variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : Finset (Finset V)} {c : V → Fin 3} {x y : V}

lemma Family.adj (hF : Family G B) {t : Finset V} (ht : t ∈ B) {u v : V} (hu : u ∈ t) (hv : v ∈ t) (h : u ≠ v) : G.Adj u v :=
  (hF.clique t ht).isClique hu hv h

lemma Family.card (hF : Family G B) {t : Finset V} (ht : t ∈ B) : t.card = 3 := (hF.clique t ht).card_eq

/-- The two other members of a basis. -/
lemma Family.others (hF : Family G B) {t : Finset V} (ht : t ∈ B) {u : V} (hu : u ∈ t) :
    ∃ v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ t = {u, v, w} := by
  have h : (t.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu, hF.card ht]
  obtain ⟨v, w, hvw, e⟩ := Finset.card_eq_two.1 h
  have hv : v ∈ t.erase u := by rw [e]; simp
  have hw : w ∈ t.erase u := by rw [e]; simp
  refine ⟨v, w, (Finset.ne_of_mem_erase hv).symm, (Finset.ne_of_mem_erase hw).symm, hvw, ?_⟩
  rw [← e, Finset.insert_erase hu]

/-- The third member of a basis. -/
lemma Family.other (hF : Family G B) {t : Finset V} (ht : t ∈ B) {u v : V} (hu : u ∈ t) (hv : v ∈ t) (h : u ≠ v) :
    ∃ w, u ≠ w ∧ v ≠ w ∧ t = {u, v, w} := by
  obtain ⟨a, b, h1, h2, h3, rfl⟩ := hF.others ht hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact absurd rfl h
  · exact ⟨b, h2, h3, rfl⟩
  · exact ⟨a, h1, h3.symm, by rw [Finset.pair_comm]⟩

/-- Two different rays lie in at most one common basis. -/
lemma Family.unique (hF : Family G B) {s t : Finset V} (hs : s ∈ B) (ht : t ∈ B) {u v : V} (h : u ≠ v) (us : u ∈ s) (vs : v ∈ s)
    (ut : u ∈ t) (vt : v ∈ t) : s = t := by
  obtain ⟨w, h1, h2, rfl⟩ := hF.other hs us vs h
  obtain ⟨w', h1', h2', rfl⟩ := hF.other ht ut vt h
  have := hF.thin u v w w' (hF.adj hs us vs h) (hF.adj hs us (by simp) h1) (hF.adj hs vs (by simp) h2) (hF.adj ht ut (by simp) h1')
    (hF.adj ht vt (by simp) h2')
  rw [this]

lemma mem_cls {i : Fin 3} {v : V} : v ∈ cls c x y i ↔ v ≠ x ∧ v ≠ y ∧ c v = i := Iff.rfl

lemma Proper.symm (h : Proper G c x y) : Proper G c y x := fun u v a b d e => h u v b a e d
lemma cls_comm (i : Fin 3) : cls c x y i = cls c y x i := by ext v; simp only [mem_cls]; tauto
lemma fails_comm {t : Finset V} {i : Fin 3} : Fails c x y t i ↔ Fails c y x t i := by unfold Fails; rw [cls_comm]

lemma Proper.indep (h : Proper G c x y) {i : Fin 3} {u v : V} (hu : u ∈ cls c x y i) (hv : v ∈ cls c x y i) : ¬G.Adj u v := fun a =>
  h u v hu.1 hu.2.1 hv.1 hv.2.1 a (hu.2.2.trans hv.2.2.symm)

lemma fin3 {a b d : Fin 3} (h1 : a ≠ b) (h2 : a ≠ d) (h3 : b ≠ d) (i : Fin 3) : i = a ∨ i = b ∨ i = d := by
  revert a b d i; decide

/-- No label fails at a basis without a hole. -/
lemma no_fail (hF : Family G B) (h : Proper G c x y) {t : Finset V} (ht : t ∈ B) (hx : x ∉ t) (hy : y ∉ t) (i : Fin 3) : ¬Fails c x y t i := by
  intro f
  obtain ⟨u, hu⟩ : t.Nonempty := Finset.card_pos.1 (by rw [hF.card ht]; norm_num)
  have ne : ∀ {v}, v ∈ t → v ≠ x ∧ v ≠ y := fun hv => ⟨fun e => hx (e ▸ hv), fun e => hy (e ▸ hv)⟩
  obtain ⟨v, w, h1, h2, h3, e⟩ := hF.others ht hu
  have hv : v ∈ t := by rw [e]; simp
  have hw : w ∈ t := by rw [e]; simp
  have k : ∀ {a b}, a ∈ t → b ∈ t → a ≠ b → c a ≠ c b := fun ha hb hab => h _ _ (ne ha).1 (ne ha).2 (ne hb).1 (ne hb).2 (hF.adj ht ha hb hab)
  have f' : ∀ {a}, a ∈ t → i ≠ c a := fun ha e => f _ ha ⟨(ne ha).1, (ne ha).2, e.symm⟩
  rcases fin3 (k hu hv h1) (k hu hw h2) (k hv hw h3) i with e | e | e
  exacts [f' hu e, f' hv e, f' hw e]

/-- At a basis with one hole: the two labels there are different and the third label is the one that fails. -/
lemma one_hole (hF : Family G B) (h : Proper G c x y) {t : Finset V} (ht : t ∈ B) (hx : x ∈ t) (hy : y ∉ t) :
    ∃ v w, x ≠ v ∧ x ≠ w ∧ v ≠ w ∧ v ≠ y ∧ w ≠ y ∧ t = {x, v, w} ∧ c v ≠ c w ∧ ∀ i, Fails c x y t i ↔ i ≠ c v ∧ i ≠ c w := by
  obtain ⟨v, w, h1, h2, h3, e⟩ := hF.others ht hx
  have hv : v ∈ t := by rw [e]; simp
  have hw : w ∈ t := by rw [e]; simp
  have vy : v ≠ y := fun e => hy (e ▸ hv)
  have wy : w ≠ y := fun e => hy (e ▸ hw)
  refine ⟨v, w, h1, h2, h3, vy, wy, e, h v w h1.symm vy h2.symm wy (hF.adj ht hv hw h3), fun i => ⟨fun f => ⟨fun k => ?_, fun k => ?_⟩, fun k z hz m => ?_⟩⟩
  · exact f v hv ⟨h1.symm, vy, k.symm⟩
  · exact f w hw ⟨h2.symm, wy, k.symm⟩
  · rw [e] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [m.1 rfl, k.1 m.2.2.symm, k.2 m.2.2.symm]

/-- At a basis with both holes: all labels but that of the third ray fail. -/
lemma two_holes (hF : Family G B) (hxy : x ≠ y) {t : Finset V} (ht : t ∈ B) (hx : x ∈ t) (hy : y ∈ t) :
    ∃ w, x ≠ w ∧ y ≠ w ∧ t = {x, y, w} ∧ ∀ i, Fails c x y t i ↔ i ≠ c w := by
  obtain ⟨w, h1, h2, e⟩ := hF.other ht hx hy hxy
  refine ⟨w, h1, h2, e, fun i => ⟨fun f k => f w (by rw [e]; simp) ⟨h1.symm, h2.symm, k.symm⟩, fun k z hz m => ?_⟩⟩
  rw [e] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  exacts [m.1 rfl, m.2.1 rfl, k m.2.2.symm]

/-- An independent set that meets every basis is a KS colouring. -/
lemma ks_of (hF : Family G B) {S : Set V} (h : ∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v) (h' : ∀ t ∈ B, ∃ v ∈ t, v ∈ S) : IsKSColouring G B S :=
  ⟨h, fun t ht => by
    obtain ⟨v, vt, vS⟩ := h' t ht
    refine ⟨v, ⟨vt, vS⟩, fun w hw => ?_⟩
    by_contra n
    exact h w hw.2 v vS (hF.adj ht hw.1 vt n)⟩

lemma uncol_iff (hF : Family G B) : GraphUncolourable G B ↔ ¬∃ S, IsKSColouring G B S := by
  constructor
  · rintro h ⟨S, h1, h2⟩
    obtain ⟨t, ht, n⟩ := h S h1
    obtain ⟨v, hv, -⟩ := h2 t ht
    exact n v hv.1 hv.2
  · intro h S hS
    by_contra n
    push Not at n
    exact h ⟨S, ks_of hF hS n⟩

lemma mem_filter_mult {t : Finset V} {u : V} : t ∈ B.filter (fun t => u ∈ t) ↔ t ∈ B ∧ u ∈ t := Finset.mem_filter

/-- **A hole that does not see a label**: some class extends, if the other hole has at most two bases. -/
lemma extends_of_unseen (hF : Family G B) (h : Proper G c x y) (hxy : x ≠ y) (ry : mult B y ≤ 2) {i : Fin 3} (hi : i ∉ seen G c x y x) :
    Extends G B c x y := by
  have hi : ∀ v ∈ cls c x y i, ¬G.Adj x v := by simpa [seen] using hi
  have hy : ∀ v, v ∈ ({x} : Set V) ↔ v = x := fun v => Iff.rfl
  let A : Fin 3 → Set V := fun j => if j = i then {x} else ∅
  -- a basis at which the class `j` with the hole misses
  by_contra n
  have bad : ∀ j, ∃ t ∈ B, ∀ v ∈ t, v ∉ cls c x y j ∪ A j := fun j => by
    by_contra m; push Not at m
    refine n ⟨j, A j, ?_, ks_of hF ?_ m⟩
    · intro v hv; simp only [A] at hv; split_ifs at hv
      · exact Or.inl hv
      · exact absurd hv (Set.notMem_empty _)
    · intro u hu v hv
      have e : ∀ {v}, v ∈ A j → j = i ∧ v = x := fun {v} hv => by
        simp only [A] at hv; split_ifs at hv with e
        · exact ⟨e, hv⟩
        · exact absurd hv (Set.notMem_empty _)
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact h.indep hu hv
      · obtain ⟨rfl, rfl⟩ := e hv; exact fun a => hi u hu a.symm
      · obtain ⟨rfl, rfl⟩ := e hu; exact hi v hv
      · rw [(e hu).2, (e hv).2]; exact G.irrefl
  choose f fB hf using bad
  have fy : ∀ j, y ∈ f j := fun j => by
    by_contra m
    by_cases hx : x ∈ f j
    · obtain ⟨v, w, h1, h2, h3, h4, h5, e, h6, h7⟩ := one_hole hF h (fB j) hx m
      have vt : v ∈ f j := by rw [e]; simp
      have wt : w ∈ f j := by rw [e]; simp
      have a := (h7 j).1 fun v hv k => hf j v hv (Or.inl k)
      have cv : c v ≠ i := fun k => hi v ⟨h1.symm, h4, k⟩ (hF.adj (fB j) hx vt h1)
      have cw : c w ≠ i := fun k => hi w ⟨h2.symm, h5, k⟩ (hF.adj (fB j) hx wt h2)
      have : j = i := by
        rcases fin3 h6 cv cw j with e | e | e
        exacts [absurd e a.1, absurd e a.2, e]
      exact hf j x hx (Or.inr (by simp [A, this]))
    · exact no_fail hF h (fB j) hx m j fun v hv k => hf j v hv (Or.inl k)
  -- two of the three labels miss at the same basis
  have inj : Function.Injective f := by
    intro j k e
    by_contra jk
    by_cases hx : x ∈ f j
    · obtain ⟨w, h1, h2, e1, h3⟩ := two_holes (c := c) hF hxy (fB j) hx (fy j)
      have a := (h3 j).1 fun v hv k => hf j v hv (Or.inl k)
      have b := (h3 k).1 fun v hv m => hf k v (e ▸ hv) (Or.inl m)
      have wt : w ∈ f j := by rw [e1]; simp
      have cw : c w ≠ i := fun k => hi w ⟨h1.symm, h2.symm, k⟩ (hF.adj (fB j) hx wt h1)
      have : j ≠ i := fun m => hf j x hx (Or.inr (by simp [A, m]))
      have : k ≠ i := fun m => hf k x (e ▸ hx) (Or.inr (by simp [A, m]))
      rcases fin3 jk a b i with m | m | m
      exacts [‹j ≠ i› m.symm, ‹k ≠ i› m.symm, cw m.symm]
    · obtain ⟨v, w, -, -, -, -, -, -, h6, h7⟩ := one_hole hF h.symm (fB j) (fy j) hx
      have a := (h7 j).1 (fails_comm.1 fun v hv k => hf j v hv (Or.inl k))
      have b := (h7 k).1 (fails_comm.1 fun v hv m => hf k v (e ▸ hv) (Or.inl m))
      rcases fin3 h6 a.1.symm a.2.symm k with m | m | m
      exacts [b.1 m, b.2 m, jk m.symm]
  have : 3 ≤ mult B y := by
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 3))) (t := B.filter fun t => y ∈ t) f
      (fun j _ => by simpa using ⟨fB j, fy j⟩) inj.injOn
    simpa [mult] using this
  omega

lemma seen_comm (u : V) : seen G c x y u = seen G c y x u := by unfold seen; simp only [cls_comm]

lemma Extends.symm (h : Extends G B c x y) : Extends G B c y x := by
  obtain ⟨i, A, hA, hS⟩ := h
  exact ⟨i, A, by rw [Set.pair_comm]; exact hA, by rw [cls_comm]; exact hS⟩

lemma lt_three {s : Finset (Fin 3)} : s.card < 3 ↔ ∃ i, i ∉ s := by
  have : s.card = 3 ↔ s = Finset.univ := by rw [← Finset.card_eq_iff_eq_univ]; simp
  have le := Finset.card_le_univ s
  rw [Fintype.card_fin] at le
  constructor
  · intro h; by_contra n; push Not at n
    have := this.2 (Finset.eq_univ_iff_forall.2 n); omega
  · rintro ⟨i, hi⟩
    have : s.card ≠ 3 := fun k => hi (by rw [this.1 k]; simp)
    omega

/-- **The criterion of section 1.** -/
theorem criterion (hF : Family G B) (h : Proper G c x y) (hxy : x ≠ y) (rx : mult B x ≤ 2) (ry : mult B y ≤ 2) :
    Extends G B c x y ↔ (∃ i, ∀ t ∈ B, ¬Fails c x y t i) ∨ (seen G c x y x).card < 3 ∨ (seen G c x y y).card < 3 := by
  constructor
  · rintro ⟨i, A, hA, h1, h2⟩
    by_contra n
    simp only [not_or, lt_three, not_exists, not_not, not_forall] at n
    obtain ⟨n1, n2, n3⟩ := n
    obtain ⟨t, ht, f⟩ := n1 i
    obtain ⟨v, ⟨vt, vS⟩, -⟩ := h2 t ht
    rcases vS with k | k
    · exact f v vt k
    · have s : i ∈ seen G c x y v := by rcases hA k with rfl | rfl; exacts [n2 i, n3 i]
      simp only [seen, Finset.mem_filter, Finset.mem_univ, true_and] at s
      obtain ⟨w, hw, a⟩ := s
      exact h1 v (Or.inr k) w (Or.inl hw) a
  · rintro (⟨i, hi⟩ | k | k)
    · refine ⟨i, ∅, Set.empty_subset _, ks_of hF ?_ ?_⟩
      · rw [Set.union_empty]; exact fun u hu v hv => h.indep hu hv
      · intro t ht
        have := hi t ht; unfold Fails at this; push Not at this
        obtain ⟨v, hv, k⟩ := this; exact ⟨v, hv, Or.inl k⟩
    · obtain ⟨i, hi⟩ := lt_three.1 k
      exact extends_of_unseen hF h hxy ry hi
    · obtain ⟨i, hi⟩ := lt_three.1 k
      exact (extends_of_unseen hF h.symm hxy.symm rx (by rwa [seen_comm] at hi)).symm

/-- What survives the test. -/
theorem survives_iff (hF : Family G B) (h : Proper G c x y) (hxy : x ≠ y) (rx : mult B x ≤ 2) (ry : mult B y ≤ 2) :
    ¬Extends G B c x y ↔ Survives G B c x y := by
  rw [criterion hF h hxy rx ry]
  simp only [not_or, lt_three, not_exists, not_not, not_forall, Survives, Finset.eq_univ_iff_forall, exists_prop]

lemma Proper.not_extends (hF : Family G B) (hU : GraphUncolourable G B) : ¬Extends G B c x y := fun ⟨_, _, _, hS⟩ =>
  (uncol_iff hF).1 hU ⟨_, hS⟩

/-- In an uncolourable family every label fails somewhere (no bound on `r`). -/
lemma all_fail (hU : GraphUncolourable G B) (h : Proper G c x y) (i : Fin 3) : ∃ t ∈ B, Fails c x y t i :=
  hU (cls c x y i) fun _ hu _ hv => h.indep hu hv

end TwoOmitted
