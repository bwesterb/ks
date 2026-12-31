import HeightSupports.Bounds
import Mathlib.Order.Preorder.Finite

/-!
# Section 2 of 056bc: all supports from the maximal independent sets

* `mem_visit`: the enumeration with pivots gives exactly the maximal independent sets (for any choice of pivots and any order of branching).
* `mem_propagate`: the downward passes compute the unions over all larger masks.
* `on_exact`, `off_exact`: the two records decide `CanSelect` for all rays and `CanOmit` for the rays occurring in the subfamily.
* `forbid_read`, `force_read`: so they give `i(v)`, and `j(v)` up to 8.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace HeightSupports

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-! ### The enumeration -/

/-- The closed neighbourhood of `i`. -/
def closed (i : V) : Finset V := {u | u = i ∨ H.Adj i u}

/-- **What a call has to find**: independent sets `R` of available vertices such that every other available or previously tried vertex has a neighbour in `R`. -/
def Rest (A P R : Finset V) : Prop := R ⊆ A ∧ (∀ a ∈ R, ∀ b ∈ R, ¬H.Adj a b) ∧ ∀ u ∈ A ∪ P, u ∈ R ∨ ∃ r ∈ R, H.Adj r u

/-- The loop over the branches: include `i` and discard its closed neighbourhood from both sets; afterwards move `i` to the tried set. -/
def loop (rec : Finset V → Finset V → Finset V → List (Finset V)) (C : Finset V) : List V → Finset V → Finset V → List (Finset V)
  | [], _, _ => []
  | i :: l, A, P => rec (insert i C) (A \ closed H i) (P \ closed H i) ++ loop rec C l (A.erase i) (insert i P)

/-- **The routine `visit`**: `C` chosen, `A` available, `P` previously tried; `pv` chooses the pivot, `br` lists the branches.  The first argument bounds the
depth. -/
def visit (pv : Finset V → V) (br : Finset V → List V) : ℕ → Finset V → Finset V → Finset V → List (Finset V)
  | 0, C, _, P => if P = ∅ then [C] else []
  | n + 1, C, A, P => if A = ∅ then (if P = ∅ then [C] else []) else loop H (visit pv br n) C (br (A ∩ closed H (pv (A ∪ P)))) A P

variable {H}

theorem mem_closed {i u : V} : u ∈ closed H i ↔ u = i ∨ H.Adj i u := by simp [closed]

theorem rest_empty {P R : Finset V} : Rest H ∅ P R ↔ P = ∅ ∧ R = ∅ := by
  constructor
  · rintro ⟨h1, -, h3⟩
    have hR := Finset.subset_empty.1 h1
    subst hR
    refine ⟨Finset.eq_empty_of_forall_notMem fun u hu => ?_, rfl⟩
    simpa using h3 u (by simp [hu])
  · rintro ⟨rfl, rfl⟩; exact ⟨le_rfl, by simp, by simp⟩

/-- Sets that contain `i`. -/
theorem rest_insert {A P R : Finset V} {i : V} (hA : i ∈ A) (hi : i ∉ R) : Rest H A P (insert i R) ↔ Rest H (A \ closed H i) (P \ closed H i) R := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a ha => ?_, fun a ha b hb => h2 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb), fun u hu => ?_⟩
    · refine Finset.mem_sdiff.2 ⟨h1 (Finset.mem_insert_of_mem ha), fun h => ?_⟩
      rcases mem_closed.1 h with rfl | h
      · exact hi ha
      · exact h2 i (Finset.mem_insert_self _ _) a (Finset.mem_insert_of_mem ha) h
    · have hc : u ∈ A ∪ P ∧ u ∉ closed H i := by
        simp only [Finset.mem_union, Finset.mem_sdiff] at hu ⊢; tauto
      rw [mem_closed, not_or] at hc
      rcases h3 u hc.1 with h | ⟨r, hr, h⟩
      · exact Or.inl ((Finset.mem_insert.1 h).resolve_left hc.2.1)
      · rcases Finset.mem_insert.1 hr with rfl | hr
        · exact absurd h hc.2.2
        · exact Or.inr ⟨r, hr, h⟩
  · rintro ⟨h1, h2, h3⟩
    have out : ∀ a ∈ R, ¬H.Adj i a := fun a ha h => (Finset.mem_sdiff.1 (h1 ha)).2 (mem_closed.2 (Or.inr h))
    refine ⟨Finset.insert_subset hA fun a ha => (Finset.mem_sdiff.1 (h1 ha)).1, ?_, fun u hu => ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact H.loopless.irrefl _ hab
      · exact out b hb' hab
      · exact out a ha' hab.symm
      · exact h2 a ha' b hb' hab
    · by_cases hc : u ∈ closed H i
      · rcases mem_closed.1 hc with rfl | h
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr ⟨i, Finset.mem_insert_self _ _, h⟩
      · rcases h3 u (by simp only [Finset.mem_union, Finset.mem_sdiff] at hu ⊢; tauto) with h | ⟨r, hr, h⟩
        · exact Or.inl (Finset.mem_insert_of_mem h)
        · exact Or.inr ⟨r, Finset.mem_insert_of_mem hr, h⟩

/-- Sets that do not contain `i`. -/
theorem rest_move {A P R : Finset V} {i : V} (hA : i ∈ A) (hi : i ∉ R) : Rest H A P R ↔ Rest H (A.erase i) (insert i P) R := by
  have e : A.erase i ∪ insert i P = A ∪ P := by
    ext u; by_cases h : u = i
    · subst h; simp [hA]
    · simp [h]
  unfold Rest
  rw [e]
  exact and_congr_left fun _ => ⟨fun h a ha => Finset.mem_erase.2 ⟨fun e => hi (e ▸ ha), h ha⟩, fun h => h.trans (Finset.erase_subset _ _)⟩

/-- **The pivot argument**: a set as in `Rest` contains a vertex of the closed neighbourhood of any one available or tried vertex. -/
theorem pivot {A P R : Finset V} (h : Rest H A P R) {p : V} (hp : p ∈ A ∪ P) : ∃ i ∈ A ∩ closed H p, i ∈ R := by
  rcases h.2.2 p hp with h1 | ⟨r, hr, h1⟩
  · exact ⟨p, Finset.mem_inter.2 ⟨h.1 h1, mem_closed.2 (Or.inl rfl)⟩, h1⟩
  · exact ⟨r, Finset.mem_inter.2 ⟨h.1 hr, mem_closed.2 (Or.inr h1.symm)⟩, hr⟩

theorem mem_loop {rec : Finset V → Finset V → Finset V → List (Finset V)} {n : ℕ}
    (hrec : ∀ C A P : Finset V, A.card ≤ n → ∀ S, S ∈ rec C A P ↔ ∃ R, Rest H A P R ∧ S = C ∪ R) (C : Finset V) :
    ∀ (l : List V) (A P : Finset V), l.Nodup → (∀ i ∈ l, i ∈ A) → A.card ≤ n + 1 → ∀ S, S ∈ loop H rec C l A P ↔ ∃ R, Rest H A P R ∧ S = C ∪ R ∧ ∃ i ∈ l, i ∈ R
  | [], A, P, _, _, _, S => by simp [loop]
  | i :: l, A, P, hl, hA, hn, S => by
      have hi := hA i (by simp)
      have hc : (A \ closed H i).card ≤ n := by
        have : A \ closed H i ⊂ A := (Finset.ssubset_iff_of_subset Finset.sdiff_subset).2
          ⟨i, hi, fun h => (Finset.mem_sdiff.1 h).2 (mem_closed.2 (Or.inl rfl))⟩
        have := Finset.card_lt_card this; omega
      have hl' := List.nodup_cons.1 hl
      have ih := mem_loop hrec C l (A.erase i) (insert i P) hl'.2 (fun j hj => Finset.mem_erase.2 ⟨fun e => hl'.1 (e ▸ hj), hA j (by simp [hj])⟩)
        (le_trans (Finset.card_le_card (Finset.erase_subset _ _)) hn) S
      rw [loop, List.mem_append, hrec _ _ _ hc, ih]
      constructor
      · rintro (⟨R, h1, rfl⟩ | ⟨R, h1, rfl, j, hj, hjR⟩)
        · have hiR : i ∉ R := fun h => (Finset.mem_sdiff.1 (h1.1 h)).2 (mem_closed.2 (Or.inl rfl))
          exact ⟨insert i R, (rest_insert hi hiR).2 h1, by rw [Finset.insert_union, Finset.union_insert], i, by simp, Finset.mem_insert_self _ _⟩
        · have hiR : i ∉ R := fun h => (Finset.mem_erase.1 (h1.1 h)).1 rfl
          exact ⟨R, (rest_move hi hiR).2 h1, rfl, j, by simp [hj], hjR⟩
      · rintro ⟨R, h1, rfl, j, hj, hjR⟩
        by_cases hiR : i ∈ R
        · left
          refine ⟨R.erase i, (rest_insert hi (Finset.notMem_erase _ _)).1 (by rwa [Finset.insert_erase hiR]), ?_⟩
          rw [Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hiR]
        · right
          refine ⟨R, (rest_move hi hiR).1 h1, rfl, j, ?_, hjR⟩
          rcases List.mem_cons.1 hj with rfl | hj
          · exact absurd hjR hiR
          · exact hj

/-- **The enumeration is right**: the call with `C`, `A`, `P` finds the sets `C ∪ R` with `R` as in `Rest`, and nothing else. -/
theorem mem_visit {pv : Finset V → V} {br : Finset V → List V} (hpv : ∀ s, s.Nonempty → pv s ∈ s) (hbr : ∀ s, (br s).Nodup ∧ ∀ i, i ∈ br s ↔ i ∈ s) :
    ∀ (n : ℕ) (C A P : Finset V), A.card ≤ n → ∀ S, S ∈ visit H pv br n C A P ↔ ∃ R, Rest H A P R ∧ S = C ∪ R := by
  have leaf : ∀ C P S : Finset V, S ∈ (if P = ∅ then [C] else []) ↔ ∃ R, Rest H ∅ P R ∧ S = C ∪ R := fun C P S => by
    simp only [rest_empty]
    split_ifs with h
    · simp [h]
    · simp [h]
  intro n
  induction n with
  | zero =>
    intro C A P hA S
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hA)]
    exact leaf C P S
  | succ n ih =>
    intro C A P hA S
    rw [visit]
    by_cases h : A = ∅
    · subst h; rw [ite_eq_left rfl]; exact leaf C P S
    · rw [ite_eq_right h, mem_loop ih C _ A P (hbr _).1 (fun i hi => (Finset.mem_inter.1 (((hbr _).2 i).1 hi)).1) hA]
      constructor
      · rintro ⟨R, h1, h2, -⟩; exact ⟨R, h1, h2⟩
      · rintro ⟨R, h1, h2⟩
        obtain ⟨i, hi, hiR⟩ := pivot h1 (hpv _ ((Finset.nonempty_iff_ne_empty.2 h).mono Finset.subset_union_left))
        exact ⟨R, h1, h2, i, ((hbr _).2 i).2 hi, hiR⟩

/-- A leaf without available vertices is maximal exactly when the tried set is empty. -/
theorem leaf_maximal {P R : Finset V} : Rest H ∅ P R → P = ∅ := fun h => (rest_empty.1 h).1

variable (H) in
/-- `R` is an independent set of active rays. -/
def IndepF (Act R : Finset V) : Prop := R ⊆ Act ∧ ∀ a ∈ R, ∀ b ∈ R, ¬H.Adj a b

/-- With nothing chosen and nothing tried, `Rest` is the usual notion: maximal among the independent sets of active rays. -/
theorem rest_iff_maximal {Act R : Finset V} : Rest H Act ∅ R ↔ Maximal (IndepF H Act) R := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun R' h4 h5 u hu => ?_⟩
    rcases h3 u (by simp [h4.1 hu]) with h | ⟨r, hr, h⟩
    · exact h
    · exact absurd h (h4.2 r (h5 hr) u hu)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun u hu => ?_⟩
    rw [Finset.union_empty] at hu
    by_contra hcon
    push Not at hcon
    refine hcon.1 (h3 ⟨Finset.insert_subset hu h1, ?_⟩ (Finset.subset_insert u R) (Finset.mem_insert_self _ _))
    intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
    · exact H.loopless.irrefl _ hab
    · exact hcon.2 b hb' hab.symm
    · exact hcon.2 a ha' hab
    · exact h2 a ha' b hb' hab

/-- **The first call lists exactly the maximal independent sets of active rays.** -/
theorem visit_maximal {pv : Finset V → V} {br : Finset V → List V} (hpv : ∀ s, s.Nonempty → pv s ∈ s) (hbr : ∀ s, (br s).Nodup ∧ ∀ i, i ∈ br s ↔ i ∈ s)
    (Act S : Finset V) : S ∈ visit H pv br Act.card ∅ Act ∅ ↔ Maximal (IndepF H Act) S := by
  rw [mem_visit hpv hbr _ _ _ _ le_rfl, ← rest_iff_maximal]
  constructor
  · rintro ⟨R, h, rfl⟩; rwa [Finset.empty_union]
  · intro h; exact ⟨S, h, by rw [Finset.empty_union]⟩

/-! ### Propagation to the submasks -/

/-- One pass, for the triple `b`: add the record of the mask with `b`. -/
def pass {β γ : Type} [DecidableEq β] (R : Finset β → Set γ) (b : β) : Finset β → Set γ := fun M => R M ∪ R (insert b M)

/-- All passes, one for each triple. -/
def propagate {β γ : Type} [DecidableEq β] (l : List β) (R : Finset β → Set γ) : Finset β → Set γ := l.foldl pass R

/-- **After the passes for `l` a mask has the union of the records of all masks that arise by adding members of `l`.** -/
theorem mem_propagate {β γ : Type} [DecidableEq β] (l : List β) : ∀ (R : Finset β → Set γ) (M : Finset β) (a : γ),
    a ∈ propagate l R M ↔ ∃ N, M ⊆ N ∧ (∀ b ∈ N, b ∉ M → b ∈ l) ∧ a ∈ R N := by
  induction l with
  | nil =>
    intro R M a
    constructor
    · intro h; exact ⟨M, le_rfl, fun b h1 h2 => absurd h1 h2, h⟩
    · rintro ⟨N, h1, h2, h3⟩
      have : N = M := Finset.Subset.antisymm (fun b hb => by by_contra h; simpa using h2 b hb h) h1
      rwa [this] at h3
  | cons b l ih =>
    intro R M a
    change a ∈ propagate l (pass R b) M ↔ _
    rw [ih]
    constructor
    · rintro ⟨N, h1, h2, h3 | h3⟩
      · exact ⟨N, h1, fun c c1 c2 => List.mem_cons_of_mem _ (h2 c c1 c2), h3⟩
      · refine ⟨insert b N, h1.trans (Finset.subset_insert _ _), fun c c1 c2 => ?_, h3⟩
        rcases Finset.mem_insert.1 c1 with rfl | c1
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h2 c c1 c2)
    · rintro ⟨N, h1, h2, h3⟩
      by_cases h : b ∈ N ∧ b ∉ M
      · refine ⟨N.erase b, fun c hc => Finset.mem_erase.2 ⟨fun e => h.2 (e ▸ hc), h1 hc⟩, fun c c1 c2 => ?_, Or.inr ?_⟩
        · obtain ⟨c3, c4⟩ := Finset.mem_erase.1 c1
          exact (List.mem_cons.1 (h2 c c4 c2)).resolve_left c3
        · rwa [Finset.insert_erase h.1]
      · refine ⟨N, h1, fun c c1 c2 => (List.mem_cons.1 (h2 c c1 c2)).resolve_left ?_, Or.inl h3⟩
        rintro rfl; exact h ⟨c1, c2⟩

/-! ### The records -/

/-- `M(S)`: the triples of `F` that `S` meets. -/
def mask (F : Finset (Finset V)) (S : Finset V) : Finset (Finset V) := {t ∈ F | (t ∩ S).Nonempty}

/-- The record of the selected rays: the union of the sets `S` of the list `L` with `M(S) = M`. -/
def onRec (F : Finset (Finset V)) (L : List (Finset V)) (M : Finset (Finset V)) : Set V := {v | ∃ S ∈ L, mask F S = M ∧ v ∈ S}

/-- The record of the omitted rays: the union of the active complements. -/
def offRec (F : Finset (Finset V)) (Act : Finset V) (L : List (Finset V)) (M : Finset (Finset V)) : Set V := {v | ∃ S ∈ L, mask F S = M ∧ v ∈ Act ∧ v ∉ S}

variable {F G : Finset (Finset V)} {Act : Finset V} {L : List (Finset V)}

theorem sub_mask (hG : G ⊆ F) (S : Finset V) : G ⊆ mask F S ↔ Meets G (S : Set V) := by
  constructor
  · intro h t ht
    obtain ⟨a, ha⟩ := (Finset.mem_filter.1 (h ht)).2
    exact ⟨a, (Finset.mem_inter.1 ha).1, (Finset.mem_inter.1 ha).2⟩
  · intro h t ht
    obtain ⟨a, a1, a2⟩ := h t ht
    exact Finset.mem_filter.2 ⟨hG ht, a, Finset.mem_inter.2 ⟨a1, a2⟩⟩

theorem mem_on (hG : G ⊆ F) (v : V) : v ∈ propagate F.toList (onRec F L) G ↔ ∃ S ∈ L, Meets G (S : Set V) ∧ v ∈ S := by
  rw [mem_propagate]
  constructor
  · rintro ⟨N, h1, -, S, h2, rfl, h3⟩; exact ⟨S, h2, (sub_mask hG S).1 h1, h3⟩
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨mask F S, (sub_mask hG S).2 h2, fun b hb _ => Finset.mem_toList.2 (Finset.mem_filter.1 hb).1, S, h1, rfl, h3⟩

theorem mem_off (hG : G ⊆ F) (v : V) : v ∈ propagate F.toList (offRec F Act L) G ↔ ∃ S ∈ L, Meets G (S : Set V) ∧ v ∈ Act ∧ v ∉ S := by
  rw [mem_propagate]
  constructor
  · rintro ⟨N, h1, -, S, h2, rfl, h3⟩; exact ⟨S, h2, (sub_mask hG S).1 h1, h3⟩
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨mask F S, (sub_mask hG S).2 h2, fun b hb _ => Finset.mem_toList.2 (Finset.mem_filter.1 hb).1, S, h1, rfl, h3⟩

/-- "Any independent set extends to a maximal one." -/
theorem extend {c : Set V} (hc : Indep H (Act : Set V) c) : ∃ S : Finset V, Maximal (IndepF H Act) S ∧ c ⊆ S := by
  classical
  have h : IndepF H Act c.toFinset := ⟨fun a ha => hc.1 (Set.mem_toFinset.1 ha), fun a ha b hb => hc.2 a (Set.mem_toFinset.1 ha) b (Set.mem_toFinset.1 hb)⟩
  obtain ⟨S, h1, h2⟩ := (Set.toFinite {R | IndepF H Act R}).exists_le_maximal h
  exact ⟨S, h2, fun a ha => h1 (Set.mem_toFinset.2 ha)⟩

theorem indep_of (S : Finset V) (h : Maximal (IndepF H Act) S) : Indep H (Act : Set V) (S : Set V) := ⟨fun _ ha => h.1.1 ha, h.1.2⟩

theorem Meets.mono {c d : Set V} (h : Meets G c) (hcd : c ⊆ d) : Meets G d := fun t ht => by
  obtain ⟨a, a1, a2⟩ := h t ht; exact ⟨a, a1, hcd a2⟩

section
variable (hL : ∀ S, S ∈ L ↔ Maximal (IndepF H Act) S)
include hL

/-- **The first record gives exactly the rays that can be selected.** -/
theorem on_exact (hG : G ⊆ F) (v : V) : v ∈ propagate F.toList (onRec F L) G ↔ CanSelect H (Act : Set V) G v := by
  rw [mem_on hG]
  constructor
  · rintro ⟨S, h1, h2, h3⟩; exact ⟨S, indep_of S ((hL S).1 h1), h2, h3⟩
  · rintro ⟨c, h1, h2, h3⟩
    obtain ⟨S, h4, h5⟩ := extend h1
    exact ⟨S, (hL S).2 h4, h2.mono h5, h5 h3⟩

/-- **The second record gives the exact omission test on the active rays occurring in the subfamily.**  Here the pairs inside the triples are used. -/
theorem off_exact (hf : Full H F) (hG : G ⊆ F) {v : V} (hv : v ∈ Act) (ho : ∃ t ∈ G, v ∈ t) :
    v ∈ propagate F.toList (offRec F Act L) G ↔ CanOmit H (Act : Set V) G v := by
  rw [mem_off hG]
  constructor
  · rintro ⟨S, h1, h2, -, h3⟩; exact ⟨S, indep_of S ((hL S).1 h1), h2, h3⟩
  · rintro ⟨c, h1, h2, h3⟩
    obtain ⟨S, h4, h5⟩ := extend h1
    refine ⟨S, (hL S).2 h4, h2.mono h5, hv, fun hvS => ?_⟩
    obtain ⟨t, ht, hvt⟩ := ho
    obtain ⟨m, m1, m2⟩ := h2 t ht
    exact h4.1.2 v hvS m (h5 m2) (hf t (hG ht) v hvt m m1 (by rintro rfl; exact h3 m2))

omit hL [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
/-- A ray outside the subfamily can be omitted if the subfamily can be met at all. -/
theorem omit_outside {S : Set V} {v : V} (ho : ∀ t ∈ G, v ∉ t) (hm : ∃ c, Indep H S c ∧ Meets G c) : CanOmit H S G v := by
  obtain ⟨c, c1, c2⟩ := hm
  refine ⟨c \ {v}, ⟨fun a ha => c1.1 ha.1, fun a ha b hb => c1.2 a ha.1 b hb.1⟩, fun t ht => ?_, by simp⟩
  obtain ⟨a, a1, a2⟩ := c2 t ht
  exact ⟨a, a1, a2, fun e => ho t ht (e ▸ a1)⟩

/-- **`i(v) ≤ k` is read off from the first record.** -/
theorem forbid_read (v : V) (k : ℕ) :
    forbidSize H (Act : Set V) F v ≤ k ↔ ∃ G, G ⊆ F ∧ G.card ≤ k ∧ v ∉ propagate F.toList (onRec F L) G := by
  constructor
  · intro h
    rcases forbidSize_cases (H := H) (S := (Act : Set V)) (F := F) v with e | ⟨G, h1, h2, e⟩
    · rw [e, top_le_iff] at h; exact absurd h (ENat.natCast_ne_top _)
    · exact ⟨G, h1, by rw [e] at h; exact_mod_cast h, fun h3 => h2 ((on_exact hL h1 v).1 h3)⟩
  · rintro ⟨G, h1, h2, h3⟩
    exact (forbidSize_le h1 fun h => h3 ((on_exact hL h1 v).2 h)).trans (by exact_mod_cast h2)

/-- **`j(v) ≤ k` is read off from the second record, for `k ≤ 8`**, if every subfamily of at most eight triples can be met (027c). -/
theorem force_read (hf : Full H F) (h8 : ∀ G ⊆ F, G.card ≤ 8 → ∃ c, Indep H (Act : Set V) c ∧ Meets G c) {v : V} (hv : v ∈ Act) {k : ℕ} (hk : k ≤ 8) :
    forceSize H (Act : Set V) F v ≤ k ↔ ∃ G, G ⊆ F ∧ G.card ≤ k ∧ (∃ t ∈ G, v ∈ t) ∧ v ∉ propagate F.toList (offRec F Act L) G := by
  constructor
  · intro h
    rcases forceSize_cases (H := H) (S := (Act : Set V)) (F := F) v with e | ⟨G, h1, h2, e⟩
    · rw [e, top_le_iff] at h; exact absurd h (ENat.natCast_ne_top _)
    · have hc : G.card ≤ k := by rw [e] at h; exact_mod_cast h
      have ho : ∃ t ∈ G, v ∈ t := by
        by_contra hcon
        push Not at hcon
        exact h2 (omit_outside hcon (h8 G h1 (hc.trans hk)))
      exact ⟨G, h1, hc, ho, fun h3 => h2 ((off_exact hL hf h1 hv ho).1 h3)⟩
  · rintro ⟨G, h1, h2, h3, h4⟩
    exact (forceSize_le h1 fun h => h4 ((off_exact hL hf h1 hv h3).2 h)).trans (by exact_mod_cast h2)

end

/-- **Section 2 for a realisation**: with the list that `visit` makes, the two records give all sizes `i(v)`, `j(v)` up to 8, and so all bounds of (1)
other than the trivial ones. -/
theorem all_supports {pv : Finset V → V} {br : Finset V → List V} (hpv : ∀ s, s.Nonempty → pv s ∈ s)
    (hbr : ∀ s, (br s).Nodup ∧ ∀ i, i ∈ br s ↔ i ∈ s) {x : V → E} {X : E} (h : Realises H (Act : Set V) F x X) (hf : Full H F) {v : V} (hv : v ∈ Act)
    {k : ℕ} (hk : k ≤ 8) :
    (forbidSize H (Act : Set V) F v ≤ k ↔ ∃ G, G ⊆ F ∧ G.card ≤ k ∧ v ∉ propagate F.toList (onRec F (visit H pv br Act.card ∅ Act ∅)) G) ∧
    (forceSize H (Act : Set V) F v ≤ k ↔
      ∃ G, G ⊆ F ∧ G.card ≤ k ∧ (∃ t ∈ G, v ∈ t) ∧ v ∉ propagate F.toList (offRec F Act (visit H pv br Act.card ∅ Act ∅)) G) :=
  ⟨forbid_read (visit_maximal hpv hbr Act) v k, force_read (visit_maximal hpv hbr Act) hf (fun _ hG => can_meet h hG) hv hk⟩

end HeightSupports
