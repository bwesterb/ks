import TwelveUnknown.Bridge
import TwelveUnknown.Nine
import OppositeSlots.Main

/-! # One step: some unknown rays of a component become known (072g sections 1, 3, 5; 072h section 2) -/

open scoped InnerProductSpace
open TriangleRules BowTies LinearRelations OneOffPlanes OneCut

namespace TwelveUnknown

variable {V : Type} {x y : V → E} {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {U : Set V} {n : ℕ}

/-- `k` rays (or more) for a field extension of degree at most `n`: the steps that are used (072g, section 6). -/
def Pays (k n : ℕ) : Prop := (3 ≤ k ∧ n ≤ 2) ∨ (5 ≤ k ∧ n ≤ 4) ∨ (9 ≤ k ∧ n ≤ 16)

theorem partField_id (y : V → E) (C : Set V) : LinkedWings.DegreeAtMost K b n (y '' C) ↔
    K.relfinrank (OneOffPlanes.partField K b y C) ≠ 0 ∧ K.relfinrank (OneOffPlanes.partField K b y C) ≤ n := by
  have : OneOffPlanes.partField K b id (y '' C) = OneOffPlanes.partField K b y C := by
    unfold OneOffPlanes.partField; congr 2; ext r
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, i, j, h⟩; exact ⟨w, hw, i, j, h⟩
    · rintro ⟨w, hw, i, j, h⟩; exact ⟨_, ⟨w, hw, rfl⟩, i, j, h⟩
  rw [LinkedWings.DegreeAtMost, this]

/-! ### A component is an island -/

theorem comp_island (hG : GramIn K b) (nc : NoCollision x) (hy : RealEmbeddings.Assignment x y) (v₀ : V) :
    Island K b x y (component x (kRays K b y) v₀) := by
  refine ⟨fun v hv => show v ∉ kRays K b y from component_sub hv, fun v hv q hq a => ?_⟩
  by_contra h
  exact hq (component_adj hv h a)

theorem comp_conn {S : Set V} {v₀ : V} (h : v₀ ∉ S) : (inner' x (component x S v₀)).Connected := by
  have h0 : v₀ ∈ component x S v₀ := component_self h
  have H : ∀ w ∈ component x S v₀, ∃ hw : w ∈ component x S v₀, (inner' x (component x S v₀)).Reachable ⟨v₀, h0⟩ ⟨w, hw⟩ :=
    component_induct (Q := fun w => ∃ hw : w ∈ component x S v₀, (inner' x (component x S v₀)).Reachable ⟨v₀, h0⟩ ⟨w, hw⟩) ⟨h0, .rfl⟩
      fun p hp q hq a ⟨_, hr⟩ => ⟨hq, hr.trans (SimpleGraph.Adj.reachable (G := inner' x (component x S v₀)) (u := ⟨p, hp⟩) (v := ⟨q, hq⟩) a)⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨⟨v₀, h0⟩, fun w => (H w w.2).2⟩

theorem Island.outside (hG : GramIn K b) (nc : NoCollision x) (hy : RealEmbeddings.Assignment x y) (h : Island K b x y U) : OneOutside x U :=
  fun _ hv _ hq _ hq' a a' => h.unique hG nc hy hv hq hq' a a'

section labels
variable (hG : GramIn K b) (nc : NoCollision x) (hy : RealEmbeddings.Assignment x y) (h : Island K b x y U)
include hG nc hy h

omit nc in
theorem mark_plane {v : U} (hv : mark x U v) : LinkedWings.Mark K b (y v) := by
  obtain ⟨q, hq, a⟩ := hv
  exact ⟨⟨hy.ne_zero _, h.out v v.2⟩, (onKPlane_iff hG _).2 ⟨_, h.known v v.2 q hq a, sw (hy.orth _ _ a.1 a.2)⟩⟩

omit hG nc in
theorem wing_of {w u v : U} {q q' : V} (t : (marked x U).Tri w u v) (hq : q ∉ U) (hq' : q' ∉ U) (a : (orthGraph x).Adj u q) (a' : (orthGraph x).Adj v q') :
    Wing K b (y w) (y u) (y v) (y q) (y q') :=
  ⟨hy.ne_zero _, hy.ne_zero _, hy.ne_zero _, hy.orth _ _ t.1.1 t.1.2, hy.orth _ _ t.2.1.1 t.2.1.2, hy.orth _ _ t.2.2.1 t.2.2.2, h.known u u.2 q hq a,
    h.known v v.2 q' hq' a', sw (hy.orth _ _ a.1 a.2), sw (hy.orth _ _ a'.1 a'.2), h.out w w.2, h.out u u.2, h.out v v.2⟩

end labels

/-- Two neighbours of one vertex have different contacts. -/
theorem contact_ne (hr : IsRays x) {i j u : U} {q q' : V} (ij : i ≠ j) (ui : (marked x U).G.Adj u i) (uj : (marked x U).G.Adj u j) (hq : q ∉ U)
    (a : (orthGraph x).Adj i q) (a' : (orthGraph x).Adj j q') : q ≠ q' := by
  rintro rfl
  exact no_ring_of_four hr (a := (u : V)) (b := i) (c := q) (d := j) (fun e => hq (e ▸ u.2)) (fun e => ij (Subtype.ext e)) ui.2 a.2 (sym0 a'.2) (sym0 uj.2)

/-! ### Counting vertices -/

theorem ncard_of_list {W : Type*} [Finite W] {C : Set W} (l : List W) (h : l.Nodup) (hC : ∀ v ∈ l, v ∈ C) : l.length ≤ C.ncard := by
  classical
  rw [← List.toFinset_card_of_nodup h, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun v hv => hC v (by simpa using hv)) (Set.toFinite _)

/-! ### Selections in one of the four markings -/

/-- An edge of the list. -/
def edge {n : ℕ} (L : List (Fin n × Fin n)) (i j : Fin n) : Bool := decide ((i, j) ∈ L) || decide ((j, i) ∈ L)

/-- `S` is independent and meets all triangles. -/
def selOk {n : ℕ} (L : List (Fin n × Fin n)) (S : List (Fin n)) : Bool :=
  (S.all fun i => S.all fun j => !edge L i j) && (List.finRange n).all fun i => (List.finRange n).all fun j => (List.finRange n).all fun k =>
    !(edge L i j && edge L i k && edge L j k) || (decide (i ∈ S) || (decide (j ∈ S) || decide (k ∈ S)))

theorem edge_iff {n : ℕ} {L : List (Fin n × Fin n)} {i j : Fin n} : edge L i j = true ↔ (i, j) ∈ L ∨ (j, i) ∈ L := by simp [edge]

theorem selOk_indep {n : ℕ} {L : List (Fin n × Fin n)} {S : List (Fin n)} (h : selOk L S = true) {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) : edge L i j = false := by
  have := List.all_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1 i hi) j hj
  simpa using this

theorem selOk_tri {n : ℕ} {L : List (Fin n × Fin n)} {S : List (Fin n)} (h : selOk L S = true) {i j k : Fin n} (h1 : edge L i j = true) (h2 : edge L i k = true)
    (h3 : edge L j k = true) : i ∈ S ∨ j ∈ S ∨ k ∈ S := by
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 i (List.mem_finRange i)) j (List.mem_finRange j)) k (List.mem_finRange k)
  rw [h1, h2, h3] at this; simpa using this

/-- The edges of the six and of the nine. -/
def six : List (Fin 6 × Fin 6) := [(4, 1), (4, 2), (1, 2), (5, 0), (5, 3), (0, 3), (4, 5)]
def ninE : List (Fin 9 × Fin 9) := [(6, 7), (6, 8), (7, 8), (6, 2), (6, 3), (2, 3), (7, 1), (7, 4), (1, 4), (8, 0), (8, 5), (0, 5)]

theorem six_sel : ∀ i : Fin 6, i ∈ [(0 : Fin 6), 1, 2, 3] → ∃ j : Fin 6, j ∉ [(0 : Fin 6), 1, 2, 3] ∧ selOk six [i, j] = true := by decide +kernel

theorem nine_sel : ∀ j : Fin 9, j ∈ [(0 : Fin 9), 1, 4, 5] → ∃ k : Fin 9, k ∉ [(0 : Fin 9), 1, 2, 3, 4, 5] ∧ selOk ninE [2, j, k] = true := by decide +kernel

section cases
variable {W : Type} {M : Marked W} {n : ℕ} {L : List (Fin n × Fin n)}

theorem fits_of {e : Fin n ≃ W} (hE : ∀ i j, M.G.Adj (e i) (e j) ↔ (i, j) ∈ L ∨ (j, i) ∈ L) (hC : ∀ i j, ¬M.cross (e i) (e j)) {β : Set W} (S : List (Fin n))
    (h1 : ∀ i ∈ S, e i ∉ β) (h2 : selOk L S = true) : ∃ S, M.Fits β ∅ S := by
  have mem : ∀ v, v ∈ e '' {i | i ∈ S} ↔ e.symm v ∈ S := fun v => by
    constructor
    · rintro ⟨i, hi, rfl⟩; simpa using hi
    · exact fun h => ⟨_, h, e.apply_symm_apply v⟩
  refine ⟨e '' {i | i ∈ S}, ?_, ?_, fun a c d t _ _ _ => ?_, fun a c cr => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩; exact ⟨h1 i hi, Set.notMem_empty _⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ a
    have := selOk_indep h2 hi hj
    rw [edge_iff.2 ((hE i j).1 a)] at this; exact absurd this (by decide)
  · simp only [mem]
    have E := fun {p q : W} (h : M.G.Adj p q) => edge_iff.2 ((hE (e.symm p) (e.symm q)).1 (by simpa using h))
    exact selOk_tri h2 (E t.1) (E t.2.1) (E t.2.2)
  · exact absurd (by simpa using cr) (hC (e.symm a) (e.symm c))

/-- In the six every bad mask blocks all four marks. -/
theorem six_all (h : IsSix M) {β : Set W} (hβ : M.Bad β) (v : W) (hv : M.mark v) : v ∈ β := by
  obtain ⟨e, hE, hB, hC⟩ := h
  by_contra hn
  obtain ⟨i, rfl⟩ := e.surjective v
  obtain ⟨j, hj, h2⟩ := six_sel i ((hB i).1 hv)
  exact hβ.stuck (fits_of (L := six) hE (fun i j h => by simpa using (hC i j).1 h) [i, j] (by
    rintro a ha; rcases List.mem_pair.1 ha with rfl | rfl
    exacts [hn, fun h => hj ((hB _).1 (hβ.marks _ h))]) h2)

/-- In the nine no bad mask leaves the vertex 2 and a mark at another axis clear. -/
theorem nine_two {e : Fin 9 ≃ W} (hE : ∀ i j, M.G.Adj (e i) (e j) ↔ (i, j) ∈ ninE ∨ (j, i) ∈ ninE) (hB : ∀ i, M.mark (e i) ↔ i ∈ [(0 : Fin 9), 1, 2, 3, 4, 5])
    (hC : ∀ i j, ¬M.cross (e i) (e j)) {β : Set W} (hβ : M.Bad β) (h2 : e 2 ∉ β) {j : Fin 9} (hj : j ∈ [(0 : Fin 9), 1, 4, 5]) : e j ∈ β := by
  by_contra hn
  obtain ⟨k, hk, h3⟩ := nine_sel j hj
  exact hβ.stuck (fits_of (L := ninE) hE hC [2, j, k] (by
    rintro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    exacts [h2, hn, fun h => hk ((hB _).1 (hβ.marks _ h))]) h3)

end cases

/-! ### The markings in space -/

section space
variable [Fintype V] (hx : IsSmallestKS x) (T : Thresholds) (hn : Fintype.card V ≤ 31) (hG : GramIn K b) (hy : RealEmbeddings.Assignment x y) (h : Island K b x y U)
include hx hG hy h

/-- Two wings at an unmarked vertex: five rays for degree four. -/
theorem centre_step (hc : (marked x U).Centre) : ∃ C ⊆ U, ∃ n, Within K b n (y '' C) ∧ Pays C.ncard n := by
  have nc := noCollision_of_smallest hx
  have hr := hx.ks.isRays
  obtain ⟨w, u, v, u', v', t, t', uu, uv, hw, ⟨q, hq, a⟩, ⟨r, hr', a₂⟩, ⟨s, hs, a₃⟩, ⟨p, hp, a₄⟩⟩ := hc
  have D := fun {i j : U} {q q' : V} (ij : i ≠ j) (ui : (marked x U).G.Adj w i) (uj : (marked x U).G.Adj w j) (hq : q ∉ U) (a : (orthGraph x).Adj i q)
    (a' : (orthGraph x).Adj j q') => nc y hy _ _ (contact_ne hr ij ui uj hq a a')
  have R := two_wings hG (wing_of hy h t hq hr' a a₂) (wing_of hy h t' hs hp a₃ a₄) (D (t.2.2.ne) t.1 t.2.1 hq a a₂) (D uu t.1 t'.1 hq a a₃) (D uv t.1 t'.2.1 hq a a₄)
  -- the second base has no ray of the first one but `w`
  have vv : v ≠ u' ∧ v ≠ v' := by
    have sq : ∀ z : U, (marked x U).G.Adj w z → (marked x U).G.Adj v z → z ≠ u → False := fun z wz vz zu =>
      no_ring_of_four hr (a := (w : V)) (b := u) (c := v) (d := z) (fun e => t.2.1.1 e) (fun e => zu (Subtype.ext e).symm) t.1.2 t.2.2.2 vz.2 (sym0 wz.2)
    exact ⟨fun e => sq v' t'.2.1 (e ▸ t'.2.2) uv.symm, fun e => sq u' t'.1 (e ▸ t'.2.2.symm) uu.symm⟩
  refine ⟨Subtype.val '' {w, u, v, u', v'}, by rintro _ ⟨v, -, rfl⟩; exact v.2, 4, R.mono le_rfl ?_, Or.inr (Or.inl ⟨?_, le_rfl⟩)⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    refine ncard_of_list [w, u, v, u', v'] ?_ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨t.1.ne, t.2.1.ne, t'.1.ne, t'.2.1.ne⟩, ⟨t.2.2.ne, uu, uv⟩, vv, t'.2.2.ne⟩

theorem case_card {n : ℕ} (e : Fin n ≃ U) : U.ncard = n := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem ten_step (hc : IsTen (marked x U)) : Within K b 8 (y '' U) := by
  have nc := noCollision_of_smallest hx
  have hr := hx.ks.isRays
  obtain ⟨e, hE, hB, -⟩ := hc
  have A := fun i j h => (hE i j).2 h
  have M : ∀ i : Fin 10, i ∈ [(0 : Fin 10), 1, 2, 3, 4, 5, 6, 7] → ∃ q ∉ U, (orthGraph x).Adj (e i) q := fun i hi => (hB i).2 hi
  obtain ⟨q0, k0, a0⟩ := M 0 (by decide)
  obtain ⟨q1, k1, a1⟩ := M 1 (by decide)
  obtain ⟨q2, k2, a2⟩ := M 2 (by decide)
  obtain ⟨q3, k3, a3⟩ := M 3 (by decide)
  obtain ⟨q4, k4, a4⟩ := M 4 (by decide)
  obtain ⟨q5, k5, a5⟩ := M 5 (by decide)
  obtain ⟨q6, k6, a6⟩ := M 6 (by decide)
  obtain ⟨q7, k7, a7⟩ := M 7 (by decide)
  have D := fun {i j : Fin 10} {q q' : V} (ij : i ≠ j) (ui : (marked x U).G.Adj (e 8) (e i)) (uj : (marked x U).G.Adj (e 8) (e j)) (hq : q ∉ U)
    (a : (orthGraph x).Adj (e i) q) (a' : (orthGraph x).Adj (e j) q') => nc y hy _ _ (contact_ne hr (fun h => ij (e.injective h)) ui uj hq a a')
  have R := ten hG (wing_of hy h ⟨A 8 4 (by decide), A 8 5 (by decide), A 4 5 (by decide)⟩ k4 k5 a4 a5)
    (wing_of hy h ⟨A 8 3 (by decide), A 8 6 (by decide), A 3 6 (by decide)⟩ k3 k6 a3 a6) (D (by decide) (A 8 4 (by decide)) (A 8 5 (by decide)) k4 a4 a5)
    (D (by decide) (A 8 4 (by decide)) (A 8 3 (by decide)) k4 a4 a3) (D (by decide) (A 8 4 (by decide)) (A 8 6 (by decide)) k4 a4 a6)
    (wing_of hy h ⟨A 9 1 (by decide), A 9 2 (by decide), A 1 2 (by decide)⟩ k1 k2 a1 a2)
    (wing_of hy h ⟨A 9 0 (by decide), A 9 7 (by decide), A 0 7 (by decide)⟩ k0 k7 a0 a7)
    (hy.orth _ _ (A 8 9 (by decide)).1 (A 8 9 (by decide)).2)
  refine R.mono le_rfl ?_
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
  have : y v = y (e i) := by rw [hi]
  rw [this]; fin_cases i <;> simp

theorem twelve_step (hc : IsTwelve (marked x U)) : False := by
  have nc := noCollision_of_smallest hx
  obtain ⟨e, hE, hB, hC⟩ := hc
  have A : ∀ i j, _ → ⟪y (e i), y (e j)⟫_ℝ = 0 := fun i j h => hy.orth _ _ ((hE i j).2 h).1 ((hE i j).2 h).2
  have ne : ∀ i, y (e i) ≠ 0 := fun i => hy.ne_zero _
  let r : Fin 6 → Fin 12 := ![6, 7, 9, 11, 10, 8]
  let s : Fin 6 → Fin 12 := ![5, 3, 1, 0, 2, 4]
  have inj : ∀ i j, r i = r j → i = j := by decide
  have := OppositeSlots.oneOpposite (fun i => y (e (r i))) (fun i => y (e (s i))) ⟨fun i => ne _, fun i => A _ _ (by revert i; decide)⟩
    ⟨fun i => ne _, fun i j ij => nc y hy _ _ fun k => ij (inj i j (e.injective (Subtype.ext k)))⟩
    ⟨fun i => ne _, fun i => A _ _ (by revert i; decide), fun i => A _ _ (by revert i; decide)⟩ 0 1 (A 5 0 (by decide)) (A 3 2 (by decide))
  revert this; decide

include T hn in
theorem nine_step (hc : IsNine (marked x U)) : Within K b 16 (y '' U) := by
  have nc := noCollision_of_smallest hx
  have hr := hx.ks.isRays
  have h1 := h.outside hG nc hy
  have cr := rayCritical_of_smallest hx
  obtain ⟨e, hE, hB, hC⟩ := hc
  have hC : ∀ i j, ¬(marked x U).cross (e i) (e j) := fun i j h => by simpa using (hC i j).1 h
  have card : Uᶜ.ncard ≤ 23 := by
    have := case_card (x := x) (y := y) hx hG hy h e
    have h2 : U.ncard + Uᶜ.ncard = Fintype.card V := by rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
    omega
  have A := fun i j h => (hE i j).2 h
  have M : ∀ i : Fin 9, i ∈ [(0 : Fin 9), 1, 2, 3, 4, 5] → ∃ q ∉ U, (orthGraph x).Adj (e i) q := fun i hi => (hB i).2 hi
  obtain ⟨q0, k0, a0⟩ := M 0 (by decide)
  obtain ⟨q1, k1, a1⟩ := M 1 (by decide)
  obtain ⟨q2, k2, a2⟩ := M 2 (by decide)
  obtain ⟨q3, k3, a3⟩ := M 3 (by decide)
  obtain ⟨q4, k4, a4⟩ := M 4 (by decide)
  obtain ⟨q5, k5, a5⟩ := M 5 (by decide)
  -- the contact of 2 is not a contact at another axis
  have D : ∀ {j : Fin 9} {q : V}, j ∈ [(0 : Fin 9), 1, 4, 5] → (orthGraph x).Adj (e j) q → Differ (y q2) (y q) := fun {j q} hj a => by
    refine nc y hy _ _ ?_
    rintro rfl
    obtain ⟨c, hc, hq⟩ := T_zero hr T card k2
    exact not_blocked h1 k2 a hq (nine_two hE hB hC (bad_of_colouring hx.ks h1 hc) (not_blocked h1 k2 a2 hq) hj)
  have o : ∀ i j, _ → ⟪y (e i), y (e j)⟫_ℝ = 0 := fun i j h => hy.orth _ _ (A i j h).1 (A i j h).2
  have R := nine hG (o 6 7 (by decide)) (o 6 8 (by decide)) (o 7 8 (by decide))
    (wing_of hy h ⟨A 6 2 (by decide), A 6 3 (by decide), A 2 3 (by decide)⟩ k2 k3 a2 a3)
    (wing_of hy h ⟨A 7 1 (by decide), A 7 4 (by decide), A 1 4 (by decide)⟩ k1 k4 a1 a4)
    (wing_of hy h ⟨A 8 0 (by decide), A 8 5 (by decide), A 0 5 (by decide)⟩ k0 k5 a0 a5)
    (nc y hy _ _ (contact_ne hr (fun h => absurd (e.injective h) (by decide)) (A 6 2 (by decide)) (A 6 3 (by decide)) k2 a2 a3))
    (D (by decide) a1) (D (by decide) a4) (D (by decide) a0) (D (by decide) a5)
  refine R.mono le_rfl ?_
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
  have : y v = y (e i) := by rw [hi]
  rw [this]; fin_cases i <;> simp

end space

end TwelveUnknown
