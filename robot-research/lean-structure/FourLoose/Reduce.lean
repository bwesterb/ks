import FourLoose.Family
import SixCycles.Main

/-!
# From the list of bases to the seventeen active rays and four loose bases

The classification of 046c gives one of four graphs of bases; graphs 1, 2, 3 have no placement (`Graphs.lean`), graph 0 gives the ten bases `tenBases`.
-/

open scoped InnerProductSpace

namespace FourLoose

open Classical TriangleRules
open NoFourfold (Shared through)
open FlatBudget
open SixCycles (Joined fourGraphs classification)

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)}

omit [Fintype V] in
/-- A ray lies in no three bases. -/
lemma no_three (hF : Flat T) {A B C : Finset V} (hA : A ∈ T) (hB : B ∈ T) (hC : C ∈ T) (AB : A ≠ B) (AC : A ≠ C) (BC : B ≠ C) {v : V}
    (a : v ∈ A) (b : v ∈ B) (c : v ∈ C) : False := by
  have s : ({A, B, C} : Finset (Finset V)) ⊆ through T v := fun S hS => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl <;> exact mem_through.2 ⟨by assumption, by assumption⟩
  have := (Finset.card_le_card s).trans (hF v)
  rw [Finset.card_insert_of_notMem (by simp [AB, AC]), Finset.card_pair BC] at this
  omega

/-- The two ends of the edge `k` of the graph `g`. -/
def ends (g : Fin 4) (k : Fin 13) : Fin 10 × Fin 10 :=
  let p := (fourGraphs g).getD k.1 (0, 0)
  (⟨p.1 % 10, Nat.mod_lt _ (by norm_num)⟩, ⟨p.2 % 10, Nat.mod_lt _ (by norm_num)⟩)

lemma ends_joined : ∀ g k, (ends g k).1 ≠ (ends g k).2 ∧ Joined g (ends g k).1 (ends g k).2 := by decide +kernel

lemma ends_third : ∀ g k l, k ≠ l → ((ends g l).1 ≠ (ends g k).1 ∧ (ends g l).1 ≠ (ends g k).2) ∨ ((ends g l).2 ≠ (ends g k).1 ∧ (ends g l).2 ≠ (ends g k).2) := by
  decide +kernel

/-- **The centres**, numbered by the edges of the graph. -/
lemma centres (hF : Flat T) {g : Fin 4} {B : Fin 10 → Finset V} (Bi : Function.Injective B) (BT : ∀ i, B i ∈ T)
    (Ba : ∀ i j, i ≠ j → ((B i ∩ B j).Nonempty ↔ Joined g i j)) :
    ∃ r : Fin 13 → V, Function.Injective r ∧ ∀ k i, r k ∈ B i ↔ i = (ends g k).1 ∨ i = (ends g k).2 := by
  have ex : ∀ k, ∃ v, v ∈ B (ends g k).1 ∧ v ∈ B (ends g k).2 := fun k => by
    obtain ⟨v, hv⟩ := (Ba _ _ (ends_joined g k).1).2 (ends_joined g k).2
    exact ⟨v, Finset.mem_inter.1 hv⟩
  choose r h1 h2 using ex
  have only : ∀ k i, r k ∈ B i → i = (ends g k).1 ∨ i = (ends g k).2 := fun k i h => by
    by_contra n
    push Not at n
    exact no_three hF (BT _) (BT _) (BT i) (Bi.ne (ends_joined g k).1) (Bi.ne n.1.symm) (Bi.ne n.2.symm) (h1 k) (h2 k) h
  refine ⟨r, fun k l e => ?_, fun k i => ⟨only k i, ?_⟩⟩
  · by_contra kl
    rcases ends_third g k l kl with h | h
    · rcases only k _ (e ▸ h1 l) with h' | h'
      · exact h.1 h'
      · exact h.2 h'
    · rcases only k _ (e ▸ h2 l) with h' | h'
      · exact h.1 h'
      · exact h.2 h'
  · rintro (rfl | rfl)
    · exact h1 k
    · exact h2 k

/-- The edges `k`, `l` have a common end. -/
def Meet (g : Fin 4) (k l : Fin 13) : Prop :=
  (ends g k).1 = (ends g l).1 ∨ (ends g k).1 = (ends g l).2 ∨ (ends g k).2 = (ends g l).1 ∨ (ends g k).2 = (ends g l).2

instance (g : Fin 4) (k l : Fin 13) : Decidable (Meet g k l) := by unfold Meet; infer_instance

lemma centres_orth (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) {g : Fin 4} {B : Fin 10 → Finset V} (BT : ∀ i, B i ∈ T) {r : Fin 13 → V}
    (ri : Function.Injective r) (hr : ∀ k i, r k ∈ B i ↔ i = (ends g k).1 ∨ i = (ends g k).2) {k l : Fin 13} (kl : k ≠ l) (m : Meet g k l) :
    ⟪x (r k), x (r l)⟫_ℝ = 0 := by
  obtain ⟨i, h1, h2⟩ : ∃ i, r k ∈ B i ∧ r l ∈ B i := by
    rcases m with m | m | m | m
    · exact ⟨_, (hr k _).2 (Or.inl rfl), (hr l _).2 (Or.inl m)⟩
    · exact ⟨_, (hr k _).2 (Or.inl rfl), (hr l _).2 (Or.inr m)⟩
    · exact ⟨_, (hr k _).2 (Or.inr rfl), (hr l _).2 (Or.inl m)⟩
    · exact ⟨_, (hr k _).2 (Or.inr rfl), (hr l _).2 (Or.inr m)⟩
  exact ((hT _ (BT i)).isClique h1 h2 (ri.ne kl)).2

/-- **Only graph 0 occurs.** -/
lemma graph_zero (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T) {g : Fin 4} {B : Fin 10 → Finset V}
    (Bi : Function.Injective B) (BT : ∀ i, B i ∈ T) (Ba : ∀ i j, i ≠ j → ((B i ∩ B j).Nonempty ↔ Joined g i j)) : g = 0 := by
  obtain ⟨r, ri, hr⟩ := centres hF Bi BT Ba
  have o : ∀ k l, k ≠ l → Meet g k l → ⟪x (r k), x (r l)⟫_ℝ = 0 := fun k l kl m => centres_orth hT BT ri hr kl m
  have x0 : ∀ k, x (r k) ≠ 0 := fun k => hx.ne_zero _
  have go : ∀ a b c : Fin 13, a ≠ b → a ≠ c → b ≠ c → Meet g a b → Meet g a c → Meet g b c → ∃ e : Fin 13 → V3, (∀ i, e i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ s : ℝ, e j ≠ s • e i) ∧ (∀ i j, i ≠ j → Meet g i j → dot3 (e i) (e j) = 0) ∧ Par (e a) (1, 0, 0) ∧ Par (e b) (0, 1, 0) ∧
      Par (e c) (0, 0, 1) := by
    intro a b c ab ac bc h1 h2 h3
    obtain ⟨L, hL, p1, p2, p3⟩ := frame (x0 a) (x0 b) (x0 c) (o a b ab h1) (o a c ac h2) (o b c bc h3)
    exact ⟨fun i => L (x (r i)), fun i => by simpa using x0 i, fun i j ij s h => hx.not_parallel _ _ (ri.ne ij) s (L.injective (by rw [map_smul]; exact h)),
      fun i j ij m => by rw [← hL]; exact o i j ij m, p1, p2, p3⟩
  match g with
  | 0 => rfl
  | 1 =>
    obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := go 9 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine (no_graph_1 e h1 h2 (fun i j h => ?_) h4 h5 h6).elim
    have k : ∀ i j : Fin 13, (i, j) ∈ L1 → i ≠ j ∧ Meet 1 i j := by decide +kernel
    exact h3 i j (k i j h).1 (k i j h).2
  | 2 =>
    obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := go 10 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine (no_graph_2 e h1 h2 (fun i j h => ?_) h4 h5 h6).elim
    have k : ∀ i j : Fin 13, (i, j) ∈ L2 → i ≠ j ∧ Meet 2 i j := by decide +kernel
    exact h3 i j (k i j h).1 (k i j h).2
  | 3 =>
    obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := go 11 9 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine (no_graph_3 e h1 h2 (fun i j h => ?_) h4 h5 h6).elim
    have k : ∀ i j : Fin 13, (i, j) ∈ L3 → i ≠ j ∧ Meet 3 i j := by decide +kernel
    exact h3 i j (k i j h).1 (k i j h).2

/-- The bases of the active ray `i`: two for the centres, one for the private rays (written twice). -/
def home : Fin 17 → Fin 10 × Fin 10 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 6), (3, 6), (2, 7), (5, 7), (0, 8), (4, 8), (1, 9), (5, 9), (6, 6), (7, 7), (8, 8), (9, 9)]

/-- Different rays with a common base. -/
def Mates (i j : Fin 17) : Prop :=
  i ≠ j ∧ ((home i).1 = (home j).1 ∨ (home i).1 = (home j).2 ∨ (home i).2 = (home j).1 ∨ (home i).2 = (home j).2)

instance (i j : Fin 17) : Decidable (Mates i j) := by unfold Mates; infer_instance

lemma tenBases_mates : ∀ b ∈ tenBases, Mates b.1 b.2.1 ∧ Mates b.1 b.2.2 ∧ Mates b.2.1 b.2.2 := by
  intro b hb
  simp only [tenBases, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma tenBases_all : ∀ i : Fin 10, ∃ b ∈ tenBases, ∀ j ∈ [b.1, b.2.1, b.2.2], (home j).1 = i ∨ (home j).2 = i := by decide +kernel

/-- **The theorem from the covering test.** -/
theorem from_cover (cover : CoverTest) : TheTheorem := by
  intro V _ x T hx hT hF h14 h29 hl unc
  have h13 : numShared T = 13 := by
    obtain ⟨n1, n2⟩ := SinksCandidates.cover_count hT hF
    omega
  obtain ⟨g, B, Bi, Bs, Ba⟩ := classification x T hx hT hF h14 h13 hl
  have BT : ∀ i, B i ∈ T := fun i => ((Bs _).1 ⟨i, rfl⟩).1
  obtain rfl := graph_zero hx hT hF Bi BT Ba
  obtain ⟨r, ri, hr⟩ := centres hF Bi BT Ba
  -- the private rays of the bases 6, 7, 8, 9
  have pr : ∀ i : Fin 10, ∀ k l : Fin 13, k ≠ l → r k ∈ B i → r l ∈ B i → ∃ v ∈ B i, v ≠ r k ∧ v ≠ r l := fun i k l kl hk hl => by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < (((B i).erase (r k)).erase (r l)).card by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ri.ne kl.symm, hl⟩), Finset.card_erase_of_mem hk, (hT _ (BT i)).card_eq]; norm_num)
    simp only [Finset.mem_erase] at hv
    exact ⟨v, hv.2.2, hv.2.1, hv.1⟩
  obtain ⟨p6, m6, a6, b6⟩ := pr 6 5 6 (by decide) ((hr _ _).2 (by decide)) ((hr _ _).2 (by decide))
  obtain ⟨p7, m7, a7, b7⟩ := pr 7 7 8 (by decide) ((hr _ _).2 (by decide)) ((hr _ _).2 (by decide))
  obtain ⟨p8, m8, a8, b8⟩ := pr 8 9 10 (by decide) ((hr _ _).2 (by decide)) ((hr _ _).2 (by decide))
  obtain ⟨p9, m9, a9, b9⟩ := pr 9 11 12 (by decide) ((hr _ _).2 (by decide)) ((hr _ _).2 (by decide))
  have two : ∀ {v i j k}, v ∈ B i → v ∈ B j → v ∈ B k → i ≠ j → i ≠ k → j ≠ k → False := fun h1 h2 h3 n1 n2 n3 =>
    no_three hF (BT _) (BT _) (BT _) (Bi.ne n1) (Bi.ne n2) (Bi.ne n3) h1 h2 h3
  -- a private ray is no centre
  have nc : ∀ (i : Fin 10) (v : V) (a b : Fin 13), v ∈ B i → v ≠ r a → v ≠ r b → (∀ k, k = a ∨ k = b ∨ ((ends 0 k).1 ≠ i ∧ (ends 0 k).2 ≠ i)) → ∀ k, v ≠ r k := by
    rintro i v a b hv va vb h k rfl
    rcases h k with rfl | rfl | ⟨h1, h2⟩
    · exact va rfl
    · exact vb rfl
    · exact two ((hr k _).2 (Or.inl rfl)) ((hr k _).2 (Or.inr rfl)) hv (ends_joined 0 k).1 h1 h2
  have n6 := nc 6 p6 5 6 m6 a6 b6 (by decide +kernel)
  have n7 := nc 7 p7 7 8 m7 a7 b7 (by decide +kernel)
  have n8 := nc 8 p8 9 10 m8 a8 b8 (by decide +kernel)
  have n9 := nc 9 p9 11 12 m9 a9 b9 (by decide +kernel)
  have sep : ∀ {i j : Fin 10} {v w}, v ∈ B i → w ∈ B j → i ≠ j → ¬Joined 0 i j → v ≠ w := fun {i j v w} hv hw ij nj e =>
    nj ((Ba i j ij).1 ⟨v, Finset.mem_inter.2 ⟨hv, e ▸ hw⟩⟩)
  let X : Fin 17 → V := Fin.append r ![p6, p7, p8, p9]
  have X1 : ∀ k : Fin 13, X (Fin.castAdd 4 k) = r k := fun k => Fin.append_left _ _ _
  have X2 : ∀ k : Fin 4, X (Fin.natAdd 13 k) = ![p6, p7, p8, p9] k := fun k => Fin.append_right _ _ _
  have Xi : Function.Injective X := by
    have np : ∀ k l, ![p6, p7, p8, p9] k ≠ r l := fun k l => by fin_cases k <;> simp [n6 l, n7 l, n8 l, n9 l]
    have pp : Function.Injective ![p6, p7, p8, p9] := by
      have q1 := sep m6 m7 (by decide) (by decide); have q2 := sep m6 m8 (by decide) (by decide); have q3 := sep m6 m9 (by decide) (by decide)
      have q4 := sep m7 m8 (by decide) (by decide); have q5 := sep m7 m9 (by decide) (by decide); have q6 := sep m8 m9 (by decide) (by decide)
      intro k l h
      fin_cases k <;> fin_cases l <;> first | rfl | (simp at h; first | exact absurd h q1 | exact absurd h q2 | exact absurd h q3 | exact absurd h q4 | exact absurd h q5 | exact absurd h q6 | exact absurd h.symm q1 | exact absurd h.symm q2 | exact absurd h.symm q3 | exact absurd h.symm q4 | exact absurd h.symm q5 | exact absurd h.symm q6)
    intro k l
    refine Fin.addCases (m := 13) (n := 4) (motive := fun k => X k = X l → k = l) (fun k => ?_) (fun k => ?_) k <;>
      refine Fin.addCases (m := 13) (n := 4) (motive := fun l => X _ = X l → _ = l) (fun l => ?_) (fun l => ?_) l <;> intro h
    · rw [X1, X1] at h; rw [ri h]
    · rw [X1, X2] at h; exact absurd h.symm (np _ _)
    · rw [X2, X1] at h; exact absurd h (np _ _)
    · rw [X2, X2] at h; rw [pp h]
  have Xh : ∀ i, X i ∈ B (home i).1 ∧ X i ∈ B (home i).2 := by
    intro i
    refine Fin.addCases (m := 13) (n := 4) (motive := fun i => X i ∈ B (home i).1 ∧ X i ∈ B (home i).2) (fun k => ?_) (fun k => ?_) i
    · rw [X1]
      have : ∀ k : Fin 13, (home (Fin.castAdd 4 k)).1 = (ends 0 k).1 ∧ (home (Fin.castAdd 4 k)).2 = (ends 0 k).2 := by decide +kernel
      rw [(this k).1, (this k).2]
      exact ⟨(hr k _).2 (Or.inl rfl), (hr k _).2 (Or.inr rfl)⟩
    · rw [X2]
      fin_cases k
      · exact ⟨m6, m6⟩
      · exact ⟨m7, m7⟩
      · exact ⟨m8, m8⟩
      · exact ⟨m9, m9⟩
  -- the loose bases
  have lc : (loose T).card = 4 := by
    have e : T.filter (fun t => ¬(sharedIn T t).card = 0) = Finset.univ.image B := by
      ext t; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]; exact (Bs t).symm
    have := Finset.card_filter_add_card_filter_not (s := T) fun t => (sharedIn T t).card = 0
    rw [e, Finset.card_image_of_injective _ Bi, h14, Finset.card_fin] at this
    unfold loose; omega
  let q : Fin 4 ≃ loose T := (Finset.equivFinOfCardEq lc).symm
  have qT : ∀ a, (q a).1 ∈ T := fun a => (Finset.mem_filter.1 (q a).2).1
  have alone : ∀ a, ∀ v ∈ (q a).1, ∀ t ∈ T, v ∈ t → t = (q a).1 := fun a v hv t ht hv' => by
    by_contra n
    have : v ∈ sharedIn T (q a).1 := SixCycles.mem_sharedIn.2 ⟨hv, ⟨t, ht, _, qT a, n, hv', hv⟩⟩
    exact absurd (Finset.mem_filter.1 (q a).2).2 (Finset.card_pos.2 ⟨v, this⟩).ne'
  let w : ∀ a, Fin 3 ≃ (q a).1 := fun a => (Finset.equivFinOfCardEq (hT _ (qT a)).card_eq).symm
  let Y : Fin 4 → Fin 3 → V := fun a j => (w a j).1
  have Ym : ∀ a j, Y a j ∈ (q a).1 := fun a j => (w a j).2
  have Yi : ∀ a j b k, (a, j) ≠ (b, k) → Y a j ≠ Y b k := fun a j b k h e => by
    have ab : a = b := q.injective (Subtype.ext (alone b (Y b k) (Ym b k) _ (qT a) (e ▸ Ym a j)))
    subst ab
    exact h (by rw [(w a).injective (Subtype.ext e)])
  have XY : ∀ i a j, X i ≠ Y a j := fun i a j e => by
    have h1 := alone a (Y a j) (Ym a j) _ (BT (home i).1) (e ▸ (Xh i).1)
    exact ((Bs _).1 ⟨_, rfl⟩).2 (h1 ▸ (Finset.mem_filter.1 (q a).2).2)
  obtain ⟨s, c, h1, h2, h3, h4⟩ := cover (fun i => x (X i)) (fun a j => x (Y a j)) (fun i => hx.ne_zero _) (fun a j => hx.ne_zero _)
    (fun i j ij => hx.not_parallel _ _ (Xi.ne ij)) (fun a j b k h => hx.not_parallel _ _ (Yi a j b k h)) (fun i a j => hx.not_parallel _ _ (XY i a j))
    (fun b hb => by
      have o : ∀ i j, Mates i j → ⟪x (X i), x (X j)⟫_ℝ = 0 := fun i j ⟨ij, h⟩ => by
        obtain ⟨t, t1, t2⟩ : ∃ t, X i ∈ B t ∧ X j ∈ B t := by
          rcases h with h | h | h | h
          · exact ⟨_, (Xh i).1, h ▸ (Xh j).1⟩
          · exact ⟨_, (Xh i).1, h ▸ (Xh j).2⟩
          · exact ⟨_, (Xh i).2, h ▸ (Xh j).1⟩
          · exact ⟨_, (Xh i).2, h ▸ (Xh j).2⟩
        exact ((hT _ (BT t)).isClique t1 t2 (Xi.ne ij)).2
      have k := tenBases_mates b hb
      exact ⟨o _ _ k.1, o _ _ k.2.1, o _ _ k.2.2⟩)
    (fun a j k jk => ((hT _ (qT a)).isClique (Ym a j) (Ym a k) (Yi _ _ _ _ (by simp [jk]))).2)
  obtain ⟨t, ht, no⟩ := unc ({v | ∃ i ∈ s, X i = v} ∪ {v | ∃ a, Y a (c a) = v}) (by
    rintro v (⟨i, hi, rfl⟩ | ⟨a, rfl⟩) v' (⟨j, hj, rfl⟩ | ⟨b, rfl⟩) adj
    · exact h2 i hi j hj (fun e => adj.1 (by rw [e])) adj.2
    · exact h3 i hi b adj.2
    · exact h3 j hj a (by rw [real_inner_comm]; exact adj.2)
    · exact h4 a b (fun e => adj.1 (by rw [e])) adj.2)
  by_cases h0 : (sharedIn T t).card = 0
  · obtain ⟨a, ha⟩ := q.surjective ⟨t, Finset.mem_filter.2 ⟨ht, h0⟩⟩
    have e : (q a).1 = t := by rw [ha]
    exact no _ (e ▸ Ym a (c a)) (Or.inr ⟨a, rfl⟩)
  · obtain ⟨i, rfl⟩ := (Bs t).2 ⟨ht, h0⟩
    obtain ⟨b, hb, h⟩ := tenBases_all i
    have inB : ∀ j ∈ [b.1, b.2.1, b.2.2], X j ∈ B i := fun j hj => by
      rcases h j hj with e | e
      · exact e ▸ (Xh j).1
      · exact e ▸ (Xh j).2
    rcases h1 b hb with h | h | h
    · exact no _ (inB _ (by simp)) (Or.inl ⟨_, h, rfl⟩)
    · exact no _ (inB _ (by simp)) (Or.inl ⟨_, h, rfl⟩)
    · exact no _ (inB _ (by simp)) (Or.inl ⟨_, h, rfl⟩)

/-- **The bound from the theorem.** -/
theorem bound_of (main : TheTheorem) : AtMostThree := by
  intro V _ x G T hx hT hF unc h14 h29
  have hr := FlatBudget.rays_of hx
  have hT' : ∀ t ∈ T, (orthGraph x).IsNClique 3 t := fun t ht => ⟨fun v hv w hw n => ⟨n, hx.orth v w ((hT t ht).isClique hv hw n)⟩, (hT t ht).card_eq⟩
  have unc' : GraphUncolourable (orthGraph x) T := fun c hc => unc c fun v hv w hw a => hc v hv w hw ⟨a.ne, hx.orth v w a⟩
  have l3 : (loose T).card ≤ 3 := by
    by_contra h
    exact main x T hr hT' hF h14 h29 (by omega) unc'
  refine ⟨l3, ?_⟩
  obtain ⟨n1, n2⟩ := SinksCandidates.cover_count hT hF
  have w13 : numShared T = 13 := by omega
  obtain ⟨k1, k2, -⟩ := SinksCandidates.counts hT hF
  obtain ⟨l1, -, -, -, l5, -, l7⟩ := SixCycles.limits hr hT' hF
  have c0 : (loose T).card = (SinksCandidates.lv T 0).card := rfl
  rw [w13] at l1 l5
  rw [k2]
  by_contra h
  have l8 := l7 (by omega)
  have e : (SinksCandidates.lv T 2).card + (SinksCandidates.lv T 3).card = 8 := by omega
  rw [e] at l8
  have : SinksCandidates.cap 8 = 9 := by decide
  omega

end FourLoose
