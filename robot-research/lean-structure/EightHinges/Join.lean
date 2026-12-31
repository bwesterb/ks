import EightHinges.Links
import EightHinges.Contacts

/-! # Section 3 of 079b: joining the two triples -/

open Matrix Hinges
open scoped InnerProductSpace
open TriangleRules BowTies OneCut SmallCuts

namespace EightHinges

variable {V : Type} [Fintype V] {y : V → E} {L : Subfield ℝ} {x : V → Fin 3 → L} {D : Derivation ℤ L L} {A B : Fin 3 → L}
  {P : Fin 3 → Fin 3 → L} {a b : Fin 3 → V}

/-- **Two blocks with three hinges each, joined by three blocks with two hinges**, and no further block. -/
structure Joined (x : V → Fin 3 → L) (D : Derivation ℤ L L) (A B : Fin 3 → L) (P : Fin 3 → Fin 3 → L) (a b : Fin 3 → V) : Prop where
  injA : Function.Injective a
  injB : Function.Injective b
  ne : ∀ i j, a i ≠ b j
  trA : ∀ w, w ∈ Block x D A ∧ Hinge x D w ↔ ∃ i, w = a i
  trB : ∀ w, w ∈ Block x D B ∧ Hinge x D w ↔ ∃ i, w = b i
  trP : ∀ i w, w ∈ Block x D (P i) ∧ Hinge x D w ↔ w = a i ∨ w = b i
  all : ∀ Q, (Block x D Q).Nonempty → Q = A ∨ Q = B ∨ ∃ i, Q = P i

omit [Fintype V] in
theorem Joined.symm (J : Joined x D A B P a b) : Joined x D B A P b a :=
  ⟨J.injB, J.injA, fun i j => (J.ne j i).symm, J.trB, J.trA, fun i w => (J.trP i w).trans or_comm, fun Q h => by
    rcases J.all Q h with h | h | h; exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]⟩

/-- A family with at most seven hinges gives this picture. -/
theorem joined_of (S : Setting y L x D) (h7 : {v | Hinge x D v}.ncard ≤ 7) : ∃ A B P a b, Joined x D A B P a b := by
  classical
  have F := family S (by omega)
  obtain ⟨h, hh, -⟩ := four_theorem x D S.moving (Classical.choice ⟨S.pos.moves.choose⟩) S.pos.moves.choose S.pos.moves.choose
  obtain ⟨a, b, R⟩ := F.prism ⟨h, mem_hinges.2 hh⟩ (by rw [← ncard_hinges]; exact h7)
  have get : ∀ s ∈ traces x D, ∃ A, trace x D A = s := fun s hs => by
    obtain ⟨A, -, h⟩ := mem_traces.1 hs; exact ⟨A, h⟩
  obtain ⟨A, hA⟩ := get (Finset.univ.image a) (by rw [R.blocks]; simp)
  obtain ⟨B, hB⟩ := get (Finset.univ.image b) (by rw [R.blocks]; simp)
  have hP : ∀ i, ∃ Q, trace x D Q = {a i, b i} := fun i => get _ (by rw [R.blocks]; fin_cases i <;> simp)
  choose P hP using hP
  refine ⟨A, B, P, a, b, R.injA, R.injB, R.ne, fun w => ?_, fun w => ?_, fun i w => ?_, fun Q hQ => ?_⟩
  · rw [← mem_trace, hA]; simp [eq_comm]
  · rw [← mem_trace, hB]; simp [eq_comm]
  · rw [← mem_trace, hP]; simp
  · -- a block is determined by its trace
    have det : ∀ R, trace x D Q = trace x D R → Q = R := fun R e => by
      obtain ⟨p, hp, q, hq, pq⟩ := Finset.one_lt_card.1 (two_le_trace S hQ)
      exact block_inter S.unit S.moving.distinct (mem_trace.1 hp).1 (mem_trace.1 (e ▸ hp)).1 (mem_trace.1 hq).1 (mem_trace.1 (e ▸ hq)).1 pq
    have : trace x D Q ∈ traces x D := mem_traces.2 ⟨Q, hQ, rfl⟩
    rw [R.blocks] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h | h | h
    · exact Or.inl (det _ (h.trans hA.symm))
    · exact Or.inr (Or.inl (det _ (h.trans hB.symm)))
    · exact Or.inr (Or.inr ⟨0, det _ (h.trans (hP 0).symm)⟩)
    · exact Or.inr (Or.inr ⟨1, det _ (h.trans (hP 1).symm)⟩)
    · exact Or.inr (Or.inr ⟨2, det _ (h.trans (hP 2).symm)⟩)

/-- A link: a right angle, or the gadget of Clifton. -/
def Link (y : V → E) (S : Set V) (a b : V) : Prop := S = {a, b} ∧ Orth y a b ∨ IsClifton y S a b

omit [Fintype V] in
/-- **Every pattern except 11 extends to a link.** -/
theorem Link.extend (hr : IsRays y) {S : Set V} {a b : V} (h : Link y S a b) (ab : a ≠ b) (α β : Prop) (n : ¬(α ∧ β)) :
    ∃ d, IsColouring y S d ∧ (a ∈ d ↔ α) ∧ (b ∈ d ↔ β) := by
  classical
  rcases h with ⟨rfl, -⟩ | h
  · refine ⟨{w | w = a ∧ α ∨ w = b ∧ β}, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro w (h | h); exacts [Or.inl h.1, Or.inr h.1]
    · rintro v (h | h) w (h' | h') ne
      exacts [(ne (h.1.trans h'.1.symm)).elim, (n ⟨h.2, h'.2⟩).elim, (n ⟨h'.2, h.2⟩).elim, (ne (h.1.trans h'.1.symm)).elim]
    · intro T hT hB
      have n01 := hr.ne_of_orth (hT 0 1 (by decide))
      have n02 := hr.ne_of_orth (hT 0 2 (by decide))
      have n12 := hr.ne_of_orth (hT 1 2 (by decide))
      exfalso
      rcases hB 0 with h0 | h0 <;> rcases hB 1 with h1 | h1 <;> rcases hB 2 with h2 | h2 <;>
        first | exact n01 (h0.trans h1.symm) | exact n02 (h0.trans h2.symm) | exact n12 (h1.trans h2.symm)
    · exact ⟨fun h => h.elim (·.2) fun h => (ab h.1).elim, fun h => Or.inl ⟨rfl, h⟩⟩
    · exact ⟨fun h => h.elim (fun h => (ab h.1.symm).elim) (·.2), fun h => Or.inr ⟨rfl, h⟩⟩
  · have := h.typ
    have m : (decide α, decide β) ∈ typ2 y S a b := by
      rw [this]
      intro e
      simp only [Prod.mk.injEq, decide_eq_true_eq] at e
      exact n e
    obtain ⟨c, h1, h2, h3⟩ := m
    exact ⟨c, h1, h2.symm.trans (by simp), h3.symm.trans (by simp)⟩

/-- **A link is not the gadget of Clifton**: otherwise the two triple blocks have at most 25 rays together, and zeros on two of the three marks of the smaller
one and on the third mark of the larger one give a colouring of everything. -/
theorem Joined.no_gadget (S : Setting y L x D) (J : Joined x D A B P a b) (hl : ∀ i, Link y (Block x D (P i)) (a i) (b i)) (i₀ : Fin 3)
    (hc : IsClifton y (Block x D (P i₀)) (a i₀) (b i₀)) (le : (Block x D A).ncard ≤ (Block x D B).ncard) : False := by
  classical
  have hr := S.rays
  have hu := S.unit
  have hd := S.moving.distinct
  have aA := fun i => ((J.trA _).2 ⟨i, rfl⟩)
  have bB := fun i => ((J.trB _).2 ⟨i, rfl⟩)
  have aP := fun i => ((J.trP i _).2 (Or.inl rfl))
  have bP := fun i => ((J.trP i _).2 (Or.inr rfl))
  -- different blocks
  have AB : A ≠ B := fun e => by
    obtain ⟨j, hj⟩ := (J.trB _).1 (e ▸ aA 0); exact J.ne 0 j hj
  have AP : ∀ i, A ≠ P i := fun i e => by
    obtain ⟨j, hj⟩ := (J.trA _).1 (e.symm ▸ bP i); exact J.ne j i hj.symm
  have BP : ∀ i, B ≠ P i := fun i e => by
    obtain ⟨j, hj⟩ := (J.trB _).1 (e.symm ▸ aP i); exact J.ne i j hj
  have PP : ∀ i j, i ≠ j → P i ≠ P j := fun i j ij e => by
    rcases (J.trP i _).1 (e.symm ▸ aP j) with h | h
    exacts [ij (J.injA h).symm, J.ne _ _ h]
  -- common rays
  have cAB : ∀ w ∈ Block x D A, w ∉ Block x D B := fun w h h' => by
    have hh := block_hinge hu hd h h' AB
    obtain ⟨i, hi⟩ := (J.trA w).1 ⟨h, hh⟩
    obtain ⟨j, hj⟩ := (J.trB w).1 ⟨h', hh⟩
    exact J.ne i j (hi.symm.trans hj)
  have cAP : ∀ i, ∀ w ∈ Block x D A, w ∈ Block x D (P i) → w = a i := fun i w h h' => by
    have hh := block_hinge hu hd h h' (AP i)
    refine ((J.trP i w).1 ⟨h', hh⟩).resolve_right fun e => ?_
    exact cAB w h (e ▸ (bB i).1)
  have cBP : ∀ i, ∀ w ∈ Block x D B, w ∈ Block x D (P i) → w = b i := fun i w h h' => by
    have hh := block_hinge hu hd h h' (BP i)
    refine ((J.trP i w).1 ⟨h', hh⟩).resolve_left fun e => ?_
    exact cAB w (e ▸ (aA i).1) h
  have cPP : ∀ i j, i ≠ j → ∀ w ∈ Block x D (P i), w ∉ Block x D (P j) := fun i j ij w h h' => by
    have hh := block_hinge hu hd h h' (PP i j ij)
    rcases (J.trP i w).1 ⟨h, hh⟩ with e | e <;> rcases (J.trP j w).1 ⟨h', hh⟩ with e' | e'
    exacts [ij (J.injA (e.symm.trans e')), J.ne _ _ (e.symm.trans e'), J.ne _ _ (e'.symm.trans e), ij (J.injB (e.symm.trans e'))]
  -- the sizes
  have size : (Block x D A).ncard + (Block x D B).ncard ≤ 25 := by
    have c8 : (Block x D (P i₀)).ncard = 8 := by
      obtain ⟨f, pf, -⟩ := hc; exact pf.card
    have c6 : 6 ≤ (Block x D (P i₀) \ {a i₀, b i₀}).ncard := by
      have := Set.ncard_sdiff_add_ncard_of_subset (s := {a i₀, b i₀}) (t := Block x D (P i₀))
        (by rintro w (rfl | rfl); exacts [(aP i₀).1, (bP i₀).1]) (Set.toFinite _)
      rw [Set.ncard_pair (J.ne _ _)] at this
      omega
    have d1 : Disjoint (Block x D A) (Block x D B) := Set.disjoint_left.2 cAB
    have d2 : Disjoint (Block x D A ∪ Block x D B) (Block x D (P i₀) \ {a i₀, b i₀}) := by
      rw [Set.disjoint_left]
      rintro w (h | h) ⟨h', k⟩
      exacts [k (Or.inl (cAP _ w h h')), k (Or.inr (cBP _ w h h'))]
    have := Set.ncard_le_ncard (Set.subset_univ (Block x D A ∪ Block x D B ∪ (Block x D (P i₀) \ {a i₀, b i₀}))) (Set.toFinite _)
    rw [Set.ncard_union_eq d2 (Set.toFinite _) (Set.toFinite _), Set.ncard_union_eq d1 (Set.toFinite _) (Set.toFinite _), Set.ncard_univ,
      Nat.card_eq_fintype_card] at this
    have := S.small
    omega
  have three : 3 ≤ (Block x D A).ncard := by
    have := Set.ncard_le_ncard (show Set.range a ⊆ Block x D A by rintro _ ⟨i, rfl⟩; exact (aA i).1) (Set.toFinite _)
    rw [← Set.image_univ, Set.ncard_image_of_injective _ J.injA, Set.ncard_univ] at this
    simpa using this
  -- the colourings
  obtain ⟨j, k, jk⟩ : ∃ j k : Fin 3, ∀ i, i = i₀ ∨ i = j ∨ i = k :=
    (show ∀ i₀ : Fin 3, ∃ j k : Fin 3, ∀ i, i = i₀ ∨ i = j ∨ i = k by decide) i₀
  obtain ⟨c, hcA, cj, ck⟩ := two_zeros hr S.h20 (LowMates.oneNeeds_mono (by norm_num) S.h24) (show (Block x D A).ncard ≤ 18 by omega) (aA j).1 (aA k).1
  obtain ⟨d, hdB, d0⟩ := one_zero hr S.h24 (show (Block x D B).ncard < 24 by omega) (bB i₀).1
  have ex : ∀ i, ∃ e, IsColouring y (Block x D (P i)) e ∧ (a i ∈ e ↔ a i ∈ c) ∧ (b i ∈ e ↔ b i ∈ d) := fun i => by
    refine (hl i).extend hr (J.ne i i) _ _ ?_
    rintro ⟨h1, h2⟩
    rcases jk i with rfl | rfl | rfl
    exacts [d0 h2, cj h1, ck h1]
  choose e he ea eb using ex
  let T : Option (Option (Fin 3)) → Set V := fun o => o.elim (Block x D A) fun o => o.elim (Block x D B) fun i => Block x D (P i)
  let C : Option (Option (Fin 3)) → Set V := fun o => o.elim c fun o => o.elim d e
  have cover : ∀ Q, (Block x D Q).Nonempty → ∃ o, Block x D Q ⊆ T o := fun Q hQ => by
    rcases J.all Q hQ with rfl | rfl | ⟨i, rfl⟩
    exacts [⟨none, le_rfl⟩, ⟨some none, le_rfl⟩, ⟨some (some i), le_rfl⟩]
  refine glue_all S.crit.ks T C ?_ ?_ ?_ ?_
  · rintro (_ | _ | i)
    exacts [hcA, hdB, he i]
  · rintro (_ | _ | i) (_ | _ | i') w h h' m
    · exact m
    · exact (cAB w h h').elim
    · have k := cAP i' w h h'
      subst k; exact (ea i').2 m
    · exact (cAB w h' h).elim
    · exact m
    · have k := cBP i' w h h'
      subst k; exact (eb i').2 m
    · have k := cAP i w h' h
      subst k; exact (ea i).1 m
    · have k := cBP i w h' h
      subst k; exact (eb i).1 m
    · by_cases ii : i = i'
      · subst ii; exact m
      · exact (cPP i i' ii w h h').elim
  · intro u w o
    have k := edge_block (D := D) hr hu S.pos.coord o
    obtain ⟨i, hi⟩ := cover _ ⟨u, k.1⟩
    exact ⟨i, hi k.1, hi k.2⟩
  · intro R hR
    have k := base_block (D := D) hr hu S.pos.coord hR
    obtain ⟨i, hi⟩ := cover _ ⟨_, k 0⟩
    exact ⟨i, fun j => hi (k j)⟩

/-- **The theorem for one derivation.** -/
theorem eight (S : Setting y L x D) : 8 ≤ {v | Hinge x D v}.ncard := by
  by_contra k
  obtain ⟨A, B, P, a, b, J⟩ := joined_of S (by omega)
  have hl : ∀ i, Link y (Block x D (P i)) (a i) (b i) := fun i => by
    rcases two_block S (J.ne i i) (J.trP i) with h | h | h
    exacts [Or.inl h, Or.inr h, by omega]
  by_cases g : ∃ i, IsClifton y (Block x D (P i)) (a i) (b i)
  · obtain ⟨i, hi⟩ := g
    rcases le_total (Block x D A).ncard (Block x D B).ncard with h | h
    · exact J.no_gadget S hl i hi h
    · refine J.symm.no_gadget S (fun i => ?_) i (ForcedOne24.clifton_symm hi) h
      rcases hl i with ⟨e, o⟩ | h
      · exact Or.inl ⟨by rw [e, Set.pair_comm], sym0 o⟩
      · exact Or.inr (ForcedOne24.clifton_symm h)
  · push Not at g
    have o : ∀ i, x (a i) ⬝ᵥ x (b i) = 0 := fun i => (orth_iff S.pos.coord).2 ((hl i).resolve_right (g i)).2
    have aA := fun i => ((J.trA _).2 ⟨i, rfl⟩).1
    have bB := fun i => ((J.trB _).2 ⟨i, rfl⟩).1
    have e := contacts S.unit S.moving.distinct ⟨_, aA 0⟩ ⟨_, bB 0⟩ aA bB J.injA J.injB o
    obtain ⟨j, hj⟩ := (J.trB _).1 (e ▸ ((J.trA _).2 ⟨0, rfl⟩))
    exact J.ne 0 j hj

end EightHinges
