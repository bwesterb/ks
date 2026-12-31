import SharedPair.Nine

/-!
# From a choice of boundary rays to all bases

`weave`: a set of rays and the shared rays of a matching.  `closing`: the decomposition `S`, `P`, `C` of a list; a set `c` with a boundary ray for
the parts that need one; the rays in `K` stay in the set; `W` is a part of `S` that is matched into the parts beside it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds
open NoFourfold (NoSquare)

namespace OneHighRay
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)}

/-- **A set `b` and the shared rays of a matching of `M`**; `b` stays. -/
theorem weave {M : Finset (Finset V)} (hM : Matchable (baseGraph V) M) {b : Set V} (hb : Ind G b)
    (two : ∀ A ∈ M, ∀ B ∈ M, ∀ C ∈ M, ∀ v, v ∈ A → v ∈ B → v ∈ C → A = B ∨ A = C ∨ B = C)
    (share : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → ∀ u v, u ∈ A → v ∈ A → u ∈ B → v ∈ B → u = v)
    (only : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → ∀ v, v ∈ A → v ∈ B → ∀ w, (w ∈ b ∨ ∃ C ∈ M, w ∈ C) → G.Adj v w → w ∈ A ∨ w ∈ B)
    (away : ∀ v ∈ b, ∀ A ∈ M, v ∉ A) :
    ∃ c', Ind G c' ∧ b ⊆ c' ∧ (∀ A ∈ M, ∃ v ∈ A, v ∈ c') ∧ ∀ v ∈ c', v ∈ b ∨ ∃ A ∈ M, ∃ B ∈ M, A ≠ B ∧ v ∈ A ∧ v ∈ B := by
  obtain ⟨m, hm⟩ := hM
  refine ⟨{v | (∃ A ∈ M, v ∈ A ∧ v ∈ m A) ∨ v ∈ b}, ?_, fun v hv => Or.inr hv, fun A hA => ?_, ?_⟩
  · rintro v (⟨A, hA, v1, v2⟩ | v0) w (⟨B, hB, w1, w2⟩ | w0) e
    · have hA' := hm A hA
      have hB' := hm B hB
      have : v ∈ B ∧ v ∈ m B := by
        rcases only A hA _ hA'.1 hA'.2.1.1 v v1 v2 w (Or.inr ⟨B, hB, w1⟩) e with h3 | h3
        · rcases two _ hA _ hB _ hB'.1 w h3 w1 w2 with e1 | e1 | e1
          · exact ⟨e1 ▸ v1, e1 ▸ v2⟩
          · rw [e1, hB'.2.2] at v2; exact ⟨v2, e1 ▸ v1⟩
          · exact absurd e1 hB'.2.1.1
        · have := hA'.2.2
          rcases two _ hA'.1 _ hB _ hB'.1 w h3 w1 w2 with e1 | e1 | e1
          · rw [e1] at this; exact ⟨e1 ▸ v2, this ▸ v1⟩
          · rw [e1, hB'.2.2] at this; exact ⟨this ▸ v1, e1 ▸ v2⟩
          · exact absurd e1 hB'.2.1.1
      exact e.ne (share _ hB _ hB'.1 hB'.2.1.1 v w this.1 w1 this.2 w2)
    · have hA' := hm A hA
      rcases only A hA _ hA'.1 hA'.2.1.1 v v1 v2 w (Or.inl w0) e with h3 | h3
      · exact away w w0 _ hA h3
      · exact away w w0 _ hA'.1 h3
    · have hB' := hm B hB
      rcases only B hB _ hB'.1 hB'.2.1.1 w w1 w2 v (Or.inl v0) e.symm with h3 | h3
      · exact away v v0 _ hB h3
      · exact away v v0 _ hB'.1 h3
    · exact hb v v0 w w0 e
  · obtain ⟨h1, ⟨-, v, h3, h4⟩, -⟩ := hm A hA
    exact ⟨v, h3, Or.inl ⟨A, hA, h3, h4⟩⟩
  · rintro v (⟨A, hA, h1, h2⟩ | h)
    · exact Or.inr ⟨A, hA, m A, (hm A hA).1, (hm A hA).2.1.1, h1, h2⟩
    · exact Or.inl h

variable {S C : Finset (Finset V)} {P : Finset (Finset (Finset V))}

/-- A ray of `K` is a boundary ray of `D`. -/
def Kept (K : Set V) (D : Finset (Finset V)) : Prop := ∃ m ∈ K, IsBoundary D m

/-- **The closing lemma.** -/
theorem closing (Q : Setting G T) (hs : Strict (baseGraph V) T S P C) {c K : Set V} (hc : Ind G c) (hKc : K ⊆ c)
    {W : Finset (Finset V)} (hWS : W ⊆ S)
    (kbase : ∀ m ∈ K, ∃ A ∈ T, m ∈ A ∧ (∀ B ∈ T, m ∈ B → B = A) ∧ A ∉ C ∧ A ∉ W)
    (kone : ∀ D ∈ P, ∀ m ∈ K, ∀ m' ∈ K, IsBoundary D m → IsBoundary D m' → m = m')
    (hallW : ∀ X ⊆ W, X.card ≤ ((nbh (baseGraph V) P X).filter fun D => ¬Kept K D).card)
    (tight : ((nbh (baseGraph V) P W).filter fun D => ¬Kept K D).card ≤ W.card)
    (hallS : ∀ X ⊆ S, (∀ A ∈ X, A ∉ W ∧ ∀ m ∈ K, m ∉ A) →
      X.card ≤ ((nbh (baseGraph V) P X).filter fun D => ¬Kept K D ∧ D ∉ nbh (baseGraph V) P W).card)
    (hch : ∀ D ∈ P, ¬Kept K D → D ∉ nbh (baseGraph V) P W → ∃ v ∈ c, IsBoundary D v)
    (out : ∀ u ∈ c, (∀ A ∈ T, u ∉ A) → ∀ w, IsShared T w → ¬G.Adj u w) :
    ∃ c', Ind G c' ∧ (∀ A ∈ T, ∃ v ∈ A, v ∈ c') ∧ K ⊆ c' ∧ (∀ u ∈ c, (∀ A ∈ T, u ∉ A) → u ∈ c') ∧ ∀ v ∈ c', v ∈ c ∨ IsShared T v := by
  set H := baseGraph V with hH
  set N := nbh H P W with hN
  have inT : ∀ D ∈ P, ∀ A ∈ D, A ∈ T ∧ A ∉ S := fun D hD A hA => Finset.mem_sdiff.1 ((hs.parts.part D hD).1 hA)
  have CT : ∀ A ∈ C, A ∈ T ∧ A ∉ S := fun A hA => Finset.mem_sdiff.1 (hs.subC hA)
  have ST : ∀ A ∈ S, A ∈ T := fun A hA => hs.parts.sub hA
  have WT : ∀ A ∈ W, A ∈ T := fun A hA => ST A (hWS hA)
  have adj : ∀ {A B : Finset V} {v : V}, A ≠ B → v ∈ A → v ∈ B → H.Adj A B := fun n h1 h2 => ⟨n, _, h1, h2⟩
  -- the parts and the vertices of `S` that are still free
  set P₁ := P.filter fun D => ¬Kept K D ∧ D ∉ N with hP1
  set S₁ := S.filter fun A => A ∉ W ∧ ∀ m ∈ K, m ∉ A with hS1
  set U := S₁ ∪ P₁.biUnion id with hU
  have mP1 : ∀ D ∈ P₁, D ∈ P ∧ ¬Kept K D ∧ D ∉ N := fun D hD => Finset.mem_filter.1 hD
  have mS1 : ∀ A ∈ S₁, A ∈ S ∧ A ∉ W ∧ ∀ m ∈ K, m ∉ A := fun A hA => Finset.mem_filter.1 hA
  have mU : ∀ A, A ∈ U ↔ A ∈ S₁ ∨ ∃ D ∈ P₁, A ∈ D := fun A => by simp [hU]
  have UT : U ⊆ T := fun A hA => by
    rcases (mU A).1 hA with h | ⟨D, hD, h⟩
    · exact ST A (mS1 A h).1
    · exact (inT D (mP1 D hD).1 A h).1
  have PU : P₁.biUnion id ⊆ T := Finset.subset_union_right.trans UT
  -- 1. all bases in the free parts
  have ex : ∀ D ∈ P₁, ∃ v ∈ c, IsBoundary D v := fun D hD => hch D (mP1 D hD).1 (mP1 D hD).2.1 (mP1 D hD).2.2
  obtain ⟨c₁, i1, m1, f1⟩ : ∃ c₁, Ind G c₁ ∧ (∀ A ∈ P₁.biUnion id, ∃ v ∈ A, v ∈ c₁) ∧ ∀ v ∈ c₁, (v ∈ c ∨ IsShared T v ∧ ∀ m ∈ K, ¬G.Adj v m) ∧ ∃ D ∈ P₁, ∃ A ∈ D, v ∈ A := by
    rcases P₁.eq_empty_or_nonempty with e | ⟨D₀, hD0⟩
    · exact ⟨∅, fun a ha => absurd ha (by simp), by simp [e], fun v hv => absurd hv (by simp)⟩
    have : Nonempty V := ⟨(ex D₀ hD0).choose⟩
    choose! b hbc hb using ex
    have hex : ∀ D ∈ P₁, ∃ A ∈ D, b D ∈ A := fun D hD => (hb D hD).1
    choose! a ha hba using hex
    have dd : ∀ D ∈ P₁, ∀ D' ∈ P₁, ∀ A, A ∈ D.erase (a D) → A ∈ D'.erase (a D') → D = D' := fun D hD D' hD' A h1 h2 =>
      hs.parts.disj D (mP1 D hD).1 D' (mP1 D' hD').1 A (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)
    have hmat : Matchable H (P₁.biUnion fun D => D.erase (a D)) := matchable_biUnion dd fun D hD => hs.critical D (mP1 D hD).1 _ (ha D hD)
    have hM : ∀ A ∈ P₁.biUnion (fun D => D.erase (a D)), ∃ D ∈ P₁, A ∈ D ∧ A ≠ a D := fun A hA => by
      obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.1 hA; exact ⟨D, hD, Finset.mem_of_mem_erase h, (Finset.mem_erase.1 h).1⟩
    have hMT : ∀ A ∈ P₁.biUnion (fun D => D.erase (a D)), A ∈ T := fun A hA => by
      obtain ⟨D, hD, h, -⟩ := hM A hA; exact (inT D (mP1 D hD).1 A h).1
    obtain ⟨c₁, k1, k2, k3, k4⟩ := weave (G := G) hmat (b := {v | ∃ D ∈ P₁, v = b D})
      (by rintro _ ⟨D, hD, rfl⟩ _ ⟨D', hD', rfl⟩; exact hc _ (hbc D hD) _ (hbc D' hD'))
      (fun A hA B hB C hC => Q.plain.two A (hMT A hA) B (hMT B hB) C (hMT C hC))
      (fun A hA B hB n u v h1 h2 h3 h4 => Q.share (hMT A hA) (hMT B hB) n h1 h2 h3 h4)
      (fun A hA B hB n v h1 h2 w hw e => by
        have hw' : ∃ C ∈ T, w ∈ C := by
          rcases hw with ⟨D, hD, rfl⟩ | ⟨C, hC, h⟩
          · exact ⟨_, (inT D (mP1 D hD).1 _ (ha D hD)).1, hba D hD⟩
          · exact ⟨C, hMT C hC, h⟩
        obtain ⟨C, hC, h⟩ := hw'
        exact Q.plain.only A (hMT A hA) B (hMT B hB) n v h1 h2 C hC w h e)
      (by
        rintro _ ⟨D, hD, rfl⟩ A hA hv
        obtain ⟨D', hD', h1, h2⟩ := hM A hA
        have e : A = a D := by
          by_contra n
          have : A ∈ D := hs.parts.closed D (mP1 D hD).1 _ (ha D hD) A (Finset.mem_sdiff.2 (inT D' (mP1 D' hD').1 A h1)) (adj (Ne.symm n) (hba D hD) hv)
          exact n ((hb D hD).2 A this _ (ha D hD) hv (hba D hD))
        obtain rfl := hs.parts.disj D (mP1 D hD).1 D' (mP1 D' hD').1 _ (ha D hD) (e ▸ h1)
        exact h2 e)
    refine ⟨c₁, k1, fun A hA => ?_, fun v hv => ?_⟩
    · obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.1 hA
      by_cases e : A = a D
      · exact ⟨b D, e ▸ hba D hD, k2 ⟨D, hD, rfl⟩⟩
      · exact k3 A (Finset.mem_biUnion.2 ⟨D, hD, Finset.mem_erase.2 ⟨e, h⟩⟩)
    · rcases k4 v hv with ⟨D, hD, rfl⟩ | ⟨A, hA, B, hB, n, h1, h2⟩
      · exact ⟨Or.inl (hbc D hD), D, hD, a D, ha D hD, hba D hD⟩
      · obtain ⟨D, hD, h, -⟩ := hM A hA
        obtain ⟨D', hD', h', -⟩ := hM B hB
        refine ⟨Or.inr ⟨⟨A, hMT A hA, B, hMT B hB, n, h1, h2⟩, fun m hm e => ?_⟩, D, hD, A, h, h1⟩
        obtain ⟨X, hX, x1, x2, -⟩ := kbase m hm
        have key : ∀ D ∈ P₁, X ∉ D := fun D hD hXD => (mP1 D hD).2.1 ⟨m, hm, ⟨X, hXD, x1⟩, fun Y hY Z hZ y z =>
          (x2 Y (inT D (mP1 D hD).1 Y hY).1 y).trans (x2 Z (inT D (mP1 D hD).1 Z hZ).1 z).symm⟩
        rcases Q.plain.only A (hMT A hA) B (hMT B hB) n v h1 h2 X hX m x1 e with r | r
        · exact key D hD (x2 A (hMT A hA) r ▸ h)
        · exact key D' hD' (x2 B (hMT B hB) r ▸ h')
  -- 2. the free vertices of `S`
  have dec : Decomposition H U S₁ P₁ :=
    { sub := Finset.subset_union_left
      part := fun D hD => ⟨fun A hA => Finset.mem_sdiff.2 ⟨(mU A).2 (Or.inr ⟨D, hD, hA⟩), fun h => (inT D (mP1 D hD).1 A hA).2 (mS1 A h).1⟩,
        (hs.parts.part D (mP1 D hD).1).2⟩
      disj := fun D hD D' hD' => hs.parts.disj D (mP1 D hD).1 D' (mP1 D' hD').1
      closed := fun D hD a ha b hb hab => by
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
        obtain ⟨D', hD', h3⟩ := ((mU b).1 h1).resolve_left h2
        exact hs.parts.closed D (mP1 D hD).1 a ha b (Finset.mem_sdiff.2 (inT D' (mP1 D' hD').1 b h3)) hab
      cover := fun a ha h => ((mU a).1 ha).resolve_left h
      critical := fun D hD => hs.critical D (mP1 D hD).1
      hall := fun X hX => (hallS X (fun A hA => (mS1 A (hX hA)).1) fun A hA => (mS1 A (hX hA)).2).trans (Finset.card_le_card fun D hD => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hD
        obtain ⟨h3, h4⟩ := mem_nbh.1 h1
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h3, h2⟩, h4⟩) }
  obtain ⟨c₂, i2, m2, -, f2⟩ := finish (Q.mono UT) (R := fun _ => True) (by rw [use_true]; exact dec) i1 (fun _ _ => trivial) fun A hA hAS => by
    obtain ⟨D, hD, h⟩ := ((mU A).1 hA).resolve_left hAS
    exact m1 A (Finset.mem_biUnion.2 ⟨D, hD, h⟩)
  -- 3. the rest
  have hole : ∀ D, ∃ A, D ∈ P → Kept K D → A ∈ D ∧ ∃ m ∈ K, IsBoundary D m ∧ m ∈ A := fun D => by
    by_cases h : D ∈ P ∧ Kept K D
    · obtain ⟨hD, m, hm, h1⟩ := h
      obtain ⟨A, hA, h2⟩ := h1.1
      exact ⟨A, fun _ _ => ⟨hA, m, hm, h1, h2⟩⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose a ha using hole
  set N' := N.filter fun D => ¬Kept K D with hN'
  have mN' : ∀ D ∈ N', D ∈ P ∧ D ∈ N ∧ ¬Kept K D := fun D hD => ⟨(mem_nbh.1 (Finset.mem_filter.1 hD).1).1, Finset.mem_filter.1 hD⟩
  set M₁ := W ∪ N'.biUnion id with hM1
  set PK := P.filter (Kept K) with hPK
  have mPK : ∀ D ∈ PK, D ∈ P ∧ Kept K D := fun D hD => Finset.mem_filter.1 hD
  set M₂ := PK.biUnion fun D => D.erase (a D) with hM2
  have mM1 : ∀ A ∈ M₁, A ∈ W ∨ ∃ D ∈ N', A ∈ D := fun A hA => by simpa [hM1] using hA
  have mM2 : ∀ A ∈ M₂, ∃ D ∈ PK, A ∈ D ∧ A ≠ a D := fun A hA => by
    obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.1 hA; exact ⟨D, hD, Finset.mem_of_mem_erase h, (Finset.mem_erase.1 h).1⟩
  have d1 : Decomposition H M₁ W N' :=
    { sub := Finset.subset_union_left
      part := fun D hD => ⟨fun A hA => Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨D, hD, hA⟩), fun h => (inT D (mN' D hD).1 A hA).2 (hWS h)⟩,
        (hs.parts.part D (mN' D hD).1).2⟩
      disj := fun D hD D' hD' => hs.parts.disj D (mN' D hD).1 D' (mN' D' hD').1
      closed := fun D hD a ha b hb hab => by
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
        obtain ⟨D', hD', h3⟩ := (mM1 b h1).resolve_left h2
        exact hs.parts.closed D (mN' D hD).1 a ha b (Finset.mem_sdiff.2 (inT D' (mN' D' hD').1 b h3)) hab
      cover := fun a ha h => (mM1 a ha).resolve_left h
      critical := fun D hD => hs.critical D (mN' D hD).1
      hall := fun X hX => (hallW X hX).trans (Finset.card_le_card fun D hD => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hD
        obtain ⟨h3, s, hs', h4⟩ := mem_nbh.1 h1
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_nbh.2 ⟨h3, s, hX hs', h4⟩, h2⟩, s, hs', h4⟩) }
  have q1 : Matchable H M₁ := d1.matchable tight
  have q2 : Matchable H M₂ := matchable_biUnion (fun D hD D' hD' A h1 h2 =>
    hs.parts.disj D (mPK D hD).1 D' (mPK D' hD').1 A (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2))
    fun D hD => hs.critical D (mPK D hD).1 _ (ha D (mPK D hD).1 (mPK D hD).2).1
  have dis12 : Disjoint M₁ M₂ := Finset.disjoint_left.2 fun A h1 h2 => by
    obtain ⟨D, hD, h3, -⟩ := mM2 A h2
    rcases mM1 A h1 with h | ⟨D', hD', h⟩
    · exact (inT D (mPK D hD).1 A h3).2 (hWS h)
    · obtain rfl := hs.parts.disj D (mPK D hD).1 D' (mN' D' hD').1 A h3 h
      exact (mN' D hD').2.2 (mPK D hD).2
  have q12 := munion q1 q2 dis12
  have dis3 : Disjoint (M₁ ∪ M₂) C := Finset.disjoint_left.2 fun A h1 h2 => by
    rcases Finset.mem_union.1 h1 with h1 | h1
    · rcases mM1 A h1 with h | ⟨D, hD, h⟩
      · exact (CT A h2).2 (hWS h)
      · exact hs.disjC D (mN' D hD).1 A h h2
    · obtain ⟨D, hD, h, -⟩ := mM2 A h1; exact hs.disjC D (mPK D hD).1 A h h2
  have q := munion q12 hs.matched dis3
  set M := M₁ ∪ M₂ ∪ C with hMd
  have mM : ∀ A ∈ M, A ∈ T ∧ A ∉ U ∧ (A ∈ S → A ∈ W) ∧ ∀ D ∈ P₁, A ∉ D := fun A hA => by
    have key : ∀ D ∈ P, D ∉ P₁ → A ∈ D → A ∈ T ∧ A ∉ U ∧ (A ∈ S → A ∈ W) ∧ ∀ D ∈ P₁, A ∉ D := fun D hD hn h => by
      have h0 : ∀ D ∈ P₁, A ∉ D := fun D' hD' h' => hn (hs.parts.disj D hD D' (mP1 D' hD').1 A h h' ▸ hD')
      have := inT D hD A h
      exact ⟨this.1, fun hU => ((mU A).1 hU).elim (fun h => this.2 (mS1 A h).1) fun ⟨D', hD', h'⟩ => h0 D' hD' h', fun h => absurd h this.2, h0⟩
    rcases Finset.mem_union.1 hA with hA | hA
    · rcases Finset.mem_union.1 hA with hA | hA
      · rcases mM1 A hA with h | ⟨D, hD, h⟩
        · have h0 : ∀ D ∈ P₁, A ∉ D := fun D' hD' h' => (inT D' (mP1 D' hD').1 A h').2 (hWS h)
          exact ⟨WT A h, fun hU => ((mU A).1 hU).elim (fun h' => (mS1 A h').2.1 h) fun ⟨D', hD', h'⟩ => h0 D' hD' h', fun _ => h, h0⟩
        · exact key D (mN' D hD).1 (fun h' => (mP1 D h').2.2 (mN' D hD).2.1) h
      · obtain ⟨D, hD, h, -⟩ := mM2 A hA
        exact key D (mPK D hD).1 (fun h' => (mP1 D h').2.1 (mPK D hD).2) h
    · have h0 : ∀ D ∈ P₁, A ∉ D := fun D' hD' h' => hs.disjC D' (mP1 D' hD').1 A h' hA
      exact ⟨(CT A hA).1, fun hU => ((mU A).1 hU).elim (fun h' => (CT A hA).2 (mS1 A h').1) fun ⟨D', hD', h'⟩ => h0 D' hD' h', fun h => absurd h (CT A hA).2, h0⟩
  -- where a ray of `c₂` lies
  have w2 : ∀ v ∈ c₂, (v ∈ c ∨ IsShared T v ∧ ∀ m ∈ K, ¬G.Adj v m) ∧ (∃ A ∈ T, v ∈ A) ∧ ∀ A ∈ M, v ∉ A := fun v hv => by
    rcases f2 v hv with h | ⟨A, hA, B, hB, n, h1, h2⟩
    · obtain ⟨g1, D, hD, B, hB, g2⟩ := f1 v h
      have hBT := inT D (mP1 D hD).1 B hB
      refine ⟨g1, ⟨B, hBT.1, g2⟩, fun A hA hvA => ?_⟩
      obtain ⟨k1, k2, k3, k4⟩ := mM A hA
      have n : A ≠ B := fun e => k4 D hD (e ▸ hB)
      by_cases hAS : A ∈ S
      · exact (mP1 D hD).2.2 (mem_nbh.2 ⟨(mP1 D hD).1, A, k3 hAS, B, hB, adj n hvA g2⟩)
      · exact k4 D hD (hs.parts.closed D (mP1 D hD).1 B hB A (Finset.mem_sdiff.2 ⟨k1, hAS⟩) (adj n.symm g2 hvA))
    · refine ⟨Or.inr ⟨⟨A, UT hA, B, UT hB, n, h1, h2⟩, fun m hm e => ?_⟩, ⟨A, UT hA, h1⟩, fun X hX hvX => ?_⟩
      · obtain ⟨X, hX, x1, x2, -⟩ := kbase m hm
        have key : X ∉ U := fun h => by
          rcases (mU X).1 h with h | ⟨D, hD, h⟩
          · exact (mS1 X h).2.2 m hm x1
          · exact (mP1 D hD).2.1 ⟨m, hm, ⟨X, h, x1⟩, fun Y hY Z hZ y z =>
              (x2 Y (inT D (mP1 D hD).1 Y hY).1 y).trans (x2 Z (inT D (mP1 D hD).1 Z hZ).1 z).symm⟩
        rcases Q.plain.only A (UT hA) B (UT hB) n v h1 h2 X hX m x1 e with r | r
        · exact key (x2 A (UT hA) r ▸ hA)
        · exact key (x2 B (UT hB) r ▸ hB)
      · obtain ⟨k1, k2, -, -⟩ := mM X hX
        rcases Q.plain.two A (UT hA) B (UT hB) X k1 v h1 h2 hvX with e | e | e
        · exact n e
        · exact k2 (e ▸ hA)
        · exact k2 (e ▸ hB)
  let O : Set V := {u | u ∈ c ∧ ∀ A ∈ T, u ∉ A}
  have side : ∀ v ∈ c₂, ∀ w, w ∈ K ∨ w ∈ O → ¬G.Adj v w := fun v hv w hw e => by
    obtain ⟨g1, -, -⟩ := w2 v hv
    rcases g1 with g1 | ⟨g1, g2⟩
    · exact hc v g1 w (hw.elim (fun h => hKc h) fun h => h.1) e
    · rcases hw with hw | hw
      · exact g2 w hw e
      · exact out w hw.1 hw.2 v g1 e.symm
  have cc : ∀ v, v ∈ K ∨ v ∈ O → v ∈ c := fun v h => h.elim (fun h => hKc h) fun h => h.1
  obtain ⟨c₃, k1, k2, k3, k4⟩ := weave (G := G) q (b := {v | v ∈ c₂ ∨ v ∈ K ∨ v ∈ O})
    (by
      rintro v (h1 | h1) w (h2 | h2) e
      · exact i2 v h1 w h2 e
      · exact side v h1 w h2 e
      · exact side w h2 v h1 e.symm
      · exact hc v (cc v h1) w (cc w h2) e)
    (fun A hA B hB C hC => Q.plain.two A (mM A hA).1 B (mM B hB).1 C (mM C hC).1)
    (fun A hA B hB n u v h1 h2 h3 h4 => Q.share (mM A hA).1 (mM B hB).1 n h1 h2 h3 h4)
    (fun A hA B hB n v h1 h2 w hw e => by
      have fin : (∃ C ∈ T, w ∈ C) → w ∈ A ∨ w ∈ B := fun ⟨C, hC, h⟩ => Q.plain.only A (mM A hA).1 B (mM B hB).1 n v h1 h2 C hC w h e
      rcases hw with (h | h | h) | ⟨C, hC, h⟩
      · exact fin (w2 w h).2.1
      · obtain ⟨X, hX, x1, -⟩ := kbase w h; exact fin ⟨X, hX, x1⟩
      · exact absurd e.symm (out w h.1 h.2 v ⟨A, (mM A hA).1, B, (mM B hB).1, n, h1, h2⟩)
      · exact fin ⟨C, (mM C hC).1, h⟩)
    (by
      rintro v (h | h | h) A hA hvA
      · exact (w2 v h).2.2 A hA hvA
      · obtain ⟨X, hX, x1, x2, x3, x4⟩ := kbase v h
        obtain rfl := x2 A (mM A hA).1 hvA
        rcases Finset.mem_union.1 hA with hA' | hA'
        · rcases Finset.mem_union.1 hA' with hA' | hA'
          · rcases mM1 A hA' with h' | ⟨D, hD, h'⟩
            · exact x4 h'
            · exact (mN' D hD).2.2 ⟨v, h, ⟨A, h', x1⟩, fun Y hY Z hZ y z =>
                (x2 Y (inT D (mN' D hD).1 Y hY).1 y).trans (x2 Z (inT D (mN' D hD).1 Z hZ).1 z).symm⟩
          · obtain ⟨D, hD, h', n⟩ := mM2 A hA'
            have hbd : IsBoundary D v := ⟨⟨A, h', x1⟩, fun Y hY Z hZ y z =>
                (x2 Y (inT D (mPK D hD).1 Y hY).1 y).trans (x2 Z (inT D (mPK D hD).1 Z hZ).1 z).symm⟩
            obtain ⟨y1, m, hm, y2, y3⟩ := ha D (mPK D hD).1 (mPK D hD).2
            obtain rfl := kone D (mPK D hD).1 m hm v h y2 hbd
            exact n (x2 _ (inT D (mPK D hD).1 _ y1).1 y3).symm
        · exact x3 hA'
      · exact h.2 A (mM A hA).1 hvA)
  refine ⟨c₃, k1, fun A hA => ?_, fun m hm => k2 (Or.inr (Or.inl hm)), fun u hu hn => k2 (Or.inr (Or.inr ⟨hu, hn⟩)), fun v hv => ?_⟩
  · by_cases hAM : A ∈ M
    · exact k3 A hAM
    by_cases hAK : ∃ m ∈ K, m ∈ A
    · obtain ⟨m, hm, h⟩ := hAK; exact ⟨m, h, k2 (Or.inr (Or.inl hm))⟩
    push Not at hAK
    have : A ∈ U := by
      refine (mU A).2 ?_
      by_cases hAS : A ∈ S
      · exact Or.inl (Finset.mem_filter.2 ⟨hAS, fun h => hAM (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))), hAK⟩)
      · obtain ⟨D, hD, h⟩ := (hs.cover A hA hAS).resolve_right fun h => hAM (Finset.mem_union_right _ h)
        refine Or.inr ⟨D, Finset.mem_filter.2 ⟨hD, fun hk => ?_, fun hn => ?_⟩, h⟩
        · obtain ⟨y1, m, hm, y2, y3⟩ := ha D hD hk
          by_cases e : A = a D
          · exact hAK m hm (e ▸ y3)
          · exact hAM (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨D, Finset.mem_filter.2 ⟨hD, hk⟩, Finset.mem_erase.2 ⟨e, h⟩⟩)))
        · by_cases hk : Kept K D
          · obtain ⟨y1, m, hm, y2, y3⟩ := ha D hD hk
            by_cases e : A = a D
            · exact hAK m hm (e ▸ y3)
            · exact hAM (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨D, Finset.mem_filter.2 ⟨hD, hk⟩, Finset.mem_erase.2 ⟨e, h⟩⟩)))
          · exact hAM (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨D, Finset.mem_filter.2 ⟨hn, hk⟩, h⟩))))
    obtain ⟨v, h1, h2⟩ := m2 A this
    exact ⟨v, h1, k2 (Or.inl h2)⟩
  · rcases k4 v hv with (h | h | h) | ⟨A, hA, B, hB, n, h1, h2⟩
    · exact (w2 v h).1.imp id And.left
    · exact Or.inl (hKc h)
    · exact Or.inl h.1
    · exact Or.inr ⟨A, (mM A hA).1, B, (mM B hB).1, n, h1, h2⟩

end OneHighRay
