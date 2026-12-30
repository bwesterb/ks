import TwoExtraEnds.Strict
import SharedDegree.Main
import OneException.Matching

/-!
# From matchings to colourings

`Use R`: the graph of bases with only the shared rays that satisfy `R` as edges.
* `repair`: the edge rays of a matching together with a colouring outside the matched bases.
* `finish`: a colouring that meets all bases outside `S` gives a colouring of all bases.
-/

open Classical
open SharedDegree

namespace TwoExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {R : V → Prop}

/-- Two bases are joined if they share a ray that satisfies `R`. -/
def Use (R : V → Prop) : SimpleGraph (Finset V) where
  Adj A B := A ≠ B ∧ ∃ v, R v ∧ v ∈ A ∧ v ∈ B
  symm := ⟨fun _ _ ⟨n, v, h0, h1, h2⟩ => ⟨n.symm, v, h0, h2, h1⟩⟩
  loopless := ⟨fun _ n => n.1 rfl⟩

theorem use_le : Use R ≤ baseGraph V := fun _ _ ⟨n, v, _, h1, h2⟩ => ⟨n, v, h1, h2⟩

theorem use_true : Use (fun _ : V => True) = baseGraph V := by
  ext A B; exact ⟨fun h => use_le h, fun ⟨n, v, h1, h2⟩ => ⟨n, v, trivial, h1, h2⟩⟩

theorem Matchable.mono {W : Type*} {H H' : SimpleGraph W} (h : H ≤ H') {U : Finset W} (hU : Matchable H U) : Matchable H' U := by
  obtain ⟨m, hm⟩ := hU; exact ⟨m, fun a ha => ⟨(hm a ha).1, h (hm a ha).2.1, (hm a ha).2.2⟩⟩

theorem munion {H : SimpleGraph (Finset V)} {M N : Finset (Finset V)} (hM : Matchable H M) (hN : Matchable H N)
    (hd : Disjoint M N) : Matchable H (M ∪ N) := by
  convert OneException.matchable_union hM hN hd

/-- No two members joined. -/
abbrev Ind (G : SimpleGraph V) (c : Set V) : Prop := ∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b

/-- `v` lies in two bases of the list. -/
def IsShared (T : Finset (Finset V)) (v : V) : Prop := ∃ A ∈ T, ∃ B ∈ T, A ≠ B ∧ v ∈ A ∧ v ∈ B

theorem _root_.SharedDegree.Setting.mono (S : Setting G T) {T₀ : Finset (Finset V)} (h : T₀ ⊆ T) : Setting G T₀ :=
  ⟨S.square, fun t ht => S.three t (h ht), ⟨fun t ht => S.plain.clique t (h ht),
    fun A hA B hB C hC => S.plain.two A (h hA) B (h hB) C (h hC),
    fun A hA B hB n v h1 h2 C hC => S.plain.only A (h hA) B (h hB) n v h1 h2 C (h hC)⟩⟩

/-- **Selecting the edge rays of a matching** `M`. -/
theorem repair (S : Setting G T) {M : Finset (Finset V)} (hMT : M ⊆ T) (hM : Matchable (Use R) M) {c : Set V}
    (hc : Ind G c) (hR : ∀ v ∈ c, R v) (hr : ∀ A ∈ T, A ∉ M → ∃ v ∈ A, v ∈ c ∧ ∀ C ∈ M, v ∉ C) :
    ∃ c', Ind G c' ∧ (∀ A ∈ T, ∃ v ∈ A, v ∈ c') ∧ (∀ v ∈ c', R v) ∧ ∀ v ∈ c', v ∈ c ∨ IsShared T v := by
  obtain ⟨m, hm⟩ := hM
  have key : ∀ A ∈ M, ∀ v, v ∈ A → v ∈ m A → ∀ C ∈ T, ∀ w ∈ C, G.Adj v w → w ∈ A ∨ w ∈ m A :=
    fun A hA v h1 h2 C hC w hw e => S.plain.only _ (hMT hA) _ (hMT (hm A hA).1) (hm A hA).2.1.1 v h1 h2 C hC w hw e
  refine ⟨{v | (∃ A ∈ M, R v ∧ v ∈ A ∧ v ∈ m A) ∨ v ∈ c ∧ (∃ A ∈ T, v ∈ A) ∧ ∀ A ∈ M, v ∉ A}, ?_, fun A hA => ?_, ?_, ?_⟩
  · rintro v (⟨A, hA, -, v1, v2⟩ | ⟨v0, ⟨A, hA, v1⟩, v2⟩) w (⟨B, hB, -, w1, w2⟩ | ⟨w0, ⟨B, hB, w1⟩, w2⟩) e
    · have hm' := hm B hB
      have : v ∈ B ∧ v ∈ m B := by
        rcases key A hA v v1 v2 B (hMT hB) w w1 e with h3 | h3
        · rcases S.plain.two _ (hMT hA) _ (hMT hB) _ (hMT hm'.1) w h3 w1 w2 with e1 | e1 | e1
          · exact ⟨e1 ▸ v1, e1 ▸ v2⟩
          · rw [e1, hm'.2.2] at v2; exact ⟨v2, e1 ▸ v1⟩
          · exact absurd e1 hm'.2.1.1
        · rcases S.plain.two _ (hMT (hm A hA).1) _ (hMT hB) _ (hMT hm'.1) w h3 w1 w2 with e1 | e1 | e1
          · have := (hm A hA).2.2
            rw [e1] at this
            exact ⟨e1 ▸ v2, this ▸ v1⟩
          · have := (hm A hA).2.2
            rw [e1, hm'.2.2] at this
            exact ⟨this ▸ v1, e1 ▸ v2⟩
          · exact absurd e1 hm'.2.1.1
      exact e.ne (S.share (hMT hB) (hMT hm'.1) hm'.2.1.1 this.1 w1 this.2 w2)
    · rcases key A hA v v1 v2 B hB w w1 e with h3 | h3
      · exact w2 _ hA h3
      · exact w2 _ (hm A hA).1 h3
    · rcases key B hB w w1 w2 A hA v v1 e.symm with h3 | h3
      · exact v2 _ hB h3
      · exact v2 _ (hm B hB).1 h3
    · exact hc v v0 w w0 e
  · by_cases hAM : A ∈ M
    · obtain ⟨h1, ⟨-, v, h2, h3, h4⟩, -⟩ := hm A hAM
      exact ⟨v, h3, Or.inl ⟨A, hAM, h2, h3, h4⟩⟩
    · obtain ⟨v, h1, h2, h3⟩ := hr A hA hAM
      exact ⟨v, h1, Or.inr ⟨h2, ⟨A, hA, h1⟩, h3⟩⟩
  · rintro v (⟨A, _, h, -⟩ | ⟨h, -⟩)
    · exact h
    · exact hR v h
  · rintro v (⟨A, hA, -, h1, h2⟩ | ⟨h, -⟩)
    · exact Or.inr ⟨A, hMT hA, m A, hMT (hm A hA).1, (hm A hA).2.1.1, h1, h2⟩
    · exact Or.inl h

/-- **A colouring outside `S` gives a colouring.** -/
theorem finish (Q : Setting G T) {S : Finset (Finset V)} {P : Finset (Finset (Finset V))} (hP : Decomposition (Use R) T S P)
    {c : Set V} (hc : Ind G c) (hR : ∀ v ∈ c, R v) (hm : ∀ A ∈ T, A ∉ S → ∃ v ∈ A, v ∈ c) :
    ∃ c', Ind G c' ∧ (∀ A ∈ T, ∃ v ∈ A, v ∈ c') ∧ (∀ v ∈ c', R v) ∧ ∀ v ∈ c', v ∈ c ∨ IsShared T v := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨X₀, hX₀⟩
  · exact ⟨c, hc, by simp, hR, fun v hv => Or.inl hv⟩
  obtain ⟨v₀, -⟩ := Finset.card_pos.1 (by rw [Q.three X₀ hX₀]; norm_num : 0 < X₀.card)
  have : Nonempty V := ⟨v₀⟩
  have inT : ∀ D ∈ P, ∀ A ∈ D, A ∈ T := fun D hD A hA => (Finset.mem_sdiff.1 ((hP.part D hD).1 hA)).1
  have notS : ∀ D ∈ P, ∀ A ∈ D, A ∉ S := fun D hD A hA => (Finset.mem_sdiff.1 ((hP.part D hD).1 hA)).2
  have hb : ∀ D ∈ P, ∃ v, IsBoundary D v ∧ v ∈ c := fun D hD =>
    boundary_of_colouring Q.plain (inT D hD) (hP.part D hD).2 hc fun t ht => hm t (inT D hD t ht) (notS D hD t ht)
  choose! b hb hbc using hb
  have hex : ∀ D ∈ P, ∃ A ∈ D, b D ∈ A := fun D hD => (hb D hD).1
  choose! hole hhole hbh using hex
  obtain ⟨f, hf, hfa⟩ := hP.exists_matching
  let C : Set P := {D | ∃ s ∈ S, b D ∈ s}
  have hg : ∀ D : C, ∃ s : S, b D ∈ (s : Finset V) := fun ⟨D, s, hs, h⟩ => ⟨⟨s, hs⟩, h⟩
  choose g hg using hg
  have ne_of_S : ∀ D ∈ P, ∀ A ∈ D, ∀ s ∈ S, A ≠ s := fun D hD A hA s hs e => notS D hD A hA (e ▸ hs)
  obtain ⟨h, hinj, hadj, hcov⟩ := swap (fun (s : S) (D : P) => ∃ a ∈ (D : Finset (Finset V)), (Use R).Adj s a) C f hf hfa g
    (fun ⟨D, hD⟩ ⟨D', hD'⟩ e => by
      have h1 := hg ⟨D, hD⟩
      have h2 := hg ⟨D', hD'⟩
      rw [← e] at h2
      set s := g ⟨D, hD⟩
      by_contra hne
      have hne' : (D : Finset (Finset V)) ≠ D' := fun e => hne (Subtype.ext (Subtype.ext e))
      by_cases ev : b D = b D'
      · have h3 := hbh _ D'.2
        rw [← ev] at h3
        rcases Q.plain.two _ (inT _ D.2 _ (hhole _ D.2)) _ (inT _ D'.2 _ (hhole _ D'.2)) _ (hP.sub s.2) _ (hbh _ D.2) h3 h1 with h | h | h
        · exact hne' (hP.disj _ D.2 _ D'.2 _ (hhole _ D.2) (h ▸ hhole _ D'.2))
        · exact ne_of_S _ D.2 _ (hhole _ D.2) _ s.2 h
        · exact ne_of_S _ D'.2 _ (hhole _ D'.2) _ s.2 h
      · exact hc _ (hbc _ D.2) _ (hbc _ D'.2) (Q.plain.clique _ (hP.sub s.2) _ h1 _ h2 ev))
    (fun D => ⟨hole D, hhole _ D.1.2, (ne_of_S _ D.1.2 _ (hhole _ D.1.2) _ (g D).2).symm, b D, hR _ (hbc _ D.1.2), hg D, hbh _ D.1.2⟩)
  let k : Finset V → Finset (Finset V) := fun s => if hs : s ∈ S then h ⟨s, hs⟩ else ∅
  have hk : ∀ s (hs : s ∈ S), k s = h ⟨s, hs⟩ := fun s hs => dite_eq_left hs
  have hU := glue hP.toParts hP.cover hP.critical (h := k) (hole := hole)
    (fun s hs s' hs' e => by
      rw [hk s hs, hk s' hs'] at e
      exact congrArg Subtype.val (hinj (Subtype.ext e)))
    (fun s hs => by rw [hk s hs]; exact ⟨(h ⟨s, hs⟩).2, hadj ⟨s, hs⟩⟩) hhole
  refine repair Q (Finset.filter_subset _ _) hU hc hR fun A hA hAU => ?_
  obtain ⟨D, hD, hno, rfl⟩ : ∃ D ∈ P, (∀ s ∈ S, k s ≠ D) ∧ A = hole D := by
    by_contra! hcon
    exact hAU (Finset.mem_filter.2 ⟨hA, hcon⟩)
  refine ⟨b D, hbh D hD, hbc D hD, fun X hX hbX => ?_⟩
  have hXT := (Finset.mem_filter.1 hX).1
  have hXne : X ≠ hole D := fun e => hAU (e ▸ hX)
  by_cases hXS : X ∈ S
  · obtain ⟨s, hs⟩ := hcov ⟨D, hD⟩ ⟨X, hXS, hbX⟩
    exact absurd (by rw [hk s s.2, Subtype.coe_eta, hs]) (hno s s.2)
  · have := hP.closed D hD _ (hhole D hD) X (Finset.mem_sdiff.2 ⟨hXT, hXS⟩) ⟨hXne.symm, b D, hR _ (hbc D hD), hbh D hD, hbX⟩
    exact hXne ((hb D hD).2 X this _ (hhole D hD) hbX (hbh D hD))

end TwoExtraEnds
