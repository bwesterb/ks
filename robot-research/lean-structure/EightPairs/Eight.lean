import EightPairs.Signs
import EightPairs.Core
import EightPairs.Order
import SevenPairs.Seven

/-! # Exactly eight pairs outside: every real system gives a case of the search -/

open scoped InnerProductSpace
open Classical TriangleRules OneCut LinearRelations SevenPairs

namespace EightPairs

/-! ### Colourings -/

theorem colours_iff {Y : Type} {y : Y → E} (h0 : ∀ v, y v ≠ 0) {c : Set Y} : BowTies.IsColouring y Set.univ c ↔ Colours (orthGraph y) c := by
  constructor
  · intro h
    refine ⟨fun a ha b hb o => h.not_orth a ha b hb o.1 o.2, fun a b d h1 h2 h3 => ?_⟩
    obtain ⟨i, hi⟩ := h.meets ![a, b, d] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact h1.2
        | exact h2.2
        | exact h3.2
        | exact h1.symm.2
        | exact h2.symm.2
        | exact h3.symm.2) fun _ => trivial
    fin_cases i
    exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]
  · intro h
    refine ⟨fun _ _ => trivial, fun a ha b hb n o => h.indep a ha b hb ⟨n, o⟩, fun T hT _ => ?_⟩
    have ne : ∀ i j, i ≠ j → T i ≠ T j := fun i j hij e => h0 (T i) (inner_self_eq_zero (𝕜 := ℝ).1 (by
      have := hT i j hij; rwa [BowTies.Orth, ← e] at this))
    rcases h.hits (T 0) (T 1) (T 2) ⟨ne 0 1 (by decide), hT 0 1 (by decide)⟩ ⟨ne 0 2 (by decide), hT 0 2 (by decide)⟩
      ⟨ne 1 2 (by decide), hT 1 2 (by decide)⟩ with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

theorem Colours.pull {N M : Type} {R : SimpleGraph N} {c : Set N} (h : Colours R c) (e : M ≃ N) : Colours (R.comap e) (e ⁻¹' c) :=
  ⟨fun _ ha _ hb => h.indep _ ha _ hb, fun _ _ _ => h.hits _ _ _⟩

theorem Colours.push {N M : Type} {R : SimpleGraph N} {e : M ≃ N} {c : Set M} (h : Colours (R.comap e) c) : Colours R (e.symm ⁻¹' c) :=
  ⟨fun a ha b hb o => h.indep _ ha _ hb (by simpa using o), fun a b d h1 h2 h3 => h.hits _ _ _ (by simpa using h1) (by simpa using h2) (by simpa using h3)⟩

/-! ### The case -/

variable {V : Type} [Fintype V] {x : V → E} {S C : Set V}

/-- **Completeness of the list of cases.**  A component of sixteen rays outside `S` and `n` other rays, `n ≤ 19`: the whole graph, suitably
labelled, is a case of the search, in the order of the program; and it has signs that fit. -/
theorem exists_case (hR : ForcedZeroRule) (hx : RayCritical x) (hM : MeetsBases x S) (hO : OneInside x S) (hC : Piece x S C)
    (h16 : C.ncard = 16) (hn : Fintype.card V ≤ 35) :
    ∃ (R : SimpleGraph (Fin (Fintype.card V - 16))) (G : SimpleGraph (Fin 16)) (mu : Fin 16 → Fin 16) (h : Fin 16 → Fin (Fintype.card V - 16)),
      InOrder G ∧ Built (core R) ∧ Case R G mu h ∧ SignsFit (joined R G h) := by
  obtain ⟨m, h, P⟩ := exists_pairing hx hM hO
  have hn' : Fintype.card V ≤ C.ncard + 19 := by omega
  have D := outside hR hx hM P hC hn'
  have cW : Fintype.card {v // v ∈ C} = 16 := by rw [← h16, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have cN : Fintype.card {v // v ∉ C} = Fintype.card V - 16 := by have := card_others C; omega
  have crit : Critical (orthGraph x) := ⟨hx.ks.uncol, hx.needed⟩
  obtain ⟨f, hf⟩ := exists_inOrder 16 le_rfl {v // v ∈ C} ((orthGraph x).comap Subtype.val) cW D.square D.tri
  let e : Fin (Fintype.card V - 16) ≃ {v // v ∉ C} := (Fintype.equivFinOfCardEq cN).symm
  let muC : {v // v ∈ C} → {v // v ∈ C} := fun v => ⟨m v.1, hC.closed v.1 v.2 _ (P.mS v.1 (hC.sub v.1 v.2)) (P.vm v.1 (hC.sub v.1 v.2))⟩
  let hh : {v // v ∈ C} → {v // v ∉ C} := fun v => ⟨h v.1, fun h' => hC.sub _ h' (P.hS v.1 (hC.sub v.1 v.2))⟩
  -- the only known ray at a right angle to `v` is its normal
  have nor : ∀ (v : {v // v ∈ C}) (a : {v // v ∉ C}), (orthGraph x).Adj v.1 a.1 ↔ hh v = a := fun v a => by
    constructor
    · intro o
      have aS : a.1 ∈ S := by
        by_contra h'; exact a.2 (hC.closed v.1 v.2 _ h' o)
      exact Subtype.ext (P.normal v.1 (hC.sub v.1 v.2) a.1 aS o).symm
    · rintro rfl; exact P.vh v.1 (hC.sub v.1 v.2)
  let φ : Fin (Fintype.card V - 16) ⊕ Fin 16 → V := Sum.elim (fun a => (e a).1) fun v => (f v).1
  have φi : Function.Injective φ := by
    rintro (a | v) (b | w) h'
    · exact congrArg Sum.inl (e.injective (Subtype.ext h'))
    · exact absurd (show (e a).1 ∈ C from (show (e a).1 = (f w).1 from h') ▸ (f w).2) (e a).2
    · exact absurd (show (e b).1 ∈ C from (show (f v).1 = (e b).1 from h') ▸ (f v).2) (e b).2
    · exact congrArg Sum.inr (f.injective (Subtype.ext h'))
  have φs : Function.Surjective φ := fun v => by
    by_cases hv : v ∈ C
    · exact ⟨Sum.inr (f.symm ⟨v, hv⟩), by simp [φ]⟩
    · exact ⟨Sum.inl (e.symm ⟨v, hv⟩), by simp [φ]⟩
  have Re : (orthGraph x).comap Subtype.val = orthGraph (others x C) := by
    ext a b
    exact ⟨fun h => ⟨fun e => h.1 (congrArg _ e), h.2⟩, fun h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩⟩
  set R : SimpleGraph (Fin (Fintype.card V - 16)) := (orthGraph (others x C)).comap e with hRdef
  set G : SimpleGraph (Fin 16) := ((orthGraph x).comap Subtype.val).comap f with hGdef
  have hmu : ∀ v, f (f.symm (muC (f v))) = muC (f v) := fun v => f.apply_symm_apply _
  have hhe : ∀ v a, e.symm (hh (f v)) = a ↔ hh (f v) = e a := fun v a => e.symm_apply_eq
  have J : ∀ p q, (joined R G fun v => e.symm (hh (f v))).Adj p q ↔ (orthGraph x).Adj (φ p) (φ q) := by
    rintro (a | v) (b | w)
    · show (orthGraph (others x C)).Adj (e a) (e b) ↔ _
      rw [← Re]; exact Iff.rfl
    · show e.symm (hh (f w)) = a ↔ _
      rw [hhe, ← nor]; exact (orthGraph x).adj_comm _ _
    · show e.symm (hh (f v)) = b ↔ _
      rw [hhe, ← nor]; exact Iff.rfl
    · exact Iff.rfl
  have h0 : ∀ v, others x C v ≠ 0 := fun v => hx.ks.ne_zero _
  refine ⟨R, G, fun v => f.symm (muC (f v)), fun v => e.symm (hh (f v)), hf, built_core ?_, ?_, ?_⟩
  · exact fun a b c d h1 h2 h3 h4 h5 h6 => SevenApart.noSquare (cut_rays hx.ks) (e a).1 (e b).1 (e c).1 (e d).1
      (fun h' => h1 (e.injective (Subtype.ext h'))) (fun h' => h2 (e.injective (Subtype.ext h'))) ((J (.inl a) (.inl b)).1 h3)
      ((J (.inl b) (.inl c)).1 h4) ((J (.inl c) (.inl d)).1 h5) ((J (.inl d) (.inl a)).1 h6)
  · refine ⟨fun a b c => D.tri _ _ _, fun v => ?_, fun v => ?_, fun v => ?_, ?_, fun p => ?_, ?_, fun a => ?_, fun a => ?_, ?_⟩
    · show (orthGraph x).Adj (f v).1 (f (f.symm (muC (f v)))).1
      rw [hmu]; exact D.adj (f v)
    · show f.symm (muC (f (f.symm (muC (f v))))) = v
      rw [hmu, show muC (muC (f v)) = f v from D.inv (f v), f.symm_apply_apply]
    · show e.symm (hh (f (f.symm (muC (f v))))) = e.symm (hh (f v))
      rw [hmu, show hh (muC (f v)) = hh (f v) from D.normal (f v)]
    · exact fun a b c d h1 h2 h3 h4 h5 h6 => SevenApart.noSquare (cut_rays hx.ks) (φ a) (φ b) (φ c) (φ d) (fun h' => h1 (φi h')) (fun h' => h2 (φi h'))
        ((J _ _).1 h3) ((J _ _).1 h4) ((J _ _).1 h5) ((J _ _).1 h6)
    · have h3 := crit.three_le_degree (φ p)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset] at h3
      rw [← Set.ncard_image_of_injective _ φi]
      refine h3.trans (Set.ncard_le_ncard (fun w hw => ?_) (Set.toFinite _))
      obtain ⟨q, rfl⟩ := φs w
      exact ⟨q, (J p q).2 (by simpa using hw), rfl⟩
    · have h3 := bases_others hx hM hO hC
      have h4 : 3 ≤ baseCount (others x C) := by omega
      refine h4.trans ?_
      rw [baseCount, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (Finset.map_injective e.toEmbedding)]
      refine Set.ncard_le_ncard (fun t ht => ?_) (Set.toFinite _)
      have ht : (orthGraph (others x C)).IsNClique 3 t := by simpa using ht
      refine ⟨t.map e.symm.toEmbedding, ?_, by ext; simp⟩
      obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
      refine SimpleGraph.is3Clique_iff.2 ⟨e.symm a, e.symm b, e.symm c, ?_, ?_, ?_, by simp [Finset.map_insert]⟩ <;> simpa [R]
    · obtain ⟨p, q, h1, h2, h3⟩ := crit.in_triangle (e a).1
      by_cases hp : p ∈ C
      · exact Or.inr ⟨f.symm ⟨p, hp⟩, by rw [hhe, f.apply_symm_apply, ← nor]; exact h1.symm⟩
      by_cases hq : q ∈ C
      · exact Or.inr ⟨f.symm ⟨q, hq⟩, by rw [hhe, f.apply_symm_apply, ← nor]; exact h2.symm⟩
      refine Or.inl ⟨e.symm ⟨p, hp⟩, e.symm ⟨q, hq⟩, ?_, ?_, ?_⟩
      · exact (J (.inl _) (.inl _)).2 (by simpa [φ] using h1)
      · exact (J (.inl _) (.inl _)).2 (by simpa [φ] using h2)
      · exact (J (.inl _) (.inl _)).2 (by simpa [φ] using h3)
    · obtain ⟨c, hc, h1⟩ := others_one hR hx hn' (e a)
      exact ⟨_, ((colours_iff h0).1 hc).pull e, h1⟩
    · rintro c hc v w hv hw ⟨T, iT, hT⟩
      obtain ⟨u, h1, h2, h3⟩ := D.sel _ ((colours_iff h0).2 hc.push) (f.symm ⁻¹' T) (fun a ha b hb o => iT _ ha _ hb (by
        show (orthGraph x).Adj (f (f.symm a)).1 (f (f.symm b)).1
        rw [f.apply_symm_apply, f.apply_symm_apply]; exact o))
      have h1 : e.symm (hh u) ∉ c := h1
      rcases hT (f.symm u) (fun e' => h1 (by dsimp only at e'; rw [f.apply_symm_apply] at e'; rw [e']; exact hv))
        (fun e' => h1 (by dsimp only at e'; rw [f.apply_symm_apply] at e'; rw [e']; exact hw)) with h' | h'
      · exact h2 h'
      · dsimp only at h'; rw [f.apply_symm_apply] at h'; exact h3 h'
  · have : joined R G (fun v => e.symm (hh (f v))) = orthGraph (x ∘ φ) := by
      ext p q
      rw [J]
      exact ⟨fun h => ⟨fun e => h.1 (congrArg _ e), h.2⟩, fun h => ⟨fun e => h.1 (φi e), h.2⟩⟩
    rw [this]
    exact signsFit fun p => hx.ks.ne_zero _

/-- **Exactly eight pairs are impossible** for at most `N + 16` rays. -/
theorem not_sixteen {N : ℕ} (hR : ForcedZeroRule) (h8 : NoSigns N) (hN : N ≤ 19) (hx : RayCritical x) (hM : MeetsBases x S)
    (hO : OneInside x S) (hC : Piece x S C) (hn : Fintype.card V ≤ N + 16) : C.ncard ≠ 16 := fun h16 => by
  obtain ⟨R, G, mu, h, h1, h2, h3, h4⟩ := exists_case hR hx hM hO hC h16 (by omega)
  exact h8 _ (by omega) R G mu h h1 h2 h3 h4

/-- **At least eighteen rays** in every component outside `S`, for at most thirty rays. -/
theorem piece_eighteen (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (hx : RayCritical x) (hM : MeetsBases x S)
    (hO : OneInside x S) (hC : Piece x S C) (hn : Fintype.card V ≤ 30) : 18 ≤ C.ncard := by
  have h1 := piece_sixteen hR h7 hx hM hO hC hn
  obtain ⟨k, hk⟩ := (piece_ten hx hM hO hC).2
  have h2 := not_sixteen hR h8 (by omega) hx hM hO hC (by omega)
  omega

/-- **Nothing outside** if at most seventeen rays are outside. -/
theorem nothing_outside_seventeen (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (hx : RayCritical x) (hM : MeetsBases x S)
    (hO : OneInside x S) (hn : Fintype.card V ≤ 30) (hS : Fintype.card V ≤ S.ncard + 17) (v : V) : v ∈ S := by
  by_contra hv
  have p := piece_component (x := x) hv
  have h1 := piece_eighteen hR h7 h8 hx hM hO p hn
  have h3 : (component x S v).ncard ≤ Sᶜ.ncard := Set.ncard_le_ncard p.sub (Set.toFinite _)
  have h4 := Set.ncard_add_ncard_compl S (Set.toFinite _) (Set.toFinite _)
  rw [Nat.card_eq_fintype_card] at h4
  omega

end EightPairs
