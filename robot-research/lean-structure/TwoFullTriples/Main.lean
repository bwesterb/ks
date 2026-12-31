import TwoFullTriples.LowPairs
import OneFullTriple.Compare
import NineRequired.Main

/-!
# Two full triples and seven binary pairs always extend: main theorems (math-model 056am)

The theorems here, with names in `_of`, have a number `d`; `Final.lean` has them for `d = 1`, with the search as the only hypothesis.

Open hypotheses: `SearchEmpty d` (`Statement.lean`), a statement about finite graphs and real numbers, and `LowPairs d` (`LowPairs.lean`), the claim of
056al, section 3, for `d = 1` (proved in `Repairs.lean`).  Any `d` will do; the program confirms `SearchEmpty d` for `d ≤ 3`.  `LowPairs 7` is a theorem, so for `d = 7` only the
search would be left.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace TwoFullTriples

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)}

open Classical in
/-- **Sections 1 to 5 by hand, for any numbers of bases.**  `F` is a list of at most nine bases that miss `v`, `k` of them full and `m` not.  If no
slot choice avoids the contacts, then there is a candidate for the search, on `k` full contexts and `m` binary ones, with numbers that satisfy all
constraints. -/
theorem exists_candidate (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (h9 : F.card ≤ 9) {k m : ℕ}
    (hk : (F \ ActivePairs.pairs x v F).card = k) (hm : (ActivePairs.pairs x v F).card = m)
    (hn : ¬∃ f, SplitSlots.AvoidsAll x v F (SplitSlots.slotContact x) f) :
    ∃ G : SimpleGraph (Slot (Fin k) (Fin 3) (Fin m)), Candidate G ∧ ∃ q, Numbers G q := by
  obtain ⟨r, B, n, S⟩ := exists_setup hx hF hk hm
  obtain ⟨G, hG, hO, hI⟩ := exists_minimal (S.obstructs hn)
  exact ⟨G, S.candidate hx hF h9 hG hO hI⟩

open Classical in
/-- For bases that miss `v`, full means: no pair. -/
theorem full_eq (hF : ∀ t ∈ F, v ∉ t) : F.filter (OneFullTriple.IsFull x v) = F \ ActivePairs.pairs x v F := by
  ext t
  simp only [ActivePairs.pairs, Finset.mem_filter, Finset.mem_sdiff, OneFullTriple.IsFull, NineRequired.Touched, not_and, not_exists]
  exact ⟨fun ⟨h, g⟩ => ⟨h, fun _ a ha => (g a ha).2⟩, fun ⟨h, g⟩ => ⟨h, fun a ha => ⟨fun e => hF t h (e ▸ ha), g h a ha⟩⟩⟩

open Classical in
/-- **056am**, from the two hypotheses: at most nine bases, at most two of them full, do not forbid `v` at one.  Any number of rays; the bases may share rays,
and bases through `v` are allowed. -/
theorem not_forces_of {d : ℕ} (hs : SearchEmpty d) (hl : LowPairs d) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : F.card ≤ 9)
    (h2 : (F.filter (OneFullTriple.IsFull x v)).card ≤ 2) : ¬Forces x F v := by
  intro hf
  -- only the bases that miss `v` count, and these are nine
  have hf' : Forces x (F.filter fun t => v ∉ t : Finset (Finset V)) v := fun c hc hv => by
    obtain ⟨t, ht, hm⟩ := hf c hc hv
    exact ⟨t, by simpa using ⟨ht, fun h => hm v h hv⟩, hm⟩
  have n9 := NineRequired.basePrice_nine x v _ hx (fun t ht => ⟨hF t (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩) hf'
  have eq : F.filter (fun t => v ∉ t) = F := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hv : ∀ t ∈ F, v ∉ t := fun t ht => by rw [← eq] at ht; exact (Finset.mem_filter.1 ht).2
  rw [eq] at n9
  have two := OneFullTriple.two_full hx hF h9 hf
  rw [full_eq hv] at h2 two
  have sub : ActivePairs.pairs x v F ⊆ F := Finset.filter_subset _ _
  have hm : (ActivePairs.pairs x v F).card = 7 := by
    have := Finset.card_sdiff_of_subset sub
    have := Finset.card_le_card sub
    omega
  have hF' : ∀ t ∈ F, IsBase x t ∧ v ∉ t := fun t ht => ⟨hF t ht, hv t ht⟩
  obtain ⟨r, B, n, S⟩ := exists_setup hx hF' (le_antisymm h2 two) hm
  obtain ⟨G, hG, hO, hI⟩ := exists_minimal (S.obstructs ((SplitSlots.forces_iff_slots hx hF' h2).1 hf))
  obtain ⟨hC, q, hq⟩ := S.candidate hx hF' h9 hG hO hI
  exact hs G hC (S.few hx hF' (le_antisymm h9 n9) hm hl hG hO) q hq

open Classical in
/-- **Corollary**: nine bases (or fewer) that forbid `v` at one contain at least three full ones, from the two hypotheses.  (`OneFullTriple.two_full` has two,
without a hypothesis.) -/
theorem three_full_of {d : ℕ} (hs : SearchEmpty d) (hl : LowPairs d) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : F.card ≤ 9) (hf : Forces x F v) :
    3 ≤ (F.filter (OneFullTriple.IsFull x v)).card := by
  by_contra h
  exact not_forces_of hs hl hx hF h9 (by omega) hf

open Classical in
/-- **Corollary**: bases that forbid `v` at one, with exactly two full ones, contain at least eight others that are not full and miss `v`. -/
theorem eight_pairs_of {d : ℕ} (hs : SearchEmpty d) (hl : LowPairs d) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hf : Forces x F v)
    (h2 : (F.filter (OneFullTriple.IsFull x v)).card = 2) : 8 ≤ (F.filter fun t => ¬OneFullTriple.IsFull x v t ∧ v ∉ t).card := by
  by_contra h
  have e : F.filter (fun t => v ∉ t) = F.filter (OneFullTriple.IsFull x v) ∪ F.filter fun t => ¬OneFullTriple.IsFull x v t ∧ v ∉ t := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter]
    have : OneFullTriple.IsFull x v t → v ∉ t := fun h hv => (h v hv).1 rfl
    tauto
  have c := Finset.card_union_le (F.filter (OneFullTriple.IsFull x v)) (F.filter fun t => ¬OneFullTriple.IsFull x v t ∧ v ∉ t)
  rw [← e] at c
  refine not_forces_of hs hl (v := v) (F := F.filter fun t => v ∉ t) hx (fun t ht => hF t (Finset.mem_filter.1 ht).1) (by omega) ?_ fun d hd hv => ?_
  · refine le_trans (Finset.card_le_card fun t ht => ?_) h2.le
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1, h2⟩
  · obtain ⟨t, ht, hm⟩ := hf d hd hv
    exact ⟨t, by simpa using ⟨ht, fun h => hm v h hv⟩, hm⟩

/-! ### In the words of the text: all rays of ℝ³ -/

/-- **The theorem of 056am**, from the two hypotheses.  A ray `v` of ℝ³ and a list of at most nine orthogonal triples (they may share rays or coincide), of
which at most two consist entirely of rays distinct from `v` and not orthogonal to `v`.  Then there is a colouring of all rays of ℝ³, no two
orthogonal rays selected, in which `v` is selected and exactly one ray of every listed triple is. -/
theorem two_full_triples_of {d : ℕ} (hs : SearchEmpty d) (hl : LowPairs d) {v : E} (hv : v ≠ 0) {n : ℕ} (hn : n ≤ 9) (b : Fin n → Fin 3 → E) (hb : ∀ i, TenRequired.IsBase (b i))
    (h2 : {i | ∀ k, ⟪v, b i k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, b i k ≠ r • v}.ncard ≤ 2) :
    ∃ c : E → Prop, TenRequired.IsColouring c ∧ c v ∧ ∀ i, ∃! k, c (b i k) := by
  classical
  let L : ∀ y : E, y ≠ 0 → Projectivization ℝ E := fun y hy => Projectivization.mk ℝ y hy
  -- right angles between lines
  have ort : ∀ y z (hy : y ≠ 0) (hz : z ≠ 0), ⟪OneFullTriple.lineVec (L y hy), OneFullTriple.lineVec (L z hz)⟫_ℝ = 0 ↔ ⟪y, z⟫_ℝ = 0 := by
    intro y z hy hz
    obtain ⟨r, r0, hr⟩ := OneFullTriple.lineVec_mk hy
    obtain ⟨s, s0, hs⟩ := OneFullTriple.lineVec_mk hz
    simp only [L]
    rw [hr, hs, real_inner_smul_left, real_inner_smul_right]
    simp [r0, s0]
  have lne : ∀ y z (hy : y ≠ 0) (hz : z ≠ 0), ⟪y, z⟫_ℝ = 0 → L y hy ≠ L z hz := by
    intro y z hy hz h e
    have := (ort y z hy hz).2 h
    rw [e, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at this
    exact Projectivization.rep_nonzero _ this
  let S : Fin n → Finset (Projectivization ℝ E) := fun i => Finset.univ.image fun k => L (b i k) ((hb i).ne_zero k)
  have memS : ∀ i l, l ∈ S i ↔ ∃ k, L (b i k) ((hb i).ne_zero k) = l := fun i l => by simp [S]
  have base : ∀ i, IsBase OneFullTriple.lineVec (S i) := by
    intro i
    refine ⟨fun l hl m hm ne => ⟨ne, ?_⟩, ?_⟩
    · obtain ⟨p, rfl⟩ := (memS i l).1 hl
      obtain ⟨q, rfl⟩ := (memS i m).1 hm
      exact (ort _ _ _ _).2 ((hb i).orth p q fun e => ne (by subst e; rfl))
    · rw [Finset.card_image_of_injective _ fun p q e => ?_]
      · simp
      · by_contra hne
        exact lne _ _ ((hb i).ne_zero p) ((hb i).ne_zero q) ((hb i).orth p q hne) e
  have full : ∀ i, OneFullTriple.IsFull OneFullTriple.lineVec (L v hv) (S i) → ∀ k, ⟪v, b i k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, b i k ≠ r • v := by
    intro i h k
    obtain ⟨h1, h2⟩ := h _ ((memS i _).2 ⟨k, rfl⟩)
    refine ⟨fun e => h2 ((ort _ _ _ _).2 e), fun r hr => h1 ?_⟩
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨r, hr.symm⟩
  have main := not_forces_of hs hl (v := L v hv) (F := Finset.univ.image S) OneFullTriple.lineVec_rays
    (fun t ht => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; exact base i) (Finset.card_image_le.trans (by simpa using hn)) (by
      refine le_trans ?_ h2
      rw [Set.ncard_eq_toFinset_card']
      refine le_trans (Finset.card_le_card fun t ht => ?_) (Finset.card_image_le (f := S))
      obtain ⟨h1, h3⟩ := Finset.mem_filter.1 ht
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
      exact Finset.mem_image_of_mem _ (by simpa using full i h3))
  unfold Forces at main
  push Not at main
  obtain ⟨c, c1, c2, c3⟩ := main
  refine ⟨fun y => ∃ hy : y ≠ 0, L y hy ∈ c, ⟨fun r y hr => ?_, fun y z hy hz h => ?_⟩, ⟨hv, c2⟩, fun i => ?_⟩
  · have e : ∀ (hy : y ≠ 0) (hy' : r • y ≠ 0), L (r • y) hy' = L y hy := fun hy hy' =>
      (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨r, rfl⟩
    constructor
    · rintro ⟨h1, h2⟩
      have hy : y ≠ 0 := fun h => h1 (by rw [h, smul_zero])
      exact ⟨hy, e hy h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨smul_ne_zero hr h1, (e h1 _).symm ▸ h2⟩
  · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    exact c1 _ h1 _ h2 (lne y z hy hz h) ((ort y z hy hz).2 h)
  · obtain ⟨l, hl, lc⟩ := c3 (S i) (by simp)
    obtain ⟨k, rfl⟩ := (memS i l).1 hl
    refine ⟨k, ⟨_, lc⟩, fun q ⟨h1, h2⟩ => ?_⟩
    by_contra ne
    have h := (hb i).orth q k ne
    exact c1 _ h2 _ lc (lne _ _ h1 ((hb i).ne_zero k) h) ((ort _ _ h1 ((hb i).ne_zero k)).2 h)

end TwoFullTriples
