import BlockedCandidates.Lab

/-!
# The graphs of the first exception

The graphs with the numbers `0` and `9` of the 50 graphs are five bases in a ring with two more; no other graph has the same codes.
-/

namespace BlockedCandidates

open Classical TriangleRules SinksCandidates
open NoFourfold (Covered Shared through)
open ElevenThrough28 (deg dec gr lv6 lv7 AdjL)

theorem ex29_index : ∀ i < 50, ex29.contains (codesOf (dec 7 (gr lv7 i))) = true → i = 0 ∨ i = 9 := by
  have h : ((List.range 50).all fun i => !(ex29.contains (codesOf (dec 7 (gr lv7 i)))) || i == 0 || i == 9) = true := by decide +kernel
  intro i hi g
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [g] at this; simpa using this

/-- The pattern as a statement about numbers. -/
def ringOk (es : List ℕ) (f : Fin 5 → ℕ) (c d : ℕ) (i j : Fin 5) : Bool :=
  (List.range 12).all fun a => (List.range 12).all fun b => a == b ||
    ((decide (a < 11) && decide (b < 11) && (es.contains (11 * a + b) || es.contains (11 * b + a))) ==
      (((List.finRange 5).any fun k => (a == f k && b == f (k + 1)) || (b == f k && a == f (k + 1))) ||
        (a == c && b == f i) || (b == c && a == f i) || (a == d && b == f j) || (b == d && a == f j)))

lemma ringOk_spec {es : List ℕ} {f : Fin 5 → ℕ} {c d : ℕ} {i j : Fin 5} (h : ringOk es f c d i j = true) {a b : ℕ} (ha : a < 12) (hb : b < 12) (ab : a ≠ b) :
    (a < 11 ∧ b < 11 ∧ AdjL es a b) ↔ (∃ k, (a = f k ∧ b = f (k + 1)) ∨ (b = f k ∧ a = f (k + 1))) ∨ (a = c ∧ b = f i) ∨ (b = c ∧ a = f i) ∨ (a = d ∧ b = f j) ∨ (b = d ∧ a = f j) := by
  unfold ringOk at h
  rw [List.all_eq_true] at h
  have h := h a (List.mem_range.2 ha)
  rw [List.all_eq_true] at h
  have h := h b (List.mem_range.2 hb)
  rw [beq_eq_false_iff_ne.2 ab, Bool.false_or, beq_iff_eq] at h
  have h := iff_of_eq (congrArg (fun q : Bool => q = true) h)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem, List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq] at h
  unfold AdjL
  rw [← and_assoc, h]; simp only [or_assoc]

theorem ring_of {V : Type} [Fintype V] {T : Finset (Finset V)} {es : List ℕ} {B : ℕ → Finset V} {ct : ℕ → V} (L : Lab T es B ct) {f : Fin 5 → ℕ} {c d : ℕ} {i j : Fin 5}
    (h : ringOk es f c d i j = true) (hij : i ≠ j) (hf : Function.Injective f) (hcd : c ≠ d) (hl : ∀ k, f k < 12 ∧ f k ≠ c ∧ f k ≠ d) (hc : c < 12) (hd : d < 12) : FiveRing T := by
  have inj : ∀ a < 12, ∀ b < 12, (B a = B b ↔ a = b) := fun a ha b hb => ⟨L.inj a ha b hb, fun e => e ▸ rfl⟩
  refine ⟨fun k : Fin 5 => B (f k), B c, B d, i, j, hij, fun k l e => hf (L.inj _ (hl k).1 _ (hl l).1 e), fun e => hcd (L.inj _ hc _ hd e),
    fun k => ⟨L.mem _ (hl k).1, fun e => (hl k).2.1 (L.inj _ (hl k).1 _ hc e), fun e => (hl k).2.2 (L.inj _ (hl k).1 _ hd e)⟩, L.mem _ hc, L.mem _ hd, fun s hs t ht st => ?_⟩
  obtain ⟨a, ha, rfl⟩ := L.surj s hs
  obtain ⟨b, hb, rfl⟩ := L.surj t ht
  have ab : a ≠ b := fun e => st (e ▸ rfl)
  have lhs : (B a ∩ B b).Nonempty ↔ a < 11 ∧ b < 11 ∧ AdjL es a b := by
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hv
      have sh := L.shared_of ha hb ab h1 h2
      have a11 : a ≠ 11 := by rintro rfl; exact L.loose v h1 sh
      have b11 : b ≠ 11 := by rintro rfl; exact L.loose v h2 sh
      exact ⟨by omega, by omega, (L.adj a (by omega) b (by omega)).2 ⟨ab, v, h1, h2⟩⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨-, v, v1, v2⟩ := (L.adj a h1 b h2).1 h3
      exact ⟨v, Finset.mem_inter.2 ⟨v1, v2⟩⟩
  rw [lhs]
  rw [ringOk_spec h ha hb ab]
  have e : ∀ {p : ℕ}, p < 12 → ((B a = B p ↔ a = p) ∧ (B b = B p ↔ b = p)) := fun hp => ⟨inj a ha _ hp, inj b hb _ hp⟩
  have fl := fun k => (hl k).1
  rw [(e hc).1, (e hc).2, (e hd).1, (e hd).2, (e (fl i)).1, (e (fl i)).2, (e (fl j)).1, (e (fl j)).2]
  refine or_congr (exists_congr fun k : Fin 5 => ?_) Iff.rfl
  exact (or_congr (and_congr (e (fl k)).1 (e (fl (k + 1))).2) (and_congr (e (fl k)).2 (e (fl (k + 1))).1)).symm

/-- **The two graphs.** -/
theorem five_ring {V : Type} [Fintype V] {T : Finset (Finset V)} {i : ℕ} {B : ℕ → Finset V} {ct : ℕ → V} (hi : i < 50) (L : Lab T (dec 7 (gr lv7 i)) B ct)
    (h : codesOf (dec 7 (gr lv7 i)) ∈ ex29) : FiveRing T := by
  rcases ex29_index i hi (by simpa using h) with rfl | rfl
  · exact ring_of L (f := ![4, 6, 9, 10, 8]) (c := 5) (d := 7) (i := 2) (j := 3) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ring_of L (f := ![5, 6, 9, 10, 8]) (c := 4) (d := 7) (i := 1) (j := 3) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end BlockedCandidates
