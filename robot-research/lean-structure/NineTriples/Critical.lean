import NineTriples.Contradiction
import NineTriples.Data

/-! # The graph on 26 rays: `X` is never 1, and nothing can be left out (056ao, section 5) -/

open TriangleRules

namespace NineTriples

set_option maxRecDepth 100000

/-- A finite check over a list, element by element. -/
lemma ball {α : Type*} {l : List α} {p : α → Prop} [DecidablePred p] (h : (l.all fun t => decide (p t)) = true) : ∀ t ∈ l, p t :=
  fun t ht => of_decide_eq_true (List.all_eq_true.1 h t ht)

/-- The set of the bits of `s`. -/
def bits (s : ℕ) : Set (Fin 26) := {v | s.testBit v = true}

theorem bases_eq : bases = triples.map fun t => (place t.1, place t.2.1, place t.2.2) := by decide +kernel

/-- The graph is the one of the lists. -/
theorem graph_adj : ∀ v w, G26.Adj v w ↔ (v, w) ∈ edges ∨ (w, v) ∈ edges := by decide +kernel

/-- 49 edges, counted as 98 ordered pairs. -/
theorem graph_edges : (Finset.univ.filter fun p : Fin 26 × Fin 26 => G26.Adj p.1 p.2).card = 98 := by decide +kernel

/-- `v` is one of the three rays of `t`. -/
def isIn (v : Fin 26) (t : Fin 26 × Fin 26 × Fin 26) : Bool := v == t.1 || v == t.2.1 || v == t.2.2

lemma isIn_iff {v : Fin 26} {t : Fin 26 × Fin 26 × Fin 26} : isIn v t = true ↔ v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
  simp [isIn, or_assoc]

lemma triangle_check : ((List.finRange 26).all fun u => (List.finRange 26).all fun v => !(nb u).testBit v ||
    (List.finRange 26).all fun w => !((nb u).testBit w && (nb v).testBit w) || bases.any fun t => isIn u t && isIn v t && isIn w t) = true := by
  decide +kernel

lemma imp_of_or {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by rw [ha] at h; simpa using h

/-- **The triangles are exactly the nine bases**, and none contains `X`. -/
theorem triangles : (∀ u v w, G26.Adj u v → G26.Adj u w → G26.Adj v w → ∃ t ∈ bases, (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2) ∧
      (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) ∧ (w = t.1 ∨ w = t.2.1 ∨ w = t.2.2)) ∧
    (∀ t ∈ bases, G26.Adj t.1 t.2.1 ∧ G26.Adj t.1 t.2.2 ∧ G26.Adj t.2.1 t.2.2 ∧ t.1 ≠ X ∧ t.2.1 ≠ X ∧ t.2.2 ≠ X) ∧ bases.length = 9 ∧
    (bases.Pairwise fun s t => ¬(isIn s.1 t = true ∧ isIn s.2.1 t = true)) := by
  refine ⟨fun u v w h1 h2 h3 => ?_, ball (by decide +kernel), rfl, by decide +kernel⟩
  have c := imp_of_or (List.all_eq_true.1 (List.all_eq_true.1 triangle_check u (List.mem_finRange u)) v (List.mem_finRange v)) h1
  have c := imp_of_or (List.all_eq_true.1 c w (List.mem_finRange w)) (Bool.and_eq_true_iff.2 ⟨h2, h3⟩)
  obtain ⟨t, ht, h⟩ := List.any_eq_true.1 c
  simp only [Bool.and_eq_true, isIn_iff] at h
  exact ⟨t, ht, h.1.1, h.1.2, h.2⟩

/-- Every ray except `X` is in a base. -/
theorem covered : ∀ v, v ≠ X → ∃ t ∈ bases, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
  have k : ∀ v, v ≠ X → (bases.any (isIn v)) = true := by decide +kernel
  intro v hv
  obtain ⟨t, ht, h⟩ := List.any_eq_true.1 (k v hv)
  exact ⟨t, ht, isIn_iff.1 h⟩

/-- `X` is perpendicular to no member of the first three bases and to exactly one member, the last, of the six others. -/
theorem kinds : (∀ t ∈ bases.take 3, ¬G26.Adj X t.1 ∧ ¬G26.Adj X t.2.1 ∧ ¬G26.Adj X t.2.2) ∧
    ∀ t ∈ bases.drop 3, ¬G26.Adj X t.1 ∧ ¬G26.Adj X t.2.1 ∧ G26.Adj X t.2.2 :=
  ⟨ball (by decide +kernel), ball (by decide +kernel)⟩

/-- **A colouring**: no two joined rays, and one ray of each of the nine bases. -/
def IsCol (c : Set (Fin 26)) : Prop := (∀ v ∈ c, ∀ w ∈ c, ¬G26.Adj v w) ∧ ∀ t ∈ bases, t.1 ∈ c ∨ t.2.1 ∈ c ∨ t.2.2 ∈ c

/-- **`X` is 0 in every colouring.** -/
theorem never_one {c : Set (Fin 26)} (h : IsCol c) : X ∉ c := by
  have hb : ∀ t ∈ triples, (place t.1, place t.2.1, place t.2.2) ∈ bases := fun t ht => by
    rw [bases_eq]; exact List.mem_map.2 ⟨t, ht, rfl⟩
  exact no_choice (G := G26) place (fun t ht => by have := triangles.2.1 _ (hb t ht); exact ⟨this.1, this.2.1, this.2.2.1⟩)
    (ball (by decide +kernel)) (by decide +kernel) c h.1 fun t ht => h.2 _ (hb t ht)

/-- Tests for bit sets. -/
def indep (s : ℕ) (e : ℕ × ℕ) : Bool :=
  (List.finRange 26).all fun v => (List.finRange 26).all fun w => !(s.testBit v && s.testBit w && (nb v).testBit w) ||
    decide ((v.val, w.val) = e ∨ (w.val, v.val) = e)
def hits (s : ℕ) (t : Fin 26 × Fin 26 × Fin 26) : Bool := s.testBit t.1 || s.testBit t.2.1 || s.testBit t.2.2

lemma indep_spec {s : ℕ} {e : ℕ × ℕ} (h : indep s e = true) {v w : Fin 26} (hv : v ∈ bits s) (hw : w ∈ bits s) (a : G26.Adj v w) :
    (v.val, w.val) = e ∨ (w.val, v.val) = e := by
  have := List.all_eq_true.1 (List.all_eq_true.1 h v (List.mem_finRange v)) w (List.mem_finRange w)
  have hv' : s.testBit v = true := hv
  have hw' : s.testBit w = true := hw
  have a' : (nb v).testBit w = true := a
  rw [hv', hw', a'] at this
  simpa using this

lemma hits_spec {s : ℕ} {t : Fin 26 × Fin 26 × Fin 26} (h : hits s t = true) : t.1 ∈ bits s ∨ t.2.1 ∈ bits s ∨ t.2.2 ∈ bits s := by
  simp only [hits, Bool.or_eq_true, or_assoc] at h; exact h

/-- **No base can be left out**: for every base there is a selection with `X` that respects all right angles and meets the eight other bases. -/
theorem base_needed (t₀ : Fin 26 × Fin 26 × Fin 26) (h : t₀ ∈ bases) : ∃ c : Set (Fin 26), X ∈ c ∧ (∀ v ∈ c, ∀ w ∈ c, ¬G26.Adj v w) ∧
    ∀ t ∈ bases, t ≠ t₀ → t.1 ∈ c ∨ t.2.1 ∈ c ∨ t.2.2 ∈ c := by
  have k : (bases.all fun t₀ => withoutBase.any fun s => s.testBit X && indep s (26, 26) && bases.all fun t => t == t₀ || hits s t) = true := by
    decide +kernel
  obtain ⟨s, -, h'⟩ := List.any_eq_true.1 (List.all_eq_true.1 k t₀ h)
  obtain ⟨h', h3⟩ := Bool.and_eq_true_iff.1 h'
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h'
  refine ⟨bits s, h1, fun v hv w hw a => ?_, fun t ht hne => hits_spec ((Bool.or_eq_true_iff.1 (List.all_eq_true.1 h3 t ht)).resolve_left (by simpa using hne))⟩
  have hv := v.2; have hw := w.2
  rcases indep_spec h2 ‹_› ‹_› a with e | e <;> · have := congrArg Prod.fst e; dsimp only at this; omega

/-- **No right angle outside the bases can be left out**: for each of the 22 there is a selection with `X` that meets all bases and respects all
other right angles. -/
theorem edge_needed (v₀ w₀ : Fin 26) (h : G26.Adj v₀ w₀) (hb : ¬∃ t ∈ bases, (v₀ = t.1 ∨ v₀ = t.2.1 ∨ v₀ = t.2.2) ∧ (w₀ = t.1 ∨ w₀ = t.2.1 ∨ w₀ = t.2.2)) :
    ∃ c : Set (Fin 26), X ∈ c ∧ (∀ t ∈ bases, t.1 ∈ c ∨ t.2.1 ∈ c ∨ t.2.2 ∈ c) ∧
      ∀ v ∈ c, ∀ w ∈ c, G26.Adj v w → (v = v₀ ∧ w = w₀) ∨ (v = w₀ ∧ w = v₀) := by
  have k1 : ((List.finRange 26).all fun v => (List.finRange 26).all fun w => !(nb v).testBit w || (bases.any fun t => isIn v t && isIn w t) ||
      outside.contains (v.val, w.val) || outside.contains (w.val, v.val)) = true := by decide +kernel
  have k2 : (outside.all fun e => withoutEdge.any fun s => s.testBit X && indep s e && bases.all (hits s)) = true := by decide +kernel
  have fin : ∀ e ∈ outside, e = (v₀.val, w₀.val) ∨ e = (w₀.val, v₀.val) → ∃ c : Set (Fin 26), X ∈ c ∧
      (∀ t ∈ bases, t.1 ∈ c ∨ t.2.1 ∈ c ∨ t.2.2 ∈ c) ∧ ∀ v ∈ c, ∀ w ∈ c, G26.Adj v w → (v = v₀ ∧ w = w₀) ∨ (v = w₀ ∧ w = v₀) := by
    intro e he hh
    obtain ⟨s, -, h'⟩ := List.any_eq_true.1 (List.all_eq_true.1 k2 e he)
    obtain ⟨h', h3⟩ := Bool.and_eq_true_iff.1 h'
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h'
    refine ⟨bits s, h1, fun t ht => hits_spec (List.all_eq_true.1 h3 t ht), fun v hv w hw a => ?_⟩
    have := indep_spec h2 hv hw a
    rcases hh with rfl | rfl <;> simp only [Prod.mk.injEq] at this <;> simp only [Fin.ext_iff] <;> omega
  have k := List.all_eq_true.1 (List.all_eq_true.1 k1 v₀ (List.mem_finRange v₀)) w₀ (List.mem_finRange w₀)
  have h0 : (nb v₀).testBit w₀ = true := h
  have hb' : (bases.any fun t => isIn v₀ t && isIn w₀ t) = false := by
    refine Bool.eq_false_iff.2 fun hh => ?_
    obtain ⟨t, ht, h'⟩ := List.any_eq_true.1 hh
    simp only [Bool.and_eq_true, isIn_iff] at h'
    exact hb ⟨t, ht, h'⟩
  rw [h0, hb'] at k
  rcases (by simpa using k : (v₀.val, w₀.val) ∈ outside ∨ (w₀.val, v₀.val) ∈ outside) with h' | h'
  exacts [fin _ h' (Or.inl rfl), fin _ h' (Or.inr rfl)]

/-- **Colourings exist, and no other ray has a fixed value.** -/
theorem others_free (v : Fin 26) (h : v ≠ X) : (∃ c, IsCol c ∧ v ∈ c) ∧ ∃ c, IsCol c ∧ v ∉ c := by
  have k : ∀ v, v ≠ X → (∃ s ∈ oneAt, s.testBit v = true) ∧ ∃ s ∈ zeroAt, s.testBit v = false := by decide +kernel
  have k2 : ((oneAt ++ zeroAt).all fun s => indep s (26, 26) && bases.all (hits s)) = true := by decide +kernel
  have k2 : ∀ s ∈ oneAt ++ zeroAt, indep s (26, 26) = true ∧ ∀ t ∈ bases, hits s t = true := fun s hs => by
    have := Bool.and_eq_true_iff.1 (List.all_eq_true.1 k2 s hs)
    exact ⟨this.1, List.all_eq_true.1 this.2⟩
  have col : ∀ s ∈ oneAt ++ zeroAt, IsCol (bits s) := fun s hs => by
    refine ⟨fun v hv w hw a => ?_, fun t ht => hits_spec ((k2 s hs).2 t ht)⟩
    have hv := v.2; have hw := w.2
    rcases indep_spec (k2 s hs).1 ‹_› ‹_› a with e | e <;> · have := congrArg Prod.fst e; dsimp only at this; omega
  obtain ⟨⟨s, hs, h1⟩, s', hs', h2⟩ := k v h
  exact ⟨⟨_, col s (List.mem_append_left _ hs), h1⟩, _, col s' (List.mem_append_right _ hs'), fun hh => by
    have : s'.testBit v = true := hh
    rw [h2] at this; cases this⟩

end NineTriples
