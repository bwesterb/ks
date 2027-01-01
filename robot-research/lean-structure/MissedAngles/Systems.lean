import MissedAngles.Three

/-! # Uncolourable systems: missed bases and overlaps (088, 088c section 3) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles
open SharedRays (System Sel missed mult mem_missed)
open Classical

namespace MissedAngles

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {S : Finset V}

theorem overlap_eq {a b : E} : overlap a b = |⟪nz a, nz b⟫_ℝ| := by
  rw [inner_nz, overlap, abs_mul, abs_mul, abs_inv, abs_inv, abs_norm, abs_norm, div_eq_mul_inv, mul_inv]; ring

/-- The unit vectors of the selected rays. -/
def unitSet (x : V → E) (S : Finset V) : Set E := {v | ∃ a ∈ S, v = nz (x a)}

theorem units (h : System x F) : Units (unitSet x S) := by rintro v ⟨a, -, rfl⟩; exact norm_nz (h.rays.ne_zero a)

/-- **In an uncolourable system no selection can be extended to the bases it misses.** -/
theorem not_extends (h : System x F) (hS : Sel x S) {n : ℕ} (T : Fin n → Finset V) (hT : ∀ k, T k ∈ missed F S) (cov : ∀ t ∈ missed F S, ∃ k, T k = t) :
    ∃ G : Fin n → Fin 3 → E, (∀ k, Orthonormal ℝ (G k)) ∧ ¬Extends (unitSet x S) G := by
  have ex : ∀ k, ∃ v : Fin 3 → V, (∀ i, v i ∈ T k) ∧ ∀ i j, i ≠ j → ⟪x (v i), x (v j)⟫_ℝ = 0 := by
    intro k
    have b : (orthGraph x).IsNClique 3 (T k) := h.base _ (mem_missed.1 (hT k)).1
    obtain ⟨a, b, c, h1, h2, h3, e⟩ := SimpleGraph.is3Clique_iff.1 b
    have o1 := (orthGraph_adj.1 h1).2; have o2 := (orthGraph_adj.1 h2).2; have o3 := (orthGraph_adj.1 h3).2
    refine ⟨![a, b, c], fun i => by rw [e]; fin_cases i <;> simp, fun i j ij => ?_⟩
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl ij
      | exact o1 | exact o2 | exact o3
      | (rw [real_inner_comm]; first | exact o1 | exact o2 | exact o3)
  choose v hv o using ex
  refine ⟨fun k i => nz (x (v k i)), fun k => ⟨fun i => norm_nz (h.rays.ne_zero _), fun i j ij => inner_nz_zero (o k i j ij)⟩, ?_⟩
  rintro ⟨c, c1, c2⟩
  have nz_ne : ∀ {a b : E}, ⟪nz a, nz b⟫_ℝ ≠ 0 → ⟪a, b⟫_ℝ ≠ 0 := fun h z => h (inner_nz_zero z)
  obtain ⟨t, ht, ht'⟩ := h.uncol ((S : Set V) ∪ Set.range fun k => v k (c k)) (by
    rintro a (ha | ⟨k, rfl⟩) b (hb | ⟨l, rfl⟩) n
    · exact hS a ha b hb n
    · exact nz_ne (c1 l _ ⟨a, ha, rfl⟩)
    · rw [real_inner_comm]; exact nz_ne (c1 k _ ⟨b, hb, rfl⟩)
    · exact nz_ne (c2 k l))
  obtain ⟨k, rfl⟩ := cov t (mem_missed.2 ⟨ht, fun a ha s => ht' a ha (Or.inl s)⟩)
  exact ht' _ (hv k (c k)) (Or.inr ⟨k, rfl⟩)

/-- A nonempty set of at most `n` elements as a list of length `n`. -/
theorem list_of {α : Type} {A : Finset α} {n : ℕ} (ne : A.Nonempty) (h : A.card ≤ n) : ∃ T : Fin n → α, (∀ k, T k ∈ A) ∧ ∀ t ∈ A, ∃ k, T k = t := by
  obtain ⟨d, hd⟩ := ne
  refine ⟨fun k => if h : k.1 < A.card then (A.equivFin.symm ⟨k.1, h⟩ : α) else d, fun k => ?_, fun t ht => ?_⟩
  · dsimp only; split_ifs with h; exacts [(A.equivFin.symm _).2, hd]
  · refine ⟨⟨(A.equivFin ⟨t, ht⟩).1, (A.equivFin ⟨t, ht⟩).2.trans_le h⟩, ?_⟩
    simp

/-- A selection misses a base. -/
theorem missed_nonempty (h : System x F) (hS : Sel x S) : (missed F S).Nonempty := by
  obtain ⟨t, ht, k⟩ := h.uncol S hS
  exact ⟨t, mem_missed.2 ⟨ht, k⟩⟩

/-- **088, one missed base**: two selected rays have overlap at most 1/2 (angle at least 60 degrees). -/
theorem one_missed (h : System x F) (hS : Sel x S) (c : (missed F S).card ≤ 1) : ∃ a ∈ S, ∃ b ∈ S, overlap (x a) (x b) ≤ 1 / 2 := by
  obtain ⟨T, hT, cov⟩ := list_of (missed_nonempty h hS) c
  obtain ⟨G, hG, no⟩ := not_extends h hS T hT cov
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, k⟩ := one_base (units h) (hG 0) fun i ai => no ⟨fun _ => i, fun k => by rw [Subsingleton.elim k 0]; exact ai,
    fun k l => by rw [Subsingleton.elim k 0, Subsingleton.elim l 0, inner_self_one ((hG 0).1 i)]; exact one_ne_zero⟩
  exact ⟨a, ha, b, hb, by rw [overlap_eq]; exact k⟩

/-- **088, two missed bases**: two selected rays have overlap below `μ`, or three have all their overlaps equal to `μ`. -/
theorem two_missed {μ : ℝ} (hμ : IsMu μ) (h : System x F) (hS : Sel x S) (c : (missed F S).card ≤ 2) :
    (∃ a ∈ S, ∃ b ∈ S, overlap (x a) (x b) < μ) ∨ ∃ p ∈ S, ∃ q ∈ S, ∃ t ∈ S, overlap (x p) (x q) = μ ∧ overlap (x p) (x t) = μ ∧ overlap (x q) (x t) = μ := by
  obtain ⟨T, hT, cov⟩ := list_of (missed_nonempty h hS) c
  obtain ⟨G, hG, no⟩ := not_extends h hS T hT cov
  have key := two_bases hμ (units (S := S) h) (hG 0) (hG 1) (fun i j ai aj => by
    by_contra o
    refine no ⟨![i, j], fun k => by fin_cases k; exacts [ai, aj], fun k l => ?_⟩
    have s0 : ⟪G 0 i, G 0 i⟫_ℝ ≠ 0 := by rw [inner_self_one ((hG 0).1 i)]; exact one_ne_zero
    have s1 : ⟪G 1 j, G 1 j⟫_ℝ ≠ 0 := by rw [inner_self_one ((hG 1).1 j)]; exact one_ne_zero
    fin_cases k <;> fin_cases l
    exacts [s0, o, by rw [real_inner_comm]; exact o, s1])
  simp only [overlap_eq]
  rcases key with ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, k⟩ | ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, _, ⟨t, ht, rfl⟩, k1, k2, k3, -⟩
  · exact Or.inl ⟨a, ha, b, hb, k⟩
  · exact Or.inr ⟨p, hp, q, hq, t, ht, k1, k2, k3⟩

/-- **088c, three missed bases**: two selected rays have overlap below `(5 - √5)/4` (angle above 46.29 degrees). -/
theorem three_missed (h : System x F) (hS : Sel x S) (c : (missed F S).card ≤ 3) : ∃ a ∈ S, ∃ b ∈ S, overlap (x a) (x b) < bound3 := by
  obtain ⟨T, hT, cov⟩ := list_of (missed_nonempty h hS) c
  obtain ⟨G, hG, no⟩ := not_extends h hS T hT cov
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, k⟩ := three_bases (units h) hG no
  exact ⟨a, ha, b, hb, by rw [overlap_eq]; exact k⟩

/-- **088c, section 3**: rays at pairwise overlap at least `(5 - √5)/4`, in particular at pairwise angles of at most 45 degrees, miss at least four bases. -/
theorem close_misses_four (h : System x F) (hS : ∀ a ∈ S, ∀ b ∈ S, bound3 ≤ overlap (x a) (x b)) : 4 ≤ (missed F S).card := by
  have sel : Sel x S := by
    intro a ha b hb n o
    have := hS a ha b hb
    rw [overlap, o, abs_zero, zero_div] at this
    linarith [bound3_bounds.1]
  by_contra c
  obtain ⟨a, ha, b, hb, k⟩ := three_missed h sel (by omega)
  exact absurd (hS a ha b hb) (not_le.2 k)

theorem forty_five (h : System x F) (hS : ∀ a ∈ S, ∀ b ∈ S, √2 / 2 ≤ overlap (x a) (x b)) : 4 ≤ (missed F S).card := by
  refine close_misses_four h fun a ha b hb => le_trans ?_ (hS a ha b hb)
  have : (1.414 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith [bound3_bounds.2]

/-- Dropping the rays `A` from a selection costs at most their multiplicities. -/
theorem missed_drop (A : Finset V) : (missed F (S \ A)).card ≤ (missed F S).card + ∑ a ∈ A, mult F a := by
  refine le_trans (Finset.card_le_card (t := missed F S ∪ A.biUnion fun a => F.filter fun t => a ∈ t) fun t ht => ?_)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  obtain ⟨h1, h2⟩ := mem_missed.1 ht
  by_cases k : ∃ a ∈ A, a ∈ t
  · obtain ⟨a, ha, at'⟩ := k
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨h1, at'⟩⟩)
  · push Not at k
    exact Finset.mem_union_left _ (mem_missed.2 ⟨h1, fun a ha s => h2 a ha (Finset.mem_sdiff.2 ⟨s, fun h => k a h ha⟩)⟩)

/-- **088c, section 3, the weighted test**: let `A` meet every pair of selected rays with overlap below `(5 - √5)/4`; at most `μ`; at most 1/2.
Then the missed bases and the multiplicities of `A` add up to at least four, three, two. -/
theorem covers {μ : ℝ} (hμ : IsMu μ) (h : System x F) (hS : Sel x S) (A : Finset V) :
    ((∀ a ∈ S, ∀ b ∈ S, overlap (x a) (x b) < bound3 → a ∈ A ∨ b ∈ A) → 4 ≤ (missed F S).card + ∑ a ∈ A, mult F a) ∧
    ((∀ a ∈ S, ∀ b ∈ S, overlap (x a) (x b) ≤ μ → a ∈ A ∨ b ∈ A) → 3 ≤ (missed F S).card + ∑ a ∈ A, mult F a) ∧
    ((∀ a ∈ S, ∀ b ∈ S, overlap (x a) (x b) ≤ 1 / 2 → a ∈ A ∨ b ∈ A) → 2 ≤ (missed F S).card + ∑ a ∈ A, mult F a) := by
  have sel : Sel x (S \ A) := fun a ha b hb n => hS a (Finset.mem_sdiff.1 (Finset.mem_coe.1 ha)).1 b (Finset.mem_sdiff.1 (Finset.mem_coe.1 hb)).1 n
  have d := missed_drop (F := F) (S := S) A
  have no : ∀ {a b : V}, a ∈ S \ A → b ∈ S \ A → (a ∈ A ∨ b ∈ A) → False := fun ha hb k =>
    k.elim (Finset.mem_sdiff.1 ha).2 (Finset.mem_sdiff.1 hb).2
  have s : ∀ {a : V}, a ∈ S \ A → a ∈ S := fun h => (Finset.mem_sdiff.1 h).1
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩ <;> by_contra n
  · obtain ⟨a, ha, b, hb, k⟩ := three_missed h sel (by omega)
    exact no ha hb (c a (s ha) b (s hb) k)
  · rcases two_missed hμ h sel (by omega) with ⟨a, ha, b, hb, k⟩ | ⟨a, ha, b, hb, t, -, k, -⟩
    · exact no ha hb (c a (s ha) b (s hb) k.le)
    · exact no ha hb (c a (s ha) b (s hb) k.le)
  · obtain ⟨a, ha, b, hb, k⟩ := one_missed h sel (by omega)
    exact no ha hb (c a (s ha) b (s hb) k)

end MissedAngles
