import TwoPartitions.Statement
import SevenAndThree.Shapes

/-!
# What two disjoint partitions with a connected dual give (057zzat, section 3)

`exact_of`: for real rays with two disjoint partitions into bases, no further right angles, a connected dual and a three-colouring, the rest of `Exact` follows: the numbers, no further base, exactly two
partitions, the rank over every field.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays same noSquare)

namespace TwoPartitions

variable {V : Type} [DecidableEq V] [Fintype V] {x : V → E} {P Q : Finset (Finset V)}

/-- The number of members of a partition. -/
theorem IsPartition.card {G : SimpleGraph V} (h : IsPartition G P) : 3 * P.card = Fintype.card V := by
  have e : P.biUnion id = univ := eq_univ_iff_forall.2 fun v => by obtain ⟨t, ht, -⟩ := h.once v; exact mem_biUnion.2 ⟨t, ht.1, ht.2⟩
  rw [← card_univ, ← e, card_biUnion, sum_congr rfl fun t ht => (show (id t).card = 3 from (h.base t ht).card_eq), sum_const, smul_eq_mul, mul_comm]
  intro s hs t ht ne
  exact disjoint_left.2 fun v hv hv' => ne ((h.once v).unique ⟨hs, hv⟩ ⟨ht, hv'⟩)

/-- Propagation along the dual. -/
theorem spread {B : Finset (Finset V)} (c : (dual B).Connected) {α : Type*} (f : B → α) (h : ∀ s t, (dual B).Adj s t → f s = f t) (s t : B) : f s = f t := by
  obtain ⟨w⟩ := c.preconnected s t
  induction w with
  | nil => rfl
  | cons a _ ih => exact (h _ _ a).trans ih

section
variable (hP : IsPartition (orthGraph x) P) (hQ : IsPartition (orthGraph x) Q) (d : Disjoint P Q)
include hP hQ d

/-- Two members with a common ray: one of each partition. -/
theorem cross {s t : (P ∪ Q : Finset (Finset V))} (h : (dual (P ∪ Q)).Adj s t) : (s.1 ∈ P ∧ s.1 ∉ Q ∧ t.1 ∈ Q ∧ t.1 ∉ P) ∨ (s.1 ∈ Q ∧ s.1 ∉ P ∧ t.1 ∈ P ∧ t.1 ∉ Q) := by
  obtain ⟨ne, v, h1, h2⟩ := h
  have d' : ∀ {a}, a ∈ P → a ∉ Q := fun h => disjoint_left.1 d h
  rcases mem_union.1 s.2 with a | a <;> rcases mem_union.1 t.2 with b | b
  · exact absurd (Subtype.ext ((hP.once v).unique ⟨a, h1⟩ ⟨b, h2⟩)) ne
  · exact Or.inl ⟨a, d' a, b, fun k => d' k b⟩
  · exact Or.inr ⟨a, fun k => d' k a, b, d' b⟩
  · exact absurd (Subtype.ext ((hQ.once v).unique ⟨a, h1⟩ ⟨b, h2⟩)) ne

/-- **At most two partitions.** -/
theorem only_two (hb : ∀ t, (orthGraph x).IsNClique 3 t → t ∈ P ∪ Q) (c : (dual (P ∪ Q)).Connected) (R : Finset (Finset V)) (hR : IsPartition (orthGraph x) R) : R = P ∨ R = Q := by
  have flip : ∀ s t, (dual (P ∪ Q)).Adj s t → ((s.1 ∈ R ↔ s.1 ∈ P) = (t.1 ∈ R ↔ t.1 ∈ P)) := fun s t a => by
    obtain ⟨ne, v, h1, h2⟩ := id a
    have one : s.1 ∈ R ↔ t.1 ∉ R := by
      constructor
      · exact fun k k' => ne (Subtype.ext ((hR.once v).unique ⟨k, h1⟩ ⟨k', h2⟩))
      · intro k
        obtain ⟨r, ⟨r1, r2⟩, -⟩ := hR.once v
        have rb := mem_union.1 (hb r (hR.base r r1))
        have : r = s.1 ∨ r = t.1 := by
          rcases cross hP hQ d a with ⟨a1, -, a2, -⟩ | ⟨a1, -, a2, -⟩ <;> rcases rb with b | b
          · exact Or.inl ((hP.once v).unique ⟨b, r2⟩ ⟨a1, h1⟩)
          · exact Or.inr ((hQ.once v).unique ⟨b, r2⟩ ⟨a2, h2⟩)
          · exact Or.inr ((hP.once v).unique ⟨b, r2⟩ ⟨a2, h2⟩)
          · exact Or.inl ((hQ.once v).unique ⟨b, r2⟩ ⟨a1, h1⟩)
        rcases this with e | e
        · exact e ▸ r1
        · exact absurd (e ▸ r1) k
    have two := cross hP hQ d a
    apply propext; tauto
  have sub : ∀ t ∈ R, t ∈ P ∪ Q := fun t ht => hb t (hR.base t ht)
  have dj : ∀ {a}, a ∈ P → a ∉ Q := fun h => disjoint_left.1 d h
  obtain ⟨s⟩ := c.nonempty
  by_cases k : (s.1 ∈ R ↔ s.1 ∈ P)
  · left; ext t
    by_cases m : t ∈ P ∪ Q
    · exact (spread c (fun t => (t.1 ∈ R ↔ t.1 ∈ P)) flip s ⟨t, m⟩) ▸ k
    · exact ⟨fun a => absurd (sub t a) m, fun a => absurd (mem_union_left _ a) m⟩
  · right; ext t
    by_cases m : t ∈ P ∪ Q
    · have a : ¬ (t ∈ R ↔ t ∈ P) := by have := spread c (fun t => (t.1 ∈ R ↔ t.1 ∈ P)) flip s ⟨t, m⟩; exact fun b => k (this.symm ▸ b)
      have b := mem_union.1 m; have := dj (a := t); tauto
    · exact ⟨fun a => absurd (sub t a) m, fun a => absurd (mem_union_right _ a) m⟩

/-- **The rank over every field.** -/
theorem rank_eq (c : (dual (P ∪ Q)).Connected) (K : Type) [Field K] :
    Module.finrank K (Submodule.span K (Set.range fun t : (P ∪ Q : Finset (Finset V)) => row K t.1)) = (P ∪ Q).card - 1 := by
  set L := Fintype.linearCombination K fun t : (P ∪ Q : Finset (Finset V)) => row K t.1 with hL
  have key : ∀ (a : (P ∪ Q : Finset (Finset V)) → K) (v : V) (s t : (P ∪ Q : Finset (Finset V))), s ≠ t → v ∈ s.1 → v ∈ t.1 → L a v = a s + a t := fun a v s t ne h1 h2 => by
    rw [hL, Fintype.linearCombination_apply, Finset.sum_apply, ← add_sum_erase _ _ (mem_univ s), ← add_sum_erase _ _ (mem_erase.2 ⟨ne.symm, mem_univ t⟩), sum_eq_zero]
    · simp [row, h1, h2]
    · intro r hr
      rw [mem_erase, mem_erase] at hr
      have : v ∉ r.1 := fun h3 => by
        have c1 := cross hP hQ d (s := r) (t := s) ⟨hr.2.1, v, h3, h1⟩; have c2 := cross hP hQ d (s := r) (t := t) ⟨hr.1, v, h3, h2⟩; have c3 := cross hP hQ d (s := s) (t := t) ⟨ne, v, h1, h2⟩
        tauto
      simp [row, this]
  have two : ∀ v, ∃ s t : (P ∪ Q : Finset (Finset V)), s ≠ t ∧ v ∈ s.1 ∧ v ∈ t.1 := fun v => by
    obtain ⟨s, hs, -⟩ := hP.once v; obtain ⟨t, ht, -⟩ := hQ.once v
    exact ⟨⟨s, mem_union_left _ hs.1⟩, ⟨t, mem_union_right _ ht.1⟩, fun e => disjoint_left.1 d hs.1 (by rw [show s = t from congrArg Subtype.val e]; exact ht.1), hs.2, ht.2⟩
  let σ : (P ∪ Q : Finset (Finset V)) → K := fun t => if t.1 ∈ P then 1 else -1
  have σ2 : ∀ t, σ t * σ t = 1 := fun t => by by_cases h : t.1 ∈ P <;> simp [σ, h]
  have σ1 : ∀ s t, (dual (P ∪ Q)).Adj s t → σ s = - σ t := fun s t a => by
    rcases cross hP hQ d a with ⟨a1, -, -, a2⟩ | ⟨-, a1, a2, -⟩ <;> simp [σ, a1, a2]
  have ker : Module.finrank K (LinearMap.ker L) = 1 := by
    have m : σ ∈ LinearMap.ker L := LinearMap.mem_ker.2 (funext fun v => by
      obtain ⟨s, t, ne, h1, h2⟩ := two v
      rw [key σ v s t ne h1 h2, σ1 s t ⟨ne, v, h1, h2⟩]; simp)
    obtain ⟨s⟩ := c.nonempty
    refine finrank_eq_one (⟨σ, m⟩ : LinearMap.ker L) (fun e => ?_) fun w => ⟨σ s * w.1 s, Subtype.ext (funext fun t => ?_)⟩
    · have := congrFun (congrArg Subtype.val e) s
      have h := σ2 s; rw [show σ s = 0 from this] at h; simp at h
    · have := spread c (fun t => σ t * w.1 t) (fun s t a => by
        obtain ⟨ne, v, h1, h2⟩ := id a
        have z := key w.1 v s t ne h1 h2
        rw [LinearMap.mem_ker.1 w.2] at z
        have z' : w.1 s = - w.1 t := eq_neg_of_add_eq_zero_left z.symm
        rw [z', σ1 s t a]; ring) s t
      change σ s * w.1 s * σ t = w.1 t
      rw [show σ s * w.1 s = σ t * w.1 t from this, mul_right_comm, σ2, one_mul]
  have rn := LinearMap.finrank_range_add_finrank_ker L
  rw [ker, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hL, Fintype.range_linearCombination] at rn
  omega

end

/-- **Section 3 of 057zzat in general.** -/
theorem exact_of {m : ℕ} (hx : RealRays x) (card : Fintype.card V = 3 * m) (hP : IsPartition (orthGraph x) P) (hQ : IsPartition (orthGraph x) Q) (d : Disjoint P Q)
    (edge : ∀ v w, (orthGraph x).Adj v w → ∃ t ∈ P ∪ Q, v ∈ t ∧ w ∈ t) (c : (dual (P ∪ Q)).Connected) (col : ∃ col : V → Fin 3, ∀ v w, (orthGraph x).Adj v w → col v ≠ col w) : Exact x m P Q := by
  have sq := noSquare hx.1 hx.2
  have base : ∀ t ∈ P ∪ Q, (orthGraph x).IsNClique 3 t := fun t ht => (mem_union.1 ht).elim (hP.base t) (hQ.base t)
  have all : ∀ t, (orthGraph x).IsNClique 3 t → t ∈ P ∪ Q := fun t ht => by
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    obtain ⟨s, hs, ha, hb⟩ := edge a b ab
    rw [same sq ht (base s hs) ab.1 (by simp) (by simp) ha hb]; exact hs
  have p1 := hP.card; have q1 := hQ.card
  have u : (P ∪ Q).card = 2 * m := by rw [card_union_of_disjoint d]; omega
  refine ⟨hx, card, hP, hQ, d, ⟨by omega, by omega⟩, ?_, fun t => ⟨all t, base t⟩, only_two hP hQ d all c, c, fun K _ => by rw [rank_eq hP hQ d c K, u], col⟩
  classical
  have deg : ∀ v ∈ univ, (orthGraph x).degree v = 4 := fun v _ => by
    obtain ⟨s, ⟨s1, s2⟩, -⟩ := hP.once v; obtain ⟨t, ⟨t1, t2⟩, -⟩ := hQ.once v
    have ne : s ≠ t := fun e => disjoint_left.1 d s1 (e ▸ t1)
    have e : (orthGraph x).neighborFinset v = s.erase v ∪ t.erase v := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, mem_union, mem_erase, mem_erase]
      constructor
      · intro a
        obtain ⟨r, hr, r1, r2⟩ := edge v w a
        rcases mem_union.1 hr with k | k
        · exact Or.inl ⟨a.1.symm, (hP.once v).unique ⟨k, r1⟩ ⟨s1, s2⟩ ▸ r2⟩
        · exact Or.inr ⟨a.1.symm, (hQ.once v).unique ⟨k, r1⟩ ⟨t1, t2⟩ ▸ r2⟩
      · rintro (k | k)
        · exact (hP.base s s1).isClique s2 k.2 k.1.symm
        · exact (hQ.base t t1).isClique t2 k.2 k.1.symm
    have dj : Disjoint (s.erase v) (t.erase v) := disjoint_left.2 fun w a b => by
      rw [mem_erase] at a b
      exact ne (same sq (hP.base s s1) (hQ.base t t1) a.1 a.2 s2 b.2 t2)
    refine (SimpleGraph.card_neighborFinset_eq_degree _ v).symm.trans ?_
    rw [e, card_union_of_disjoint dj, card_erase_of_mem s2, card_erase_of_mem t2, (hP.base s s1).card_eq, (hQ.base t t1).card_eq]
  have k := SimpleGraph.sum_degrees_eq_twice_card_edges (orthGraph x)
  rw [sum_congr rfl deg, sum_const, card_univ, card, smul_eq_mul] at k
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; omega

end TwoPartitions
