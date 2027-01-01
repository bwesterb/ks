import CommonVertex.Statement
import RigidFifteen.Copied

/-! # The four rules against squares, and the root of section 3 -/

open scoped Classical
open SevenAndThree (NoSquare)

namespace CommonVertex

theorem square_rules : SquareRules := fun V G D => by
  constructor
  · intro sq
    refine ⟨fun u v w z uv h1 h2 h3 h4 => Subtype.ext (sq _ _ _ _ (fun e => uv (Subtype.ext e)) h1 h2 h3 h4), fun u v w z uv h1 h2 h3 h4 => Subtype.ext (sq _ _ _ _ (fun e => uv (Subtype.ext e)) h1 h2 h3 h4), ?_, ?_, ?_, ?_⟩
    · rintro i hi a - b - ab h1 h2 c hc ⟨h3, h4⟩; exact ab (sq i c a b (fun e => hi (e ▸ hc)) h1 h3 h2 h4)
    · intro i _ j _ ij a _ b _ h1 h2 h3 h4; exact sq i j a b ij h1 h2 h3 h4
    · -- `i, b` have the common neighbours `j, a`
      intro i hi j hj ij a ha b hb h1 h2 h3; exact hj ((sq i b j a (fun e => hi (e ▸ hb)) ij h2.symm h1 h3.symm) ▸ ha)
    · rintro i - j - ij l hl h1 h2 a ha ⟨h3, h4⟩; exact hl ((sq i j l a ij h1.symm h2.symm h3 h4) ▸ ha)
  · rintro ⟨s1, s2, r1, r2, r3, r4⟩ u v w z uv h1 h2 h3 h4
    by_contra wz
    by_cases hu : u ∈ D <;> by_cases hv : v ∈ D <;> by_cases hw : w ∈ D <;> by_cases hz : z ∈ D
    · exact wz (congrArg Subtype.val (s1 ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ ⟨z, hz⟩ (fun e => uv (Subtype.mk.inj e)) h1 h2 h3 h4))
    · exact r1 z hz u hu v hv uv h3.symm h4.symm w hw ⟨h1.symm, h2.symm⟩
    · exact r1 w hw u hu v hv uv h1.symm h2.symm z hz ⟨h3.symm, h4.symm⟩
    · exact uv (r2 w hw z hz wz u hu v hv h1.symm h3.symm h2.symm h4.symm)
    · exact r1 v hv w hw z hz wz h2 h4 u hu ⟨h1, h3⟩
    · exact r3 v hv z hz h4 w hw u hu h2 h3.symm h1.symm
    · exact r3 v hv w hw h2 z hz u hu h4 h1.symm h3.symm
    · exact r4 w hw z hz wz v hv h2 h4 u hu ⟨h1.symm, h3.symm⟩
    · exact r1 u hu w hw z hz wz h1 h3 v hv ⟨h2, h4⟩
    · exact r3 u hu z hz h3 w hw v hv h1 h4.symm h2.symm
    · exact r3 u hu w hw h1 z hz v hv h3 h2.symm h4.symm
    · exact r4 w hw z hz wz u hu h1 h3 v hv ⟨h2.symm, h4.symm⟩
    · exact wz (r2 u hu v hv uv w hw z hz h1 h2 h3 h4)
    · exact r4 u hu v hv uv z hz h3.symm h4.symm w hw ⟨h1, h2⟩
    · exact r4 u hu v hv uv w hw h1.symm h2.symm z hz ⟨h3, h4⟩
    · exact wz (congrArg Subtype.val (s2 ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ ⟨z, hz⟩ (fun e => uv (Subtype.mk.inj e)) h1 h2 h3 h4))

/-! ### The root -/

variable {V : Type} [Fintype V] {G : SimpleGraph V} {v a w : V}

theorem mem_near : w ∈ near G v ↔ G.Adj v w := by simp [near]
theorem mem_far : w ∈ far G v ↔ w ≠ v ∧ ¬G.Adj v w := by simp [far]
theorem mem_group : w ∈ group G v a ↔ w ∈ far G v ∧ G.Adj a w := by simp [group]
theorem mem_partner : w ∈ partner G v a ↔ G.Adj v w ∧ G.Adj a w := by simp [partner, near]

/-- The degree of a neighbour of the root. -/
theorem deg_near (h : a ∈ near G v) : (near G a).card = 1 + (group G v a).card + (partner G v a).card := by
  have e : near G a = insert v (group G v a ∪ partner G v a) := by
    ext w
    rw [Finset.mem_insert, Finset.mem_union, mem_group, mem_partner, mem_far, mem_near]
    have := (mem_near.1 h).symm
    by_cases wv : w = v
    · subst wv; simp [this]
    · tauto
  have dis : Disjoint (group G v a) (partner G v a) := Finset.disjoint_left.2 fun w h1 h2 => (mem_far.1 (mem_group.1 h1).1).2 (mem_partner.1 h2).1
  have nv : v ∉ group G v a ∪ partner G v a := fun k => by
    rcases Finset.mem_union.1 k with k | k
    · exact (mem_far.1 (mem_group.1 k).1).1 rfl
    · exact G.loopless.irrefl v (mem_partner.1 k).1
  rw [e, Finset.card_insert_of_notMem nv, Finset.card_union_of_disjoint dis]; omega

/-- The degree of a member of `R`. -/
theorem deg_far (h : w ∈ far G v) : (near G w).card = (group G v w).card + (partner G v w).card := by
  have e : near G w = group G v w ∪ partner G v w := by
    ext u
    rw [Finset.mem_union, mem_group, mem_partner, mem_far, mem_near]
    have := (mem_far.1 h).2
    by_cases uv : u = v
    · subst uv
      have : ¬G.Adj w u := fun k => this k.symm
      simp [this]
    · tauto
  rw [e, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun u h1 h2 => (mem_far.1 (mem_group.1 h1).1).2 (mem_partner.1 h2).1)]

/-- Any other vertex has at most one neighbour among the neighbours of the root. -/
theorem partner_le (sq : NoSquare G) (h : a ≠ v) : (partner G v a).card ≤ 1 := Finset.card_le_one.2 fun w hw u hu => by
  obtain ⟨h1, h2⟩ := mem_partner.1 hw
  obtain ⟨h3, h4⟩ := mem_partner.1 hu
  exact sq v a w u h.symm h1 h2 h3 h4

theorem roots : Roots := fun V _ G c sq low => by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨v, -, mx⟩ := Finset.exists_max_image Finset.univ (fun w => (near G w).card) Finset.univ_nonempty
  have mx : ∀ w, (near G w).card ≤ (near G v).card := fun w => mx w (Finset.mem_univ w)
  have ne : ∀ {a}, a ∈ near G v → a ≠ v := fun h e => G.loopless.irrefl v (by rw [mem_near, e] at h; exact h)
  have order : (far G v).card + (near G v).card = 19 := by
    have e : insert v (far G v ∪ near G v) = Finset.univ := by
      ext w; rw [Finset.mem_insert, Finset.mem_union, mem_far, mem_near]
      constructor
      · intro _; exact Finset.mem_univ w
      · intro _; tauto
    have dis : Disjoint (far G v) (near G v) := Finset.disjoint_left.2 fun w h1 h2 => (mem_far.1 h1).2 (mem_near.1 h2)
    have nv : v ∉ far G v ∪ near G v := fun k => by
      rcases Finset.mem_union.1 k with k | k
      · exact (mem_far.1 k).1 rfl
      · exact ne k rfl
    have h := congrArg Finset.card e
    rw [Finset.card_insert_of_notMem nv, Finset.card_union_of_disjoint dis, Finset.card_univ, c] at h
    omega
  have dis : ∀ a ∈ near G v, ∀ b ∈ near G v, a ≠ b → Disjoint (group G v a) (group G v b) := fun a ha b hb ab => Finset.disjoint_left.2 fun w h1 h2 =>
    (mem_far.1 (mem_group.1 h1).1).1 (sq a b w v ab (mem_group.1 h1).2 (mem_group.1 h2).2 (mem_near.1 ha).symm (mem_near.1 hb).symm)
  have size : ∀ a ∈ near G v, 4 ≤ 1 + (group G v a).card + (partner G v a).card ∧ 1 + (group G v a).card + (partner G v a).card ≤ (near G v).card := fun a ha => by
    rw [← deg_near ha]; exact ⟨low a, mx a⟩
  refine ⟨v, ⟨low v, ?_⟩, mx, order, fun a ha => partner_le sq (ne ha), fun w hw => ?_, dis, fun w hw e => ?_, fun w hw e a ha k => ?_, size, fun a ha w hw w' hw' ww => ?_, fun a ha b hb ab w hw w' hw' o => ?_⟩
  · -- `2 d ≤ 19 - d`
    have s := Finset.sum_le_sum (s := near G v) (f := fun _ => 2) (g := fun a => (group G v a).card) fun a ha => by
      have := (size a ha).1; have := partner_le sq (ne ha); omega
    rw [← Finset.card_biUnion dis, Finset.sum_const, smul_eq_mul] at s
    have := Finset.card_le_card (show (near G v).biUnion (group G v) ⊆ far G v from Finset.biUnion_subset.2 fun a _ => Finset.filter_subset _ _)
    omega
  · have h1 := deg_far hw
    have h2 := low w
    have h3 := mx w
    have := partner_le sq (mem_far.1 hw).1
    omega
  · have h1 := deg_far hw
    have h2 := low w
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < (partner G v w).card by omega)
    obtain ⟨h3, h4⟩ := mem_partner.1 ha
    exact ⟨a, mem_near.2 h3, mem_group.2 ⟨hw, h4.symm⟩⟩
  · have h1 := deg_far hw
    have h3 := mx w
    have := Finset.card_pos.2 ⟨a, mem_partner.2 ⟨mem_near.1 ha, (mem_group.1 k).2.symm⟩⟩
    omega
  · -- `a` and a common neighbour of two members of its group
    refine Finset.disjoint_left.2 fun u h1 h2 => ?_
    have hu := (mem_far.1 (mem_group.1 h1).1).2
    exact hu ((sq w w' a u ww (mem_group.1 hw).2.symm (mem_group.1 hw').2.symm (mem_group.1 h1).2 (mem_group.1 h2).2) ▸ mem_near.1 ha)
  · -- the square `a b w' w`
    have h1 := mem_group.1 hw
    have h2 := mem_group.1 hw'
    exact (mem_far.1 h1.1).2 ((sq a w' b w (fun e => (mem_far.1 h2.1).2 (e ▸ mem_near.1 ha)) ab h2.2.symm h1.2 o.symm) ▸ mem_near.1 hb)

end CommonVertex
