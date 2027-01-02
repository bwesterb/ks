import ManyMisses.Protect

/-!
# Exceptional bases and their contacts (section 2)
-/

open scoped InnerProductSpace
open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open FifteenOff (Indep)
open GeneratingMinimum (Exc rg mem_rg Rest adj_rest lift put_back no_ks)

namespace ManyMisses
variable {V : Type} [Fintype V] {x : V → E} {F u G v : Fin 3 → V}

/-- **Exceptional**: each of the three rays is in this base only and has degree three. -/
def Exceptional (x : V → E) (t : Finset V) : Prop := t ∈ bases (orthGraph x) ∧ ∀ a ∈ t, mul (orthGraph x) a = 1 ∧ #{w | (orthGraph x).Adj a w} = 3

/-- **Missable**: some independent selection meets every base except this one. -/
def Missable (x : V → E) (t : Finset V) : Prop := t ∈ bases (orthGraph x) ∧ ∃ S : Finset V, Indep x S ∧ ∀ s ∈ bases (orthGraph x), s ≠ t → ∃ a ∈ s, a ∈ S

theorem base_mk {a b c : V} (ab : (orthGraph x).Adj a b) (ac : (orthGraph x).Adj a c) (bc : (orthGraph x).Adj b c) : ({a, b, c} : Finset V) ∈ bases (orthGraph x) :=
  SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨ab, ac, bc⟩)

theorem exc_data {t : Finset V} (h : Exceptional x t) : ∃ F u, rg F = t ∧ Exc x F u ∧ ∀ i, u i ∉ t := by
  obtain ⟨ht, H⟩ := h
  obtain ⟨d, c3⟩ := mem_bases.1 ht
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.1 c3
  let F : Fin 3 → V := ![a, b, c]
  have Fi : Function.Injective F := by intro i j e; fin_cases i <;> fin_cases j <;> simp_all [F]
  have rF : rg F = {a, b, c} := by ext w; simp [rg, F, Fin.exists_fin_succ, eq_comm]
  have Ft : ∀ i, F i ∈ ({a, b, c} : Finset V) := fun i => by rw [← rF]; exact mem_rg F i
  have base : ∀ i j, i ≠ j → (orthGraph x).Adj (F i) (F j) := fun i j ij => d _ (Ft i) _ (Ft j) fun e => ij (Fi e)
  have third : ∀ i, ∃ w, (univ.filter fun w => (orthGraph x).Adj (F i) w) \ (univ.filter fun j => j ≠ i).image F = {w} := fun i => by
    refine card_eq_one.1 ?_
    rw [card_sdiff_of_subset fun w hw => by obtain ⟨j, hj, rfl⟩ := mem_image.1 hw; exact mem_filter.2 ⟨mem_univ _, base i j (Ne.symm (mem_filter.1 hj).2)⟩,
      (H _ (Ft i)).2, card_image_of_injective _ Fi]
    have : ∀ i : Fin 3, #(univ.filter fun j => j ≠ i) = 2 := by decide
    have t := this i
    convert congrArg (3 - ·) t
  choose u hu using third
  have nbr : ∀ i w, (orthGraph x).Adj (F i) w ↔ w = u i ∨ ∃ j, j ≠ i ∧ F j = w := fun i w => by
    have k := Finset.ext_iff.1 (hu i) w
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, mem_image, mem_singleton] at k
    constructor
    · intro h
      by_cases q : ∃ j, j ≠ i ∧ F j = w
      · exact Or.inr q
      · exact Or.inl (k.1 ⟨h, q⟩)
    · rintro (h | ⟨j, ji, rfl⟩)
      · exact (k.2 h).1
      · exact base i j (Ne.symm ji)
  have out : ∀ i, u i ∉ ({a, b, c} : Finset V) := fun i m => by
    rw [← rF] at m; obtain ⟨j, -, e⟩ := mem_image.1 m
    have k := (Finset.ext_iff.1 (hu i) (u i)).2 (mem_singleton_self _)
    obtain ⟨k1, k2⟩ := mem_sdiff.1 k
    by_cases ji : j = i
    · rw [← e, ji] at k1; exact (mem_filter.1 k1).2.ne rfl
    · exact k2 (mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, ji⟩, e⟩)
  refine ⟨F, u, rF, ⟨base, fun i => (H _ (Ft i)).1, nbr, fun i j e => ?_⟩, out⟩
  by_contra ij
  have k := base_mk (base i j ij) ((nbr i (u i)).2 (Or.inl rfl)) ((nbr j (u i)).2 (Or.inl e))
  have := SevenChoices.unique (H _ (Ft i)).1 k ht (by simp) (Ft i)
  exact out i (by rw [← this]; simp)

theorem rest_le (h : Exc x F u) (g : Exc x G v) (n : rg F ≠ rg G) (n30 : Fintype.card V ≤ 30) : Fintype.card (Rest F G) ≤ 24 := by
  have a := card_filter_add_card_filter_not (s := (univ : Finset V)) fun w => w ∉ rg F ∧ w ∉ rg G
  have b : ({w | ¬(w ∉ rg F ∧ w ∉ rg G)} : Finset V) = rg F ∪ rg G := by ext w; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
  rw [b, card_union_of_disjoint (h.disj g n), h.cardF, g.cardF, card_univ] at a
  rw [Fintype.card_subtype]; omega

/-- **093**: without two exceptional bases at most 24 rays are left, and any ray can be zero in a labelling of them. -/
theorem with_zero (Z : ForcedOne.OneNeeds 25) (ks : IsKS x) (n30 : Fintype.card V ≤ 30) (h : Exc x F u) (g : Exc x G v) (n : rg F ≠ rg G) (w : V) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) ∧ (∀ w ∈ c, w ∉ rg F ∧ w ∉ rg G) ∧ (∀ t ∈ bases (orthGraph x), t ≠ rg F → t ≠ rg G → ∃ w ∈ t, w ∈ c) ∧ w ∉ c := by
  have c24 := rest_le h g n n30
  have fin : ∀ y : Rest F G, (y.1 = w ∨ w ∈ rg F ∨ w ∈ rg G) → ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) ∧ (∀ w ∈ c, w ∉ rg F ∧ w ∉ rg G) ∧
      (∀ t ∈ bases (orthGraph x), t ≠ rg F → t ≠ rg G → ∃ w ∈ t, w ∈ c) ∧ w ∉ c := fun y hy => by
    obtain ⟨c, hc, yc⟩ : ∃ c : Set (Rest F G), BowTies.IsColouring (fun w : Rest F G => x w) Set.univ c ∧ y ∉ c := by
      by_contra k; push Not at k
      have := Z (Rest F G) (fun w => x w) y ⟨fun _ => ks.ne_zero _, fun _ _ n => ks.not_parallel _ _ fun e => n (Subtype.ext e)⟩ k; omega
    obtain ⟨a1, a2, a3⟩ := lift h g (c := c) (fun a ha b hb k => hc.not_orth a ha b hb k.1 k.2) fun t ht => by
      obtain ⟨d1, d2⟩ := mem_bases.1 ht
      obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := card_eq_three.1 d2
      have o1 := (d1 a (by simp) b (by simp) ab).2; have o2 := (d1 a (by simp) d (by simp) ad).2; have o3 := (d1 b (by simp) d (by simp) bd).2
      obtain ⟨i, hi⟩ := hc.meets ![a, b, d] (fun i j ij => by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | exact o1 | exact o2 | exact o3 | exact (real_inner_comm _ _).trans o1 | exact (real_inner_comm _ _).trans o2 | exact (real_inner_comm _ _).trans o3) fun _ => trivial
      exact ⟨_, by fin_cases i <;> simp, hi⟩
    refine ⟨_, a1, a2, a3, fun k => ?_⟩
    rcases hy with e | e | e
    · obtain ⟨z, zc, ez⟩ := k
      exact yc (by rw [Subtype.ext (e.trans ez.symm)]; exact zc)
    · exact (a2 w k).1 e
    · exact (a2 w k).2 e
  by_cases hw : w ∉ rg F ∧ w ∉ rg G
  · exact fin ⟨w, hw⟩ (Or.inl rfl)
  · by_cases y : Nonempty (Rest F G)
    · obtain ⟨y⟩ := y; exact fin y (Or.inr (by tauto))
    · refine ⟨∅, by simp, by simp, fun t ht n1 n2 => ?_, by simp⟩
      obtain ⟨z, hz⟩ := card_pos.1 (show 0 < #t by rw [(mem_bases.1 ht).2]; omega)
      exact absurd ⟨⟨z, fun k => n1 (h.only ht hz k), fun k => n2 (g.only ht hz k)⟩⟩ y

/-- **No right angle between two exceptional bases.** -/
theorem no_contact (Z : ForcedOne.OneNeeds 25) (ks : IsKS x) (n30 : Fintype.card V ≤ 30) (h : Exc x F u) (g : Exc x G v) (n : rg F ≠ rg G) (a b : Fin 3) : ¬(orthGraph x).Adj (F a) (G b) := by
  intro k
  have nF : ∀ {i j}, G j ≠ F i := fun {i j} e => disjoint_left.1 (h.disj g n) (mem_rg F i) (by rw [← e]; exact mem_rg G j)
  have vb : v b = F a := by
    rcases (g.nbr b (F a)).1 k.symm with e | ⟨j, -, e⟩; exacts [e.symm, absurd e nF]
  obtain ⟨a', aa⟩ := exists_ne a
  obtain ⟨c, c1, c2, c3, c4⟩ := with_zero Z ks n30 h g n (u a')
  refine put_back ks h g c1 c2 c3 c4 (b := b) (fun q => (c2 _ q).1 (by rw [vb]; exact mem_rg F a)) fun q => ?_
  rcases (g.nbr b (F a')).1 q.symm with e | ⟨j, -, e⟩
  · exact aa (h.injF (e.trans vb))
  · exact nF e

/-- **No common contact of two exceptional bases.** -/
theorem no_common (Z : ForcedOne.OneNeeds 25) (ks : IsKS x) (n30 : Fintype.card V ≤ 30) (h : Exc x F u) (g : Exc x G v) (n : rg F ≠ rg G) (a b : Fin 3) : u a ≠ v b := fun e => by
  obtain ⟨c, c1, c2, c3, c4⟩ := with_zero Z ks n30 h g n (u a)
  exact put_back ks h g c1 c2 c3 c4 (b := b) (by rw [← e]; exact c4) (no_contact Z ks n30 h g n a b)

/-- A selection that misses only the exceptional base `F` contains its three contacts and no ray of `F`. -/
theorem contacts_in (ks : IsKS x) (h : Exc x F u) {S : Finset V} (ind : Indep x S) (hit : ∀ s ∈ bases (orthGraph x), s ≠ rg F → ∃ a ∈ s, a ∈ S) : (∀ i, F i ∉ S) ∧ ∀ i, u i ∈ S := by
  have out : ∀ i, F i ∉ S := fun i hi => no_ks ks (c := S) (fun a ha b hb => not_adj ind ha hb) fun t ht => by
    by_cases e : t = rg F
    · exact ⟨F i, by rw [e]; exact mem_rg F i, hi⟩
    · exact hit t ht e
  refine ⟨out, fun i => ?_⟩
  by_contra k
  refine no_ks ks (c := insert (F i) (S : Set V)) ?_ fun t ht => ?_
  · have f : ∀ w ∈ S, ¬(orthGraph x).Adj (F i) w := fun w hw q => by
      rcases (h.nbr i w).1 q with e | ⟨j, -, e⟩; exacts [k (e ▸ hw), out j (e ▸ hw)]
    rintro p (rfl | hp) q (rfl | hq) r
    exacts [r.ne rfl, f q hq r, f p hp r.symm, not_adj ind hp hq r]
  · by_cases e : t = rg F
    · exact ⟨F i, by rw [e]; exact mem_rg F i, Or.inl rfl⟩
    · obtain ⟨a, b, c⟩ := hit t ht e; exact ⟨a, b, Or.inr c⟩

/-- **The exchange**: the contact of a missable exceptional base occurs in a base, and if it occurs in one only, this base is missable and not exceptional. -/
theorem private_contact (Z : ForcedOne.OneNeeds 25) (ks : IsKS x) (n30 : Fintype.card V ≤ 30) (h : Exc x F u) (m : Missable x (rg F)) (i : Fin 3) : 1 ≤ mul (orthGraph x) (u i) ∧
    ∀ t ∈ bases (orthGraph x), u i ∈ t → mul (orthGraph x) (u i) = 1 → Missable x t ∧ ¬Exceptional x t := by
  obtain ⟨-, S, ind, hit⟩ := m
  obtain ⟨out, inS⟩ := contacts_in ks h ind hit
  let S' : Finset V := insert (F i) (S.erase (u i))
  have f : ∀ w ∈ S.erase (u i), ¬(orthGraph x).Adj (F i) w := fun w hw q => by
    obtain ⟨w1, w2⟩ := mem_erase.1 hw
    rcases (h.nbr i w).1 q with e | ⟨j, -, e⟩; exacts [w1 e, out j (e ▸ w2)]
  have adj' : ∀ a ∈ S', ∀ b ∈ S', ¬(orthGraph x).Adj a b := by
    intro a ha b hb r
    rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
    exacts [r.ne rfl, f b hb r, f a ha r.symm, not_adj ind (mem_of_mem_erase ha) (mem_of_mem_erase hb) r]
  have ind' : Indep x S' := fun a ha b hb ab o => adj' a ha b hb ⟨ab, o⟩
  have hit' : ∀ s ∈ bases (orthGraph x), u i ∉ s → ∃ a ∈ s, a ∈ S' := fun s hs n => by
    by_cases e : s = rg F
    · exact ⟨F i, by rw [e]; exact mem_rg F i, mem_insert_self _ _⟩
    · obtain ⟨a, as, aS⟩ := hit s hs e
      exact ⟨a, as, mem_insert_of_mem (mem_erase.2 ⟨fun e => n (e ▸ as), aS⟩)⟩
  refine ⟨?_, fun t ht ut one => ⟨⟨ht, S', ind', fun s hs st => hit' s hs fun us => st (SevenChoices.unique one hs ht us ut)⟩, fun ex => ?_⟩⟩
  · by_contra z
    have z : mul (orthGraph x) (u i) = 0 := by omega
    refine no_ks ks (c := S') (fun a ha b hb => adj' a ha b hb) fun s hs => hit' s hs fun us => ?_
    have : 0 < mul (orthGraph x) (u i) := card_pos.2 ⟨s, by simp only [mem_filter]; exact ⟨hs, us⟩⟩
    omega
  · obtain ⟨G, v, e, g, -⟩ := exc_data ex
    rw [← e] at ut
    obtain ⟨j, -, hj⟩ := mem_image.1 ut
    by_cases n : rg F = rg G
    · rw [← n] at ut; obtain ⟨k, -, hk⟩ := mem_image.1 ut; exact out k (by rw [hk]; exact inS i)
    · refine no_contact Z ks n30 h g n i j ?_
      rw [hj]; exact (h.nbr i _).2 (Or.inl rfl)
end ManyMisses
