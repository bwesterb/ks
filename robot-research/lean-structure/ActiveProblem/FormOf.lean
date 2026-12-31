import ActiveProblem.Reduction

/-!
# Every system gives a form (056ba section 1, 056bd section 1): `Names.form`, and the number of slots

For ANY names of the rays of the nine bases there is a minimal set `F` of retained pairs, and it satisfies all conditions of `Form`.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate HeightSupports
open QuadrantSwitches (ks_cannotBeZero)

set_option linter.unusedSectionVars false

namespace ActiveProblem
namespace Names

variable {V : Type} [Fintype V] {x : V → E} {o : V} {L : Type} [Fintype L] {B : Finset (Finset L)} {ι : L → V}

local notation "𝔾" => orthGraph x

/-- The nine bases that miss `X`. -/
lemma away_card (S : Setting x o) : (away 𝔾 o).card = 9 := by
  have h := Finset.card_filter_add_card_filter_not (s := TwoThreefold.bases 𝔾) fun t => o ∈ t
  have a : ((TwoThreefold.bases 𝔾).filter fun t => o ∈ t).card = 3 := S.three
  have b : (away 𝔾 o).card = ((TwoThreefold.bases 𝔾).filter fun t => ¬o ∈ t).card := by unfold away; rfl
  have := S.twelve
  omega

/-- The squared cosines of the rays. -/
lemma heights {P : Finset L} {F : SimpleGraph L} {y : Option L → E}
    (R : Realises (retained B P F) {a | ¬(retained B P F).Adj none a} (lift B) y (y none)) : ∃ d, Heights B P F d :=
  ⟨fun t => ThreeSquares.cosSq (y t.1) (y t.2), solution_of _ R.rays.ne_zero R.pairs,
    fun p q h => (cosSq_eq_zero (R.rays.ne_zero p) (R.rays.ne_zero q)).2 (R.pairs p q h), fun _ _ => cosSq_symm _ _, fun v => support_interval R v⟩

section
variable (S : Setting x o) (N : Names x o B ι)
include S N

lemma B_card : B.card = 9 := by
  rw [← away_card S]
  refine Finset.card_bij (fun s _ => s.image ι) (fun s hs => N.base hs) (fun s _ s' _ e => Finset.image_injective N.inj e) fun t ht => ?_
  obtain ⟨s, h1, h2⟩ := (N.bases t).1 ht
  exact ⟨s, h1, h2⟩

lemma triple_card {s : Finset L} (hs : s ∈ B) : s.card = 3 := by
  rw [← Finset.card_image_of_injective s N.inj]; exact (mem_bases.1 (mem_away.1 (N.base hs)).1).2

/-- **The form.** -/
theorem form : ∃ F : SimpleGraph L, F ≤ extras x o ι ∧ Form B (slots x o ι) F := by
  obtain ⟨F, hF, h1, h2⟩ := exists_minimal (unc S N)
  refine ⟨F, hF, ?_⟩
  have hx := (⟨S.ks.ne_zero, S.ks.not_parallel⟩ : Cutting.IsRays x)
  have R := N.realises hF hx
  have sq := noSquare S.ks
  have apart : ∀ {a b : L}, a ∈ slots x o ι → b ∈ slots x o ι → ¬(𝔾).Adj (ι a) (ι b) := fun {a b} ha hb =>
    S.apart _ _ (mem_slots.1 ha) (mem_slots.1 hb) (by rw [← N.times_eq]; exact N.times_pos a) (by rw [← N.times_eq]; exact N.times_pos b)
  have pairs : ∀ {p q : Option L}, (retained B (slots x o ι) F).Adj p q → (𝔾).Adj (p.elim o ι) (q.elim o ι) := by
    rintro (_ | a) (_ | b) h
    · exact h.elim
    · exact (mem_slots (a := b)).1 h
    · exact ((mem_slots (a := a)).1 h).symm
    · exact h.elim (fun h => (N.mates_adj h).1) fun h => (hF h).1.1
  have inj : Function.Injective fun p : Option L => p.elim o ι := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd h.symm (N.ne_pole b)
    · exact absurd h (N.ne_pole a)
    · exact congrArg some (N.inj h)
  have nadj : ∀ {a}, a ∉ slots x o ι → ¬(𝔾).Adj o (ι a) := fun h h' => h (mem_slots.2 h')
  have sel : ∀ {a}, a ∉ slots x o ι → some a ∈ {a | ¬(retained B (slots x o ι) F).Adj none a} := fun h => h
  have nine : (lift B).card = 9 := by unfold lift; rw [Finset.card_map]; exact B_card S N
  have lm : ∀ {t}, t ∈ B → t.map Function.Embedding.some ∈ lift B := fun ht => Finset.mem_map_of_mem _ ht
  -- a set that meets everything without a retained pair is impossible
  have no : ¬∃ c, Indep (retained B (slots x o ι) F) {a | ¬(retained B (slots x o ι) F).Adj none a} c ∧ Meets (lift B) c := by
    rintro ⟨c, ⟨c1, c2⟩, c3⟩
    obtain ⟨a, ha, b, hb, h⟩ := h1 {a | some a ∈ c} ⟨fun a ha => c1 ha, fun t ht => by
      obtain ⟨q, q1, q2⟩ := c3 _ (lm ht)
      obtain ⟨a, a1, rfl⟩ := Finset.mem_map.1 q1
      refine ⟨a, ⟨a1, q2⟩, fun b hb => ?_⟩
      by_contra n
      exact c2 _ hb.2 _ q2 (Or.inl ⟨n, t, ht, hb.1, a1⟩)⟩
    exact c2 _ ha _ hb (Or.inr h)
  -- "omit one base and restore the ray"
  have need : ∀ a, a ∉ slots x o ι → ∀ A ∈ B, a ∈ A → (∀ t ∈ B, a ∈ t → t ≠ A → ∀ u ∈ t, u ≠ a → times B u = 1) → ∃ b, F.Adj a b := by
    intro a ha A hA haA h
    obtain ⟨u, -, h3, h4⟩ := needs_edge R nine.le no (sel ha) (lm hA) (Finset.mem_map_of_mem _ haA) (by
      rintro t0 ht0 hat hne u hut hua
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 ht0
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hut
      obtain ⟨a', ha', e⟩ := Finset.mem_map.1 hat
      obtain rfl : a' = a := Option.some_injective _ e
      right
      rintro s0 hs0 hus
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hs0
      obtain ⟨u', hu', e'⟩ := Finset.mem_map.1 hus
      obtain rfl : u' = u := Option.some_injective _ e'
      have := h t ht ha' (fun e => hne (by subst e; rfl)) u' hu fun e => hua (by subst e; rfl)
      have := Finset.card_le_one.1 this.le s (Finset.mem_filter.2 ⟨hs, hu'⟩) t (Finset.mem_filter.2 ⟨ht, hu⟩)
      rw [this])
    rcases u with _ | b
    · exact absurd h3 ha
    · rcases h3 with ⟨n, t, ht, t1, t2⟩ | h3
      · exact absurd (Finset.mem_map_of_mem _ t2) (h4 _ (lm ht) (Finset.mem_map_of_mem _ t1))
      · exact ⟨b, h3⟩
  exact {
    ends := fun a b h => ⟨fun h3 => (hF h).2.1 (mem_slots.1 h3), fun h3 => (hF h).2.2 (mem_slots.1 h3), fun m => (hF h).1.2 (N.mates_adj m).2⟩
    slots := fun p hp => slot_once S N hp
    triangle := by
      have main : ∀ a b c : L, (retained B (slots x o ι) F).Adj (some a) (some b) → (retained B (slots x o ι) F).Adj (some a) (some c) →
          (retained B (slots x o ι) F).Adj (some b) (some c) → ({some a, some b, some c} : Finset (Option L)) ∈ lift B := fun a b c h3 h4 h5 => by
        have t := triangle (pairs h3) (pairs h4) (pairs h5)
        simp only [Option.elim] at t
        obtain ⟨s, hs, e⟩ := (N.bases _).1 (mem_away.2 ⟨t, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(N.ne_pole a).symm, (N.ne_pole b).symm, (N.ne_pole c).symm⟩⟩)
        have : s = {a, b, c} := Finset.image_injective N.inj (by rw [e]; simp [Finset.image_insert])
        subst this
        have := lm hs
        simpa [Finset.map_insert] using this
      rintro (_ | a) (_ | b) (_ | c) h3 h4 h5
      · exact h3.elim
      · exact h3.elim
      · exact h4.elim
      · exact absurd (pairs h5) (apart h3 h4)
      · exact h5.elim
      · exact absurd (pairs h4) (apart h3 h5)
      · exact absurd (pairs h3) (apart h4 h5)
      · exact main a b c h3 h4 h5
    square := fun a b c d h3 h4 h5 h6 h7 h8 => sq _ _ _ _ (inj.ne h3) (inj.ne h4) (pairs h5) (pairs h6) (pairs h7) (pairs h8)
    blocked := h1
    minimal := h2
    eight := fun T hT h8 => by
      obtain ⟨c, ⟨c1, c2⟩, c3⟩ := can_meet R (G := lift T) (Finset.map_subset_map.2 hT) (by unfold lift; rwa [Finset.card_map])
      refine ⟨{a | some a ∈ c}, fun a ha => c1 ha, fun a ha b hb => ?_, fun t ht => ?_⟩
      · have := c2 _ ha _ hb
        exact not_or.1 this
      · obtain ⟨q, q1, q2⟩ := c3 _ (Finset.mem_map_of_mem _ ht)
        obtain ⟨a, a1, rfl⟩ := Finset.mem_map.1 q1
        exact ⟨a, a1, q2⟩
    private_needs := fun a ha h3 => by
      obtain ⟨A, hA, h4⟩ := N.cover a
      exact need a ha A hA h4 fun t ht h5 n => absurd (Finset.card_le_one.1 h3.le t (Finset.mem_filter.2 ⟨ht, h5⟩) A (Finset.mem_filter.2 ⟨hA, h4⟩)) n
    ordinary_needs := fun a h3 t ht h4 h5 => by
      obtain ⟨p, q, n, e⟩ := Finset.card_eq_two.1 h3
      have mem : ∀ s, s ∈ B ∧ a ∈ s ↔ s = p ∨ s = q := fun s => by rw [← Finset.mem_filter (p := fun s => a ∈ s), e]; simp
      obtain ⟨A, hA, h6, h7⟩ : ∃ A ∈ B, a ∈ A ∧ ∀ s ∈ B, a ∈ s → s ≠ A → s = t := by
        rcases (mem t).1 ⟨ht, h4⟩ with rfl | rfl
        · have := (mem q).2 (Or.inr rfl)
          exact ⟨q, this.1, this.2, fun s h h' n => ((mem s).1 ⟨h, h'⟩).resolve_right n⟩
        · have := (mem p).2 (Or.inl rfl)
          exact ⟨p, this.1, this.2, fun s h h' n => ((mem s).1 ⟨h, h'⟩).resolve_left n⟩
      refine need a (fun h => ?_) A hA h6 fun s hs h8 h9 => h7 s hs h8 h9 ▸ h5
      have := slot_once S N h; omega
    load_one := fun a ha => by
      have b := reduced_twelve S.ks S.twelve S.three (F.map ι) (v := ι a) (fun u v h => by
        obtain ⟨-, u, v, h', rfl, rfl⟩ := (SimpleGraph.map_adj' _ _ _ _).1 h
        exact ⟨(hF h').1.1, ⟨N.ne_pole u, (hF h').2.1⟩, N.ne_pole v, (hF h').2.2⟩) (act_symm (N.act ha))
      rw [times_mul S N (nadj ha), count_eq S N hF (nadj ha)]
      refine b.trans (Nat.add_le_add_left ?_ _)
      unfold eps
      split_ifs with h3 h4 <;> try norm_num
      apply h4
      obtain ⟨y, ⟨m1, t, ht, m2, m3⟩, h5⟩ := h3
      have ot : o ∉ t := fun h => nadj ha ((mem_bases.1 ht).1 _ h _ m2 (N.ne_pole a).symm)
      obtain ⟨s, hs, rfl⟩ := (N.bases t).1 (mem_away.2 ⟨ht, ot⟩)
      obtain ⟨p, p1, rfl⟩ := Finset.mem_image.1 m3
      exact ⟨p, mem_slots.2 h5, fun e => m1.ne (congrArg ι e), s, hs, N.mem_image.1 m2, p1⟩
    load_two := fun a b h => by
      have h3 := pair_load_bound S.ks (hF h).1.1 (hF h).1.2
      rw [S.twelve] at h3
      rw [count_eq S N hF (hF h).2.1, count_eq S N hF (hF h).2.2]
      have := @loadF_le V _ 𝔾 o (F.map ι) (ι a)
      have := @loadF_le V _ 𝔾 o (F.map ι) (ι b)
      omega
    load_pair := fun t ht h h3 v h4 w h5 hp n1 n2 n3 h6 => by
      have nv : v ∉ slots x o ι := fun h7 => apart h7 hp (N.mates_adj ⟨n1, t, ht, h4, h3⟩).1
      have nw : w ∉ slots x o ι := fun h7 => apart h7 hp (N.mates_adj ⟨n2, t, ht, h5, h3⟩).1
      have hB : ({ι v, ι h, ι w} : Finset V) ∈ TwoThreefold.bases 𝔾 := triangle (N.mates_adj ⟨n1, t, ht, h4, h3⟩).1 (N.mates_adj ⟨n3, t, ht, h4, h5⟩).1
        (N.mates_adj ⟨n2.symm, t, ht, h3, h5⟩).1
      rw [times_mul S N (nadj nv), count_eq S N hF (nadj nv)] at h6
      rw [times_mul S N (nadj nv), count_eq S N hF (nadj nw)]
      exact ActiveProblem.load_pair S (F.map ι) hB (mem_slots.1 hp) (N.act nv) (by rw [← N.times_eq]; exact slot_once S N hp) h6
    numbers := heights R }

/-- **The number `b` of slots is `k(X)`.** -/
theorem card_slots : (slots x o ι).card = load 𝔾 o := by
  rw [← slots_eq_load (ks_rays' S)]
  refine Finset.card_bij (fun p _ => (Classical.choose (N.cover p)).image ι) (fun p hp => ?_) (fun p hp q hq e => ?_) fun t ht => ?_
  · obtain ⟨h1, h2⟩ := Classical.choose_spec (N.cover p)
    exact Finset.mem_filter.2 ⟨N.base h1, ι p, N.mem_image.2 h2, mem_slots.1 hp⟩
  · by_contra n
    obtain ⟨h1, h2⟩ := Classical.choose_spec (N.cover p)
    obtain ⟨-, h4⟩ := Classical.choose_spec (N.cover q)
    have h5 := N.mem_image.2 h4
    rw [← e] at h5
    refine S.apart _ _ (mem_slots.1 hp) (mem_slots.1 hq) (by rw [← N.times_eq]; exact N.times_pos p) (by rw [← N.times_eq]; exact N.times_pos q)
      (N.mates_adj ⟨n, _, h1, h2, N.mem_image.1 h5⟩).1
  · obtain ⟨h1, u, h2, h3⟩ := Finset.mem_filter.1 ht
    obtain ⟨s, hs, rfl⟩ := (N.bases t).1 h1
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h2
    have hs' := mem_slots.2 h3
    refine ⟨p, hs', ?_⟩
    obtain ⟨h4, h5⟩ := Classical.choose_spec (N.cover p)
    have := Finset.card_le_one.1 (slot_once S N hs').le _ (Finset.mem_filter.2 ⟨h4, h5⟩) s (Finset.mem_filter.2 ⟨hs, hp⟩)
    rw [this]
where
  ks_rays' (S : Setting x o) : BowTies.IsRays x := ⟨S.ks.ne_zero, S.ks.not_parallel⟩

end
end Names
end ActiveProblem
