import OneLowPair.Statement
import ActivePairs.Twelve
import RuleB.Rule

/-!
# What one base sees (math-model 056ab, section 1)

* `away_two`, `away_three`: Rule B with side rays; `away_sub`: the untouched bases of a pair context miss `o`;
* `gap_away`, `gap_loss`: untouched bases and losses are missing active contacts, `D(F) ≥ G(F) + l(F)`;
* `mate_extra`: an ordinary mate of `o` whose other mates are private has an extra neighbour (from ray-criticality);
* `leaf`: the leaf argument.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate ActivePairs
open BowTies (IsRays)

namespace OneLowPair

variable {V : Type} [Fintype V] {x : V → E} {o u v s h z : V} {F t : Finset V}

local notation "G" => orthGraph x

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

lemma adj_in (ht : t ∈ bases G) (hu : u ∈ t) (hv : v ∈ t) (n : u ≠ v) : (G).Adj u v := (mem_bases.1 ht).1 u hu v hv n

/-- `u ∉ t`, joined to an active ray outside... : a base through an active ray misses `o`. -/
lemma act_off (a : Act G o u) (ht : t ∈ bases G) (hu : u ∈ t) : t ∈ off x o :=
  mem_off.2 ⟨ht, fun ho => a.2 (adj_in ht ho hu a.1.symm)⟩

/-- A base that misses `o` has at most one ray at a right angle to `o`. -/
lemma one_foot (hx : IsRays x) (ht : t ∈ off x o) (hu : u ∈ t) (hv : v ∈ t) (ou : (G).Adj o u) (ov : (G).Adj o v) : u = v := by
  by_contra n
  exact (mem_off.1 ht).2 (close (sq hx) (mem_off.1 ht).1 hu hv n ou ov)

lemma act_of_foot (hx : IsRays x) (ht : t ∈ off x o) (hh : h ∈ t) (oh : (G).Adj o h) (hu : u ∈ t) (n : u ≠ h) : Act G o u :=
  ⟨fun e => (mem_off.1 ht).2 (e ▸ hu), fun a => n (one_foot hx ht hu hh a oh)⟩

lemma mem_pairs (hx : IsRays x) : F ∈ pairs x o (off x o) ↔ F ∈ off x o ∧ ∃ h ∈ F, (G).Adj o h := by
  unfold pairs
  rw [Finset.mem_filter]
  exact and_congr_right' ⟨fun ⟨a, h1, h2⟩ => ⟨a, h1, (adj_iff hx).2 h2⟩, fun ⟨a, h1, h2⟩ => ⟨a, h1, h2.2⟩⟩

lemma mem_away : t ∈ away x F ↔ t ∈ bases G ∧ Disjoint F t ∧ ∀ a ∈ F, ∀ b ∈ t, ¬(G).Adj a b := by simp [away]

lemma mem_loss : t ∈ loss x o F ↔ t ∈ off x o ∧ ∃ h ∈ F, (G).Adj o h ∧ ∃ z ∈ t, Extra G h z := by simp [loss]

lemma mem_outer : s ∈ outer x F u ↔ (G).Adj u s ∧ s ∉ F ∧ ¬(Together G u s ∧ mul G s = 1) := by simp [outer]

lemma extra_disjoint (hx : IsRays x) (hF : F ∈ bases G) (ht : t ∈ bases G) (hu : u ∈ F) (hz : z ∈ t) (e : Extra G u z) : Disjoint F t := by
  rw [Finset.disjoint_left]
  intro g g1 g2
  by_cases gu : g = u
  · exact e.2 ⟨t, ht, gu ▸ g2, hz⟩
  by_cases gz : g = z
  · exact e.2 ⟨F, hF, hu, gz ▸ g1⟩
  exact e.2 ⟨F, hF, hu, close (sq hx) hF g1 hu gu (adj_in ht hz g2 (Ne.symm gz)) e.1.symm⟩

/-! ### Rule B -/

lemma away_eq {p q r : V} : TriangleRules.away G p q r ⊆ away x {p, q, r} := by
  intro t ht
  simp only [TriangleRules.away, Finset.mem_filter] at ht
  obtain ⟨h1, h2⟩ := ht
  refine mem_away.2 ⟨by unfold bases; convert h1, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro g g1 g2
    simp only [Finset.mem_insert, Finset.mem_singleton] at g1
    obtain ⟨a, b, c, -⟩ := h2 g g2
    tauto
  · intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    obtain ⟨-, -, -, a1, a2, a3⟩ := h2 b hb
    rcases ha with rfl | rfl | rfl <;> assumption

lemma side_outer (hx : IsRays x) {p q r : V} : side G p q r ⊆ (outer x {p, q, r} p : Set V) := by
  rintro s ⟨a, t, ht, st, pt, h⟩
  refine Finset.mem_coe.2 (mem_outer.2 ⟨a, ?_, ?_⟩)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨a.ne', (h s st).1, (h s st).2.1⟩
  · rintro ⟨⟨t', h1, h2, h3⟩, m⟩
    have := Finset.card_le_one.1 (show (Finset.filter (fun t => s ∈ t) (bases G)).card ≤ 1 from m.le) t
      (Finset.mem_filter.2 ⟨SimpleGraph.mem_cliqueFinset_iff.2 ht, st⟩) t' (Finset.mem_filter.2 ⟨h1, h3⟩)
    exact pt (this ▸ h2)

/-- **Rule B**: at most one side ray at `u ∈ F`: at least two bases are untouched by `F`; at most one also at another ray of `F`: at least
three. -/
theorem rule_B (h : IsKS x) (hF : F ∈ bases G) (hu : u ∈ F) (cu : (outer x F u).card ≤ 1) :
    2 ≤ (away x F).card ∧ ∀ v ∈ F, v ≠ u → (outer x F v).card ≤ 1 → 3 ≤ (away x F).card := by
  have hx := rays_of h
  have R : ∀ p q r, (G).Adj p q → (G).Adj p r → (G).Adj q r → _ :=
    ruleBCount G x h.embedding (fun a b hab h => ⟨hab.symm, h⟩) (by rw [← bases_clique]; exact unc h)
  have sub : ∀ {p q r}, (outer x {p, q, r} p).card ≤ 1 → (side G p q r).Subsingleton := fun c =>
    Set.Subsingleton.anti (Finset.card_le_one_iff_subsingleton.1 c) (side_outer hx)
  constructor
  · obtain ⟨v, vF, vu, -⟩ := third hF u u
    obtain ⟨w, rfl, a1, a2, a3⟩ := mem_pair hF hu vF vu.symm
    exact ((R u v w a1 a2 a3).2.1 (sub cu)).trans (Finset.card_le_card away_eq)
  · intro v vF vu cv
    obtain ⟨w, rfl, a1, a2, a3⟩ := mem_pair hF hu vF vu.symm
    refine ((R u v w a1 a2 a3).2.2 (sub cu) (sub ?_)).trans (Finset.card_le_card away_eq)
    rwa [Finset.insert_comm]

/-! ### Missing contacts -/

/-- `F` and `t` are a pair of disjoint bases that miss `o`, without an active contact. -/
lemma gap_iff (hx : IsRays x) (hF : F ∈ off x o) (ht : t ∈ off x o) (n : F ≠ t) : ({F, t} : Finset (Finset V)) ∈ gaps x o ↔
    Disjoint F t ∧ ∀ a ∈ F, ∀ b ∈ t, Act G o a → Act G o b → ¬(G).Adj a b := by
  have con : ∀ {A B : Finset V} {a b : V}, A ∈ off x o → B ∈ off x o → NineRequired.Contact x o A B a b →
      a ∈ A ∧ b ∈ B ∧ Act G o a ∧ Act G o b ∧ (G).Adj a b := fun hA hB c =>
    ⟨c.memA, c.memB, (act_inner hx (ne_of_off hA c.memA)).1 c.actA, (act_inner hx (ne_of_off hB c.memB)).1 c.actB, (adj_iff hx).2 c.orth⟩
  unfold gaps
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨-, h1, h2⟩
    have d := h1 F (by simp) t (by simp) n
    exact ⟨d, fun a ha b hb aa ab e => h2 ⟨F, by simp, t, by simp, a, b, d, ha, hb, (act_inner hx aa.1).2 aa, (act_inner hx ab.1).2 ab, e.2⟩⟩
  · rintro ⟨d, h⟩
    refine ⟨⟨by simp [Finset.insert_subset_iff, hF, ht], Finset.card_pair n⟩, ?_, ?_⟩
    · intro A hA B hB ne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      exacts [absurd rfl ne, d, d.symm, absurd rfl ne]
    · rintro ⟨A, hA, B, hB, a, b, c⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact Finset.disjoint_left.1 c.disj c.memA c.memA
      · obtain ⟨c1, c2, c3, c4, c5⟩ := con hF ht c; exact h a c1 b c2 c3 c4 c5
      · obtain ⟨c1, c2, c3, c4, c5⟩ := con ht hF c; exact h b c2 a c1 c4 c3 c5.symm
      · exact Finset.disjoint_left.1 c.disj c.memA c.memA

/-- The bases untouched by a base with a neighbour of `o` miss `o`. -/
lemma away_sub (hF : ∃ h ∈ F, (G).Adj o h) (ht : t ∈ away x F) : t ∈ off x o := by
  obtain ⟨h, hh, oh⟩ := hF
  obtain ⟨h1, h2, h3⟩ := mem_away.1 ht
  exact mem_off.2 ⟨h1, fun ho => h3 h hh o ho oh.symm⟩

lemma ne_of_disj (hF : F ∈ bases G) (d : Disjoint F t) : F ≠ t := by
  rintro rfl
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 < F.card by rw [(mem_bases.1 hF).2]; norm_num)
  exact Finset.disjoint_left.1 d hc hc

lemma gap_away (hx : IsRays x) (hF : F ∈ pairs x o (off x o)) (ht : t ∈ away x F) :
    t ∈ off x o ∧ F ≠ t ∧ ({F, t} : Finset (Finset V)) ∈ gaps x o := by
  obtain ⟨Fo, h⟩ := (mem_pairs hx).1 hF
  have t1 := away_sub h ht
  obtain ⟨-, h2, h3⟩ := mem_away.1 ht
  have n := ne_of_disj (mem_off.1 Fo).1 h2
  exact ⟨t1, n, (gap_iff hx Fo t1 n).2 ⟨h2, fun a ha b hb _ _ => h3 a ha b hb⟩⟩

/-- **A loss is a missing active contact with a full context.** -/
lemma gap_loss (hx : IsRays x) (hF : F ∈ pairs x o (off x o)) (ht : t ∈ loss x o F) :
    t ∈ off x o ∧ F ≠ t ∧ ({F, t} : Finset (Finset V)) ∈ gaps x o ∧ t ∉ pairs x o (off x o) ∧ t ∉ away x F := by
  obtain ⟨Fo, -⟩ := (mem_pairs hx).1 hF
  obtain ⟨t1, h, hh, oh, z, zt, e⟩ := mem_loss.1 ht
  have d := extra_disjoint hx (mem_off.1 Fo).1 (mem_off.1 t1).1 hh zt e
  have n := ne_of_disj (mem_off.1 Fo).1 d
  refine ⟨t1, n, (gap_iff hx Fo t1 n).2 ⟨d, fun a ha b hb aa ab adj => ?_⟩, fun hp => ?_, fun q => (mem_away.1 q).2.2 h hh z zt e.1⟩
  · -- the contact between disjoint bases is unique
    have ah : a ≠ h := by rintro rfl; exact aa.2 oh
    by_cases bz : b = z
    · subst bz
      exact Finset.disjoint_left.1 d (close (sq hx) (mem_off.1 Fo).1 ha hh ah adj.symm e.1.symm) hb
    · exact sq hx a h z b (fun q => Finset.disjoint_left.1 d ha (q ▸ zt)) (fun q => Finset.disjoint_left.1 d hh (q ▸ hb))
        (adj_in (mem_off.1 Fo).1 ha hh ah) e.1 (adj_in (mem_off.1 t1).1 zt hb (Ne.symm bz)) adj.symm
  · obtain ⟨-, k, hk, ok⟩ := (mem_pairs hx).1 hp
    have zo : z ≠ o := fun q => (mem_off.1 t1).2 (q ▸ zt)
    have nz : ¬(G).Adj o z := fun q => e.2 ⟨_, triangle oh q e.1, by simp, by simp⟩
    have zk : z ≠ k := by rintro rfl; exact nz ok
    exact sq hx o h z k zo.symm (fun q => Finset.disjoint_left.1 d hh (q ▸ hk)) oh e.1 (adj_in (mem_off.1 t1).1 zt hk zk) ok.symm

/-! ### Ray-criticality -/

/-- **An ordinary mate `h` of `o` whose other mates are private has an extra neighbour.**  `{o, h, y}` and `F` are its two bases. -/
theorem mate_extra (hk : IsKS x) {y : V} (hy : Needed G y) (hB : {o, h, y} ∈ bases G) (y1 : mul G y = 1) (h2 : mul G h = 2)
    (hF : F ∈ bases G) (hh : h ∈ F) (oF : o ∉ F) (p : ∀ u ∈ F, u ≠ h → mul G u = 1) : ∃ z, Extra G h z := by
  by_contra hno
  push Not at hno
  obtain ⟨c, yc, c1, c2⟩ := hy
  obtain ⟨oh, oy, hyy⟩ := triad hB
  have uniq : ∀ {u} {s t : Finset V}, mul G u = 1 → s ∈ bases G → t ∈ bases G → u ∈ s → u ∈ t → s = t := fun {u s t} m hs ht us ut =>
    Finset.card_le_one.1 (show (Finset.filter (fun t => u ∈ t) (bases G)).card ≤ 1 from m.le) s (Finset.mem_filter.2 ⟨hs, us⟩) t
      (Finset.mem_filter.2 ⟨ht, ut⟩)
  have hit : ∀ t ∈ bases G, y ∉ t → ∃ v ∈ t, v ∈ c := fun t ht h => c2 t (by unfold bases at ht; convert ht) h
  -- the base `{o, h, y}` is missed
  have miss : ∀ v ∈ ({o, h, y} : Finset V), v ∉ c := by
    by_contra hc
    push Not at hc
    refine no_colouring hk (c := c) (fun v hv w hw => c1 v hv w hw) fun t ht => ?_
    by_cases yt : y ∈ t
    · rw [uniq y1 ht hB yt (by simp)]; exact hc
    · exact hit t ht yt
  have hmem : ∀ t ∈ bases G, h ∈ t → t = {o, h, y} ∨ t = F := by
    intro t ht m
    by_contra hc
    push Not at hc
    have : ({t, {o, h, y}, F} : Finset (Finset V)) ⊆ (bases G).filter fun t => h ∈ t := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      exacts [Finset.mem_filter.2 ⟨ht, m⟩, Finset.mem_filter.2 ⟨hB, by simp⟩, Finset.mem_filter.2 ⟨hF, hh⟩]
    have := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨_, _, _, hc.1, hc.2, fun e => oF (e ▸ by simp), rfl⟩] at this
    have : mul G h = ((bases G).filter fun t => h ∈ t).card := rfl
    omega
  refine no_colouring hk (c := insert h {v | v ∈ c ∧ v ∉ F}) ?_ fun t ht => ?_
  · have key : ∀ w, (G).Adj h w → ¬(w ∈ c ∧ w ∉ F) := by
      rintro w a ⟨w1, w2⟩
      have : Together G h w := by by_contra q; exact hno w ⟨a, q⟩
      obtain ⟨t, ht, m1, m2⟩ := this
      rcases hmem t ht m1 with rfl | rfl
      exacts [miss w m2 w1, w2 m2]
    rintro u (rfl | hu) w (rfl | hw) a
    exacts [a.ne rfl, key w a hw, key u a.symm hu, c1 u hu.1 w hw.1 a]
  · by_cases ht' : h ∈ t
    · exact ⟨h, ht', Or.inl rfl⟩
    have yt : y ∉ t := fun q => ht' (uniq y1 ht hB q (by simp) ▸ by simp)
    obtain ⟨v, v1, v2⟩ := hit t ht yt
    refine ⟨v, v1, Or.inr ⟨v2, fun vF => ?_⟩⟩
    exact ht' (uniq (p v vF (by rintro rfl; exact ht' v1)) ht hF v1 vF ▸ hh)

/-- **The leaf argument.**  Nine bases miss `o`; the active ray `s` is in exactly two bases, and in one of them, `A`, the other active rays are
private.  Then `s` has an active extra neighbour. -/
theorem leaf (hk : IsKS x) (h9 : (off x o).card ≤ 9) (as : Act G o s) (s2 : mul G s = 2) {A : Finset V} (hA : A ∈ bases G) (sA : s ∈ A)
    (p : ∀ u ∈ A, u ≠ s → Act G o u → mul G u = 1) : (activeExtra x o s).Nonempty := by
  have hx := rays_of hk
  by_contra hno
  have none : ∀ u, Act G o u → ¬Extra G u s := fun u au e => hno ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, au, e⟩⟩
  obtain ⟨X, Y, ne, e⟩ := Finset.card_eq_two.1 (show ((bases G).filter fun t => s ∈ t).card = 2 from s2)
  obtain ⟨B, BA, hB⟩ : ∃ B, B ≠ A ∧ (bases G).filter (fun t => s ∈ t) = {A, B} := by
    have : A ∈ ({X, Y} : Finset (Finset V)) := e ▸ Finset.mem_filter.2 ⟨hA, sA⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    exacts [⟨Y, ne.symm, e⟩, ⟨X, ne, by rw [e, Finset.pair_comm]⟩]
  have mB : ∀ t, t ∈ bases G ∧ s ∈ t ↔ t = A ∨ t = B := fun t => by
    rw [← Finset.mem_filter (p := fun t => s ∈ t), hB]; simp
  obtain ⟨b1, sB⟩ := (mB B).2 (Or.inr rfl)
  have oB := act_off as b1 sB
  obtain ⟨c, c1, oc, c3⟩ := NineRequired.exists_choice (cut hx) (v := o) (F := (off x o).erase B)
    (fun t ht => off_base t (Finset.mem_of_mem_erase ht)) (by rw [Finset.card_erase_of_mem oB]; omega)
  have ind : ∀ u ∈ c, ∀ w ∈ c, ¬(G).Adj u w := fun u hu w hw a => c1 u hu w hw a.1 a.2
  -- `B` is missed
  have miss : ∀ v ∈ B, v ∉ c := by
    by_contra hc
    push Not at hc
    refine no_colouring hk (c := c) ind fun t ht => ?_
    by_cases ot : o ∈ t
    · exact ⟨o, ot, oc⟩
    by_cases tB : t = B
    · rw [tB]; exact hc
    · exact c3 t (Finset.mem_erase.2 ⟨tB, mem_off.2 ⟨ht, ot⟩⟩)
  have actc : ∀ u ∈ c, u ≠ o → Act G o u := fun u hu n => ⟨n, ind o oc u hu⟩
  refine no_colouring hk (c := insert s {v | v ∈ c ∧ v ∉ A}) ?_ fun t ht => ?_
  · have key : ∀ w, (G).Adj s w → ¬(w ∈ c ∧ w ∉ A) := by
      rintro w a ⟨w1, w2⟩
      have aw := actc w w1 (by rintro rfl; exact as.2 a.symm)
      have : Together G w s := by by_contra q; exact none w aw ⟨a.symm, q⟩
      obtain ⟨t, ht, m1, m2⟩ := this
      rcases (mB t).1 ⟨ht, m2⟩ with rfl | rfl
      exacts [w2 m1, miss w m1 w1]
    rintro u (rfl | hu) w (rfl | hw) a
    exacts [a.ne rfl, key w a hw, key u a.symm hu, ind u hu.1 w hw.1 a]
  · by_cases st : s ∈ t
    · exact ⟨s, st, Or.inl rfl⟩
    have ntA : t ≠ A := by rintro rfl; exact st sA
    by_cases ot : o ∈ t
    · exact ⟨o, ot, Or.inr ⟨oc, fun oA => (mem_off.1 (act_off as hA sA)).2 oA⟩⟩
    have ntB : t ≠ B := by rintro rfl; exact st sB
    obtain ⟨v, v1, v2⟩ := c3 t (Finset.mem_erase.2 ⟨ntB, mem_off.2 ⟨ht, ot⟩⟩)
    refine ⟨v, v1, Or.inr ⟨v2, fun vA => ntA ?_⟩⟩
    have m := p v vA (by rintro rfl; exact st v1) (actc v v2 (by rintro rfl; exact ot v1))
    exact Finset.card_le_one.1 (show (Finset.filter (fun t => v ∈ t) (bases G)).card ≤ 1 from m.le) t (Finset.mem_filter.2 ⟨ht, v1⟩) A
      (Finset.mem_filter.2 ⟨hA, vA⟩)

end OneLowPair
