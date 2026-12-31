import EightPairs.Statement

/-!
# The steps of sections 1 to 3 of the text, for every case

What the loops of the program rely on, for graphs alone.  Together with `exists_inOrder` and `built_core` they show that no case is
skipped: each test that the program makes on the way holds in every `Case`.
-/

open OneCut

namespace EightPairs

variable {n : ℕ} {R : SimpleGraph (Fin n)} {G : SimpleGraph (Fin 16)} {mu : Fin 16 → Fin 16} {h : Fin 16 → Fin n}

/-- **Section 1: at most six independent vertices outside.**  (Any set of labels, so also any set of the first labels: the first generator may
drop a graph as soon as it has seven.) -/
theorem Case.independent (D : Case R G mu h) (t : Finset (Fin 16)) (ht : ∀ v ∈ t, ∀ w ∈ t, ¬G.Adj v w) : t.card ≤ 6 := by
  by_contra hlt
  obtain ⟨t', h1, h7⟩ := Finset.exists_subset_card_eq (show 7 ≤ t.card by omega)
  have ht : ∀ v ∈ t', ∀ w ∈ t', ¬G.Adj v w := fun v hv w hw => ht v (h1 hv) w (h1 hw)
  have inj : Function.Injective mu := fun a b e => by rw [← D.inv a, e, D.inv]
  have dis : Disjoint t' (t'.image mu) := Finset.disjoint_left.2 fun v hv hv' => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv'
    exact ht w hw _ hv (D.adj w)
  have c2 : (t' ∪ t'.image mu)ᶜ.card = 2 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ inj, h7, Fintype.card_fin]
  have mem : ∀ v, v ∈ (t' ∪ t'.image mu)ᶜ ↔ v ∉ t' ∧ mu v ∉ t' := fun v => by
    rw [Finset.mem_compl, Finset.mem_union, not_or, and_congr_right_iff]
    refine fun _ => not_congr ⟨fun h => ?_, fun h => Finset.mem_image.2 ⟨_, h, D.inv v⟩⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
    rwa [D.inv]
  obtain ⟨v₀, h₀⟩ := Finset.card_pos.1 (show 0 < (t' ∪ t'.image mu)ᶜ.card by omega)
  have two : {v₀, mu v₀} = (t' ∪ t'.image mu)ᶜ := Finset.eq_of_subset_of_card_le (by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact h₀
    · rw [Finset.mem_singleton.1 hz, mem, D.inv]; exact ((mem v₀).1 h₀).symm) (by rw [c2, Finset.card_pair (D.adj v₀).ne])
  obtain ⟨c, hc, h2⟩ := D.one (h v₀)
  refine D.blocked c hc v₀ v₀ h2 h2 ⟨t', fun v hv w hw => ht v hv w hw, fun v h3 _ => ?_⟩
  by_contra hcon
  have : v ∈ ({v₀, mu v₀} : Finset (Fin 16)) := two ▸ (mem v).2 (not_or.1 hcon)
  rcases Finset.mem_insert.1 this with rfl | h4
  · exact h3 rfl
  · exact h3 (by rw [Finset.mem_singleton.1 h4, D.normal])

/-- **Contacts** (section 2): if rays of two pairs are joined, the normals are different and not joined. -/
theorem Case.contact (D : Case R G mu h) {v w : Fin 16} (a : G.Adj v w) (hw : w ≠ mu v) : h v ≠ h w ∧ ¬R.Adj (h v) (h w) := by
  constructor
  · intro e
    exact D.square (.inr v) (.inr w) (.inl (h v)) (.inr (mu v)) (by simp) (fun e => hw (Sum.inr_injective e)) a (show h w = h v from e.symm)
      (show h (mu v) = h v from D.normal v) (D.adj v).symm
  · exact fun o => D.square (.inr v) (.inl (h v)) (.inl (h w)) (.inr w) (by simp) (by simp) (show h v = h v from rfl) o
      (show h w = h w from rfl) a.symm

/-- **Equal normals** (section 2): two rays of different pairs with a common neighbour have different normals. -/
theorem Case.shared (D : Case R G mu h) {v w z : Fin 16} (hvw : v ≠ w) (a : G.Adj v z) (b : G.Adj w z) : h v ≠ h w := fun e =>
  D.square (.inr v) (.inr z) (.inr w) (.inl (h v)) (fun e => hvw (Sum.inr_injective e)) (by simp) a b.symm (show h w = h v from e.symm)
    (show h v = h v from rfl)

/-- **A whole class omitted** (section 2): the pairs whose normal is not `h v` have no independent representatives. -/
theorem Case.class_omitted (D : Case R G mu h) (v : Fin 16) : ¬Served G mu h (h v) (h v) := by
  obtain ⟨c, hc, h1⟩ := D.one (h v)
  exact D.blocked c hc v v h1 h1

/-! ### Records -/

variable {N : Type} {Q : SimpleGraph N}

/-- The **record** of a ray (section 3): for a ray of the core the colourings of the core in which it is 1; for another ray the colourings of
the core that are 0 on its neighbours. -/
def Record (Q : SimpleGraph N) (a : N) : Set (Set {a // InTriangle Q a}) :=
  {c | Colours (core Q) c ∧ (∀ ha : InTriangle Q a, ⟨a, ha⟩ ∈ c) ∧ (¬InTriangle Q a → ∀ b ∈ c, ¬Q.Adj a b.1)}

/-- A colouring of all rays restricts to one of the core. -/
theorem Colours.restrict {c : Set N} (hc : Colours Q c) : Colours (core Q) (Subtype.val ⁻¹' c) :=
  ⟨fun _ ha _ hb => hc.indep _ ha _ hb, fun _ _ _ => hc.hits _ _ _⟩

/-- **Records decide** which two rays that are not joined can both be 1 (`a = b` allowed: which ray can be 1). -/
theorem both_one_iff {a b : N} (hab : ¬Q.Adj a b) : (∃ c, Colours Q c ∧ a ∈ c ∧ b ∈ c) ↔ (Record Q a ∩ Record Q b).Nonempty := by
  constructor
  · rintro ⟨c, hc, ha, hb⟩
    exact ⟨Subtype.val ⁻¹' c, ⟨hc.restrict, fun _ => ha, fun _ d hd => hc.indep a ha _ hd⟩, ⟨hc.restrict, fun _ => hb, fun _ d hd => hc.indep b hb _ hd⟩⟩
  · rintro ⟨c, ⟨hc, a1, a2⟩, -, b1, b2⟩
    refine ⟨{v | (∃ hv : InTriangle Q v, ⟨v, hv⟩ ∈ c) ∨ (¬InTriangle Q v ∧ (v = a ∨ v = b))}, ⟨?_, fun p q r h1 h2 h3 => ?_⟩, ?_, ?_⟩
    · have key : ∀ v, ¬InTriangle Q v → v = a ∨ v = b → ∀ d ∈ c, ¬Q.Adj v d.1 := by
        rintro v hv (rfl | rfl)
        exacts [a2 hv, b2 hv]
      rintro v (⟨hv, h1⟩ | ⟨hv, h1⟩) w (⟨hw, h2⟩ | ⟨hw, h2⟩) o
      · exact hc.indep _ h1 _ h2 o
      · exact key w hw h2 _ h1 o.symm
      · exact key v hv h1 _ h2 o
      · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        exacts [Q.loopless.irrefl _ o, hab o, hab o.symm, Q.loopless.irrefl _ o]
    · have t1 : InTriangle Q p := ⟨q, r, h1, h2, h3⟩
      have t2 : InTriangle Q q := ⟨p, r, h1.symm, h3, h2⟩
      have t3 : InTriangle Q r := ⟨p, q, h2.symm, h3.symm, h1⟩
      rcases hc.hits ⟨p, t1⟩ ⟨q, t2⟩ ⟨r, t3⟩ h1 h2 h3 with h | h | h
      exacts [Or.inl (Or.inl ⟨_, h⟩), Or.inr (Or.inl (Or.inl ⟨_, h⟩)), Or.inr (Or.inr (Or.inl ⟨_, h⟩))]
    · by_cases ha : InTriangle Q a
      exacts [Or.inl ⟨ha, a1 ha⟩, Or.inr ⟨ha, Or.inl rfl⟩]
    · by_cases hb : InTriangle Q b
      exacts [Or.inl ⟨hb, b1 hb⟩, Or.inr ⟨hb, Or.inr rfl⟩]

/-- **No record is empty** (section 3). -/
theorem Case.record_nonempty (D : Case R G mu h) (a : Fin n) : (Record R a).Nonempty := by
  obtain ⟨c, hc, h1⟩ := D.one a
  obtain ⟨d, hd, -⟩ := (both_one_iff (R.loopless.irrefl a)).1 ⟨c, hc, h1, h1⟩
  exact ⟨d, hd⟩

/-- **The edges of `L = C minus A`** (section 3): if two pairs are joined, and the pairs with other normals than theirs do have independent
representatives, then the two normals are not joined and their records are disjoint. -/
theorem Case.disjoint_records (D : Case R G mu h) {v w : Fin 16} (a : G.Adj v w) (hw : w ≠ mu v) (hs : Served G mu h (h v) (h w)) :
    ¬R.Adj (h v) (h w) ∧ Disjoint (Record R (h v)) (Record R (h w)) := by
  have hn := (D.contact a hw).2
  refine ⟨hn, Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 fun hi => ?_)⟩
  obtain ⟨c, hc, h1, h2⟩ := (both_one_iff hn).2 hi
  exact D.blocked c hc v w h1 h2 hs

/-- **Forced right angles** (sections 3 and 4): normals that are not allowed to be both 1 but have a common record are joined. -/
theorem Case.forced_adj (D : Case R G mu h) {v w : Fin 16} (hs : Served G mu h (h v) (h w))
    (hi : (Record R (h v) ∩ Record R (h w)).Nonempty) : R.Adj (h v) (h w) := by
  by_contra hn
  obtain ⟨c, hc, h1, h2⟩ := (both_one_iff hn).2 hi
  exact D.blocked c hc v w h1 h2 hs

/-- **The neighbours of a ray outside the core** (section 3): two of them are not joined and have no common neighbour in the core, so
their distance is at least three. -/
theorem outside_links (sq : NoSquare Q) {a b d : N} (ha : ¬InTriangle Q a) (h1 : Q.Adj a b) (h2 : Q.Adj a d) (hbd : b ≠ d) :
    ¬Q.Adj b d ∧ ∀ e, InTriangle Q e → Q.Adj b e → ¬Q.Adj e d := by
  refine ⟨fun h => ha ⟨b, d, h1, h2, h⟩, fun e he h3 h4 => ?_⟩
  exact sq a b e d (fun h => ha (h ▸ he)) hbd h1 h3 h4 h2.symm

/-- The graph `R` of a case has no ring of four, and every ray outside its core is the normal of a pair. -/
theorem Case.known_part (D : Case R G mu h) : NoSquare R ∧ ∀ a, ¬InTriangle R a → ∃ v, h v = a :=
  ⟨fun a b c d h1 h2 h3 h4 h5 h6 => D.square (.inl a) (.inl b) (.inl c) (.inl d) (fun e => h1 (Sum.inl_injective e))
    (fun e => h2 (Sum.inl_injective e)) h3 h4 h5 h6, fun a ha => (D.terminal a).resolve_left ha⟩

end EightPairs
