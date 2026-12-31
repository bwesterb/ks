import TenDetermine.Statement
import EightPairs.Steps

/-!
# The tests of the program, for every case

What the loops of `nine.py` / `eight.cpp` rely on, for graphs alone; the line numbers of `eight.cpp` are in CHECK.md.  Each test on which
the program drops a branch holds in every `Case`.  From `EightPairs.Steps`: `Record`, `both_one_iff`, `outside_links`, `Colours.restrict`.
-/

open OneCut EightPairs

namespace TenDetermine

variable {k n : ℕ} {R : SimpleGraph (Fin n)} {G : SimpleGraph (Fin (2 * k))} {mu : Fin (2 * k) → Fin (2 * k)} {h : Fin (2 * k) → Fin n}

/-! ### The outside graph -/

/-- More terminals selected: still successful. -/
theorem Represented.mono {N P : Type} {G : SimpleGraph P} {mu : P → P} {h : P → N} {c c' : Set N} (hc : ∀ v, h v ∈ c → h v ∈ c')
    (r : Represented G mu h c) : Represented G mu h c' :=
  r.imp fun _ hT => ⟨hT.1, fun v hv => hT.2 v fun hv' => hv (hc v hv')⟩

/-- **Section 1: fewer than `k - 1` independent vertices outside** (nine pairs: at most seven).  For any set of labels, so also for any set of the first
labels: the generator may drop a graph as soon as it has `k - 1`. -/
theorem Case.independent (D : Case k R G mu h) (t : Finset (Fin (2 * k))) (ht : ∀ v ∈ t, ∀ w ∈ t, ¬G.Adj v w) : t.card + 2 ≤ k := by
  by_contra hlt
  have inj : Function.Injective mu := fun a b e => by rw [← D.inv a, e, D.inv]
  have dis : Disjoint t (t.image mu) := Finset.disjoint_left.2 fun v hv hv' => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv'
    exact ht w hw _ hv (D.adj w)
  have c2 : (t ∪ t.image mu)ᶜ.card ≤ 2 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ inj, Fintype.card_fin]; omega
  have mem : ∀ v, v ∈ (t ∪ t.image mu)ᶜ ↔ v ∉ t ∧ mu v ∉ t := fun v => by
    rw [Finset.mem_compl, Finset.mem_union, not_or, and_congr_right_iff]
    refine fun _ => not_congr ⟨fun h => ?_, fun h => Finset.mem_image.2 ⟨_, h, D.inv v⟩⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
    rwa [D.inv]
  rcases (t ∪ t.image mu)ᶜ.eq_empty_or_nonempty with e | ⟨v₀, h₀⟩
  · -- every pair is hit: any colouring of `R` extends
    obtain ⟨c, hc⟩ : ∃ c, Colours R c := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨∅, fun a => a.elim0, fun a => a.elim0⟩
      · obtain ⟨c, hc, -⟩ := D.one ⟨0, hn⟩; exact ⟨c, hc⟩
    refine D.blocked c hc ⟨t, fun v hv w hw => ht v hv w hw, fun v _ => ?_⟩
    by_contra hcon
    have : v ∈ (t ∪ t.image mu)ᶜ := (mem v).2 (not_or.1 hcon)
    rw [e] at this; exact absurd this (Finset.notMem_empty v)
  have two : {v₀, mu v₀} = (t ∪ t.image mu)ᶜ := Finset.eq_of_subset_of_card_le (by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact h₀
    · rw [Finset.mem_singleton.1 hz, mem, D.inv]; exact ((mem v₀).1 h₀).symm) (by rw [Finset.card_pair (D.adj v₀).ne]; exact c2)
  obtain ⟨c, hc, h2⟩ := D.one (h v₀)
  refine D.blocked c hc ⟨t, fun v hv w hw => ht v hv w hw, fun v h3 => ?_⟩
  by_contra hcon
  have : v ∈ ({v₀, mu v₀} : Finset _) := two ▸ (mem v).2 (not_or.1 hcon)
  rcases Finset.mem_insert.1 this with rfl | h4
  · exact h3 h2
  · exact h3 (by rw [Finset.mem_singleton.1 h4, D.normal]; exact h2)

/-- **At least two neighbours outside** each (last step of the generator): the only other neighbour is the normal. -/
theorem Case.two_outside (D : Case k R G mu h) (v : Fin (2 * k)) : 2 ≤ {w | G.Adj v w}.ncard := by
  have h3 := D.degree (.inr v)
  have : {q | (joined R G h).Adj (.inr v) q} ⊆ insert (.inl (h v)) (Sum.inr '' {w | G.Adj v w}) := by
    rintro (a | w) hq
    · exact Or.inl (congrArg Sum.inl (show h v = a from hq).symm)
    · exact Or.inr ⟨w, hq, rfl⟩
  have := (Set.ncard_le_ncard this (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_image_of_injective _ Sum.inr_injective] at this
  omega

/-! ### The partition into classes with the same normal -/

/-- **Contacts**: if rays of two pairs are joined, the normals are different and not joined. -/
theorem Case.contact (D : Case k R G mu h) {v w : Fin (2 * k)} (a : G.Adj v w) (hw : w ≠ mu v) : h v ≠ h w ∧ ¬R.Adj (h v) (h w) := by
  constructor
  · intro e
    exact D.square (.inr v) (.inr w) (.inl (h v)) (.inr (mu v)) (by simp) (fun e => hw (Sum.inr_injective e)) a (show h w = h v from e.symm)
      (show h (mu v) = h v from D.normal v) (D.adj v).symm
  · exact fun o => D.square (.inr v) (.inl (h v)) (.inl (h w)) (.inr w) (by simp) (by simp) (show h v = h v from rfl) o
      (show h w = h w from rfl) a.symm

/-- **Equal normals**: two different outside rays with a common neighbour outside have different normals. -/
theorem Case.shared (D : Case k R G mu h) {v w z : Fin (2 * k)} (hvw : v ≠ w) (a : G.Adj v z) (b : G.Adj w z) : h v ≠ h w := fun e =>
  D.square (.inr v) (.inr z) (.inr w) (.inl (h v)) (fun e => hvw (Sum.inr_injective e)) (by simp) a b.symm (show h w = h v from e.symm)
    (show h v = h v from rfl)

/-- **No single terminal is successful.** -/
theorem Case.one_terminal (D : Case k R G mu h) (a : Fin n) : ¬Represented G mu h {a} := by
  obtain ⟨c, hc, h1⟩ := D.one a
  exact fun r => D.blocked c hc (r.mono fun v hv => by rw [Set.mem_singleton_iff.1 hv]; exact h1)

/-! ### Several terminals at once -/

/-- **Joint selection** (sections 2 and 4).  Rays `Q` of `R` such that no two outside the core are joined, and one colouring `c` of the core in the records
of all of them: some colouring of `R` has all rays of `Q` equal to 1.  (For two rays: `EightPairs.both_one_iff`.) -/
theorem all_one {N : Type} {Q : SimpleGraph N} {A : Set N} {c : Set {a // InTriangle Q a}} (hc : Colours (core Q) c) (hA : ∀ a ∈ A, c ∈ Record Q a)
    (hi : ∀ a ∈ A, ∀ b ∈ A, ¬InTriangle Q a → ¬InTriangle Q b → ¬Q.Adj a b) : ∃ d, Colours Q d ∧ A ⊆ d := by
  refine ⟨{v | (∃ hv : InTriangle Q v, ⟨v, hv⟩ ∈ c) ∨ (¬InTriangle Q v ∧ v ∈ A)}, ⟨?_, fun p q r h1 h2 h3 => ?_⟩, fun a ha => ?_⟩
  · rintro v (⟨hv, h1⟩ | ⟨hv, h1⟩) w (⟨hw, h2⟩ | ⟨hw, h2⟩) o
    · exact hc.indep _ h1 _ h2 o
    · exact (hA w h2).2.2 hw _ h1 o.symm
    · exact (hA v h1).2.2 hv _ h2 o
    · exact hi v h1 w h2 hv hw o
  · have t1 : InTriangle Q p := ⟨q, r, h1, h2, h3⟩
    have t2 : InTriangle Q q := ⟨p, r, h1.symm, h3, h2⟩
    have t3 : InTriangle Q r := ⟨p, q, h2.symm, h3.symm, h1⟩
    rcases hc.hits ⟨p, t1⟩ ⟨q, t2⟩ ⟨r, t3⟩ h1 h2 h3 with h | h | h
    exacts [Or.inl (Or.inl ⟨_, h⟩), Or.inr (Or.inl (Or.inl ⟨_, h⟩)), Or.inr (Or.inr (Or.inl ⟨_, h⟩))]
  · by_cases h : InTriangle Q a
    exacts [Or.inl ⟨h, (hA a ha).2.1 h⟩, Or.inr ⟨h, ha⟩]

/-- **Successful sets of terminals** (the function `impossible`): if the terminals `A` are successful and one colouring of the core is in all their
records, two of them outside the core are joined. -/
theorem Case.some_joined (D : Case k R G mu h) {A : Set (Fin n)} (hs : Represented G mu h A) {c : Set {a // InTriangle R a}}
    (hc : Colours (core R) c) (hA : ∀ a ∈ A, c ∈ Record R a) : ∃ a ∈ A, ∃ b ∈ A, ¬InTriangle R a ∧ ¬InTriangle R b ∧ R.Adj a b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨d, hd, hAd⟩ := all_one hc hA hcon
  exact D.blocked d hd (hs.mono fun v hv => hAd hv)

/-- **Two successful terminals** (the functions `fits` and `assign`): they are joined, or their records are disjoint. -/
theorem Case.two_terminals (D : Case k R G mu h) {a b : Fin n} (hs : Represented G mu h {a, b}) (hn : ¬R.Adj a b) :
    Disjoint (Record R a) (Record R b) := by
  refine Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 fun hi => ?_)
  obtain ⟨c, hc, h1, h2⟩ := (both_one_iff hn).2 hi
  exact D.blocked c hc (hs.mono fun v hv => by rcases hv with e | e <;> rw [e] <;> assumption)

/-- **The edges of `L`** (section 2): rays of two pairs are joined and the two normals together are successful.  Then the normals are not joined and
their records are disjoint. -/
theorem Case.edge_L (D : Case k R G mu h) {v w : Fin (2 * k)} (a : G.Adj v w) (hw : w ≠ mu v) (hs : Represented G mu h {h v, h w}) :
    ¬R.Adj (h v) (h w) ∧ Disjoint (Record R (h v)) (Record R (h w)) :=
  ⟨(D.contact a hw).2, D.two_terminals hs (D.contact a hw).2⟩

/-- **The test with all possible edges at once** (section 5, `join`): `S` contains `R`.  No set that is independent in `S` and meets the triangles
of `R` is successful. -/
theorem Case.supergraph (D : Case k R G mu h) {S : SimpleGraph (Fin n)} (le : R ≤ S) {c : Set (Fin n)} (hi : ∀ a ∈ c, ∀ b ∈ c, ¬S.Adj a b)
    (hh : ∀ a b d, R.Adj a b → R.Adj a d → R.Adj b d → a ∈ c ∨ b ∈ c ∨ d ∈ c) : ¬Represented G mu h c :=
  D.blocked c ⟨fun a ha b hb o => hi a ha b hb (le o), hh⟩

/-! ### Rays outside the core -/

/-- No record is empty. -/
theorem Case.record_nonempty (D : Case k R G mu h) (a : Fin n) : (Record R a).Nonempty := by
  obtain ⟨c, hc, h1⟩ := D.one a
  obtain ⟨d, hd, -⟩ := (both_one_iff (R.loopless.irrefl a)).1 ⟨c, hc, h1, h1⟩
  exact ⟨d, hd⟩

/-- `R` has no ring of four, and every ray outside its core is the normal of a pair. -/
theorem Case.known_part (D : Case k R G mu h) : NoSquare R ∧ ∀ a, ¬InTriangle R a → ∃ v, h v = a :=
  ⟨fun a b c d h1 h2 h3 h4 h5 h6 => D.square (.inl a) (.inl b) (.inl c) (.inl d) (fun e => h1 (Sum.inl_injective e))
    (fun e => h2 (Sum.inl_injective e)) h3 h4 h5 h6, fun a ha => (D.terminal a).resolve_left ha⟩

/-- **A ray that is no normal** (the table `demand`): with only two neighbours in the core it is joined to a normal outside the core. -/
theorem Case.demand (D : Case k R G mu h) {a : Fin n} (ha : ∀ v, h v ≠ a) (h2 : {b | InTriangle R b ∧ R.Adj a b}.ncard ≤ 2) :
    ∃ v, ¬InTriangle R (h v) ∧ R.Adj a (h v) := by
  by_contra hcon
  push Not at hcon
  have h3 := D.degree (.inl a)
  have : {q | (joined R G h).Adj (.inl a) q} ⊆ Sum.inl '' {b | InTriangle R b ∧ R.Adj a b} := by
    rintro (b | w) hq
    · refine ⟨b, ⟨?_, hq⟩, rfl⟩
      by_contra hb
      obtain ⟨v, rfl⟩ := D.known_part.2 b hb
      exact hcon v hb hq
    · exact absurd (show h w = a from hq) (ha w)
  have := Set.ncard_le_ncard this (Set.toFinite _)
  rw [Set.ncard_image_of_injective _ Sum.inl_injective] at this
  omega

/-! ### The signs of a part of the graph -/

/-- **The sign test may be used early** (section 3).  `Y` is the graph `X` (without a ring of four) with some edges left out, all of them between vertices that lie
in no triangle of `X`.  If `Y` has no signs that fit, neither has `X`. -/
theorem signs_early {W : Type} {X Y : SimpleGraph W} (sq : NoSquare X) (le : Y ≤ X)
    (hY : ∀ a b, X.Adj a b → ¬Y.Adj a b → ¬InTriangle X a ∧ ¬InTriangle X b) (hs : SignsFit X) : SignsFit Y := by
  obtain ⟨s, sy, H⟩ := hs
  refine ⟨s, sy, fun a b c x y ab ac bc xa xb xc ya yb yc xy hc => ?_⟩
  have ta : InTriangle X a := ⟨b, c, le ab, le ac, le bc⟩
  have tb : InTriangle X b := ⟨a, c, (le ab).symm, le bc, le ac⟩
  have tc : InTriangle X c := ⟨a, b, (le ac).symm, (le bc).symm, le ab⟩
  have E : ∀ p z, InTriangle X z → (Y.Adj p z ↔ X.Adj p z) := fun p z hz => ⟨fun h => le h, fun h => by
    by_contra h'; exact (hY p z h h').2 hz⟩
  have Z : ∀ z, InTriangle X z → (Zero Y x y z ↔ Zero X x y z) := fun z hz => or_congr (E x z hz) (E y z hz)
  have h := H a b c x y (le ab) (le ac) (le bc) xa xb xc ya yb yc xy ((Z c tc).1 hc)
  rw [Z a ta, Z b tb]
  refine ⟨fun hb => ⟨fun o => (h.1 hb).1 (le o), fun o => (h.1 hb).2 fun o' => ?_⟩, fun na nb o => h.2 na nb (le o)⟩
  -- `x`, `y` joined in `X` only: they are in no triangle, so they are joined to `b` and `c` separately
  obtain ⟨nx, ny⟩ := hY x y o' o
  rcases (Z c tc).1 hc with c1 | c1 <;> rcases hb with b1 | b1
  · exact nx ⟨b, c, b1, c1, le bc⟩
  · exact sq x c b y xb yc.symm c1 (le bc).symm b1.symm o'.symm
  · exact sq x b c y xc yb.symm b1 (le bc) c1.symm o'.symm
  · exact ny ⟨b, c, b1, c1, le bc⟩

/-- Signs that fit restrict to a part of the vertices. -/
theorem signs_part {W W' : Type} {X : SimpleGraph W} (f : W' → W) (hf : Function.Injective f) (hs : SignsFit X) : SignsFit (X.comap f) := by
  obtain ⟨s, sy, H⟩ := hs
  exact ⟨fun p q => s (f p) (f q), fun p q => sy _ _, fun a b c x y ab ac bc xa xb xc ya yb yc xy hc =>
    H _ _ _ _ _ ab ac bc (hf.ne xa) (hf.ne xb) (hf.ne xc) (hf.ne ya) (hf.ne yb) (hf.ne yc) (hf.ne xy) hc⟩

end TenDetermine
