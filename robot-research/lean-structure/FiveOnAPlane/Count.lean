import FiveOnAPlane.Blocks
import FiveOnAPlane.ExampleFive

/-! # Counting the marked rays (math-model 053b, section 1) -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive ThreeOnAPlane

namespace FiveOnAPlane

variable {Y : Type} {y : Y → E} {n : E}

/-! ### The horizontal completions of the known graphs -/

/-- The finite conditions: `act` the labels of a blocking set, `o` the normal, `D` the labels in the plane that complete
pairs, `cs k` a choice that misses only the pair completed by `k`. -/
structure PlaneTable (rows : List ℕ) (N o : ℕ) (act D : Finset ℕ) (cs : ℕ → Finset ℕ) : Prop where
  lt : o < N ∧ (∀ i ∈ act, i < N) ∧ ∀ i ∈ D, i < N
  flat : ∀ k ∈ D, bit rows o k = true
  /-- the third direction of a right angle inside `act` is in `D` or off the plane -/
  closed : ∀ i ∈ act, ∀ j ∈ act, bit rows i j = true →
    ∃ m ∈ Finset.range N, bit rows m i = true ∧ bit rows m j = true ∧ (m ∈ D ∨ bit rows o m = false)
  sub : ∀ k ∈ D, cs k ⊆ act
  apart : ∀ k ∈ D, ∀ i ∈ cs k, ∀ j ∈ cs k, bit rows i j = false
  cover : ∀ k ∈ D, ∀ i ∈ act, ∀ j ∈ act, bit rows i j = true → i ∈ cs k ∨ j ∈ cs k ∨
    (bit rows k i = true ∧ bit rows k j = true) ∨
    ∃ m ∈ Finset.range N, bit rows m i = true ∧ bit rows m j = true ∧ bit rows o m = false ∧ (m ∈ act → m ∈ cs k)
  sep : ∀ i ∈ act ∪ D, ∀ j ∈ Finset.range N, i ≠ j → ∃ k ∈ Finset.range N, bit rows k i ≠ bit rows k j

/-- **The completions are present**: every pair of a blocking set that is completed by a ray of the plane is completed by
one of the rays `f k`, `k ∈ D`, and all of these are present.  They cannot be 0 together. -/
theorem completions {rows : List ℕ} {N o : ℕ} {act D : Finset ℕ} {cs : ℕ → Finset ℕ} (T : PlaneTable rows N o act D cs)
    {X : ℕ → E} (hX : IsTable rows N X) (hne : ∀ i < N, X i ≠ 0) (hy : IsRays y) (ho : Dir n (X o)) {B : Set Y}
    (hB : Blocks y n B) {l : ℕ → Y} (hl : ∀ i ∈ act, Dir (y (l i)) (X i)) (hlB : ∀ w ∈ B, ∃ i ∈ act, l i = w)
    (hBl : ∀ i ∈ act, l i ∈ B) :
    ∃ f : ℕ → Y, (∀ k ∈ D, Dir (y (f k)) (X k) ∧ f k ∈ plane y n) ∧ Set.InjOn f D ∧ ¬CanBeZero y (f '' D) ∧
      ∀ a ∈ B, ∀ b ∈ B, ⟪y a, y b⟫_ℝ = 0 → ∀ h ∈ plane y n, ⟪y h, y a⟫_ℝ = 0 → ⟪y h, y b⟫_ℝ = 0 → h ∈ f '' D := by
  classical
  have la := T.lt.2.1
  have lD := T.lt.2.2
  have o1 : ∀ i ∈ act, ∀ j ∈ act, (⟪y (l i), y (l j)⟫_ℝ = 0 ↔ bit rows i j = true) := fun i hi j hj => by
    rw [(hl i hi).inner (hl j hj)]; exact hX i (la i hi) j (la j hj)
  -- a ray at right angles to two labelled rays and to a label `m` that has the same right angles
  have third : ∀ i ∈ act, ∀ j ∈ act, bit rows i j = true → ∀ m < N, bit rows m i = true → bit rows m j = true → ∀ h : Y,
      ⟪y h, y (l i)⟫_ℝ = 0 → ⟪y h, y (l j)⟫_ℝ = 0 → Dir (y h) (X m) := by
    intro i hi j hj hij m hm m1 m2 h h1 h2
    exact dir_perp (hy.ne_zero _) (hy.ne_zero _) ((o1 i hi j hj).2 hij) (hy.ne_zero h) (hne m hm) h1 h2
      (((Dir.refl _).inner (hl i hi)).2 ((hX m hm i (la i hi)).2 m1))
      (((Dir.refl _).inner (hl j hj)).2 ((hX m hm j (la j hj)).2 m2))
  have off : ∀ m < N, bit rows o m = false → ∀ h ∈ plane y n, ¬Dir (y h) (X m) := by
    intro m hm hb h hh hd
    have hh : ⟪n, y h⟫_ℝ = 0 := hh
    rw [ho.inner hd, hX o T.lt.1 m hm, hb] at hh
    exact absurd hh (by decide)
  have same : ∀ i ∈ act ∪ D, ∀ j < N, ∀ w : E, Dir w (X i) → Dir w (X j) → i = j := by
    intro i hi j hj w h1 h2
    refine eq_of_dir hX ?_ hj (fun hij => T.sep i hi j (Finset.mem_range.2 hj) hij) h1 h2
    rcases Finset.mem_union.1 hi with h | h
    exacts [la i h, lD i h]
  have ex : ∀ k ∈ D, ∃ w, Dir (y w) (X k) := by
    intro k hk
    by_contra hno
    push Not at hno
    have sub := T.sub k hk
    obtain ⟨t, htB, ht, hm⟩ := hB (l '' (cs k : Set ℕ)) (by rintro _ ⟨i, hi, rfl⟩; exact hBl i (sub hi)) (by
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ - h
      rw [o1 i (sub hi) j (sub hj), T.apart k hk i hi j hj] at h
      exact absurd h (by decide))
    have key : ∀ i ∈ act, ∀ j ∈ act, l i ∈ t → l j ∈ t → bit rows i j = true → ∀ h, ⟪y h, y (l i)⟫_ℝ = 0 →
        ⟪y h, y (l j)⟫_ℝ = 0 → (h ∈ t ∨ h ∈ plane y n) → False := by
      intro i hi j hj it jt hij h h1 h2 hh
      rcases T.cover k hk i hi j hj hij with c | c | ⟨c1, c2⟩ | ⟨m, hmN, m1, m2, m3, m4⟩
      · exact hm _ it ⟨i, c, rfl⟩
      · exact hm _ jt ⟨j, c, rfl⟩
      · exact hno h (third i hi j hj hij k (lD k hk) c1 c2 h h1 h2)
      · have hmN := Finset.mem_range.1 hmN
        have hd := third i hi j hj hij m hmN m1 m2 h h1 h2
        rcases hh with hh | hh
        · obtain ⟨s, hs, rfl⟩ := hlB h (htB hh)
          have := same s (Finset.mem_union_left _ hs) m hmN _ (hl s hs) hd
          subst this
          exact hm _ hh ⟨s, m4 hs, rfl⟩
        · exact off m hmN m3 h hh hd
    rcases ht with ⟨h3, hor⟩ | ⟨h2, hor, h, hh, hh'⟩
    · obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := Finset.card_eq_three.1 h3
      obtain ⟨i, hi, rfl⟩ := hlB p (htB (by simp))
      obtain ⟨j, hj, rfl⟩ := hlB q (htB (by simp))
      exact key i hi j hj (by simp) (by simp) ((o1 i hi j hj).1 (hor _ (by simp) _ (by simp) pq)) r
        (hor _ (by simp) _ (by simp) pr.symm) (hor _ (by simp) _ (by simp) qr.symm) (Or.inl (by simp))
    · obtain ⟨p, q, pq, rfl⟩ := Finset.card_eq_two.1 h2
      obtain ⟨i, hi, rfl⟩ := hlB p (htB (by simp))
      obtain ⟨j, hj, rfl⟩ := hlB q (htB (by simp))
      exact key i hi j hj (by simp) (by simp) ((o1 i hi j hj).1 (hor _ (by simp) _ (by simp) pq)) h
        (hh' _ (by simp)) (hh' _ (by simp)) (Or.inr hh)
  have hYne : ∀ k ∈ D, Nonempty Y := fun k hk => ⟨(ex k hk).choose⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Y, ∀ k ∈ D, Dir (y (f k)) (X k) := by
    by_cases hD : D.Nonempty
    · obtain ⟨k, hk⟩ := hD
      have := hYne k hk
      exact ⟨fun k => if h : k ∈ D then (ex k h).choose else Classical.arbitrary Y, fun k hk => by
        simp only [hk, dite_true]; exact (ex k hk).choose_spec⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hD
      by_cases hY : Nonempty Y
      · exact ⟨fun _ => Classical.arbitrary Y, by simp [hD]⟩
      · -- no rays at all: nothing can block
        exfalso
        obtain ⟨t, -, ht, -⟩ := hB ∅ (Set.empty_subset _) (by simp)
        have : t = ∅ := by ext w; exact absurd ⟨w⟩ hY
        subst this
        rcases ht with ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h
  have close : ∀ a ∈ B, ∀ b ∈ B, ⟪y a, y b⟫_ℝ = 0 → ∀ h ∈ plane y n, ⟪y h, y a⟫_ℝ = 0 → ⟪y h, y b⟫_ℝ = 0 →
      h ∈ f '' D := by
    intro a ha b hb hab h hh h1 h2
    obtain ⟨i, hi, rfl⟩ := hlB a ha
    obtain ⟨j, hj, rfl⟩ := hlB b hb
    have hij := (o1 i hi j hj).1 hab
    obtain ⟨m, hmN, m1, m2, m3⟩ := T.closed i hi j hj hij
    have hmN := Finset.mem_range.1 hmN
    have hd := third i hi j hj hij m hmN m1 m2 h h1 h2
    rcases m3 with m3 | m3
    · exact ⟨m, m3, not_dir hy.not_parallel ((hf m m3).trans hd.symm) |>.symm⟩
    · exact absurd hd (off m hmN m3 h hh)
  refine ⟨f, fun k hk => ⟨hf k hk, ?_⟩, ?_, ?_, close⟩
  · exact (ho.inner (hf k hk)).2 ((hX o T.lt.1 k (lD k hk)).2 (T.flat k hk))
  · intro k hk j hj e
    exact same k (Finset.mem_union_right _ hk) j (lD j hj) _ (hf k hk) (e ▸ hf j hj)
  · rintro ⟨c, hc, h0⟩
    obtain ⟨t, htB, ht, hm⟩ := hB (c ∩ B) Set.inter_subset_right fun a ha b hb hab => hc.not_orth a ha.1 b hb.1 hab
    rcases ht with ht | ⟨h2, hor, h, hh, hh'⟩
    · obtain ⟨a, ha, hac⟩ := IsColouring.hits hc ht
      exact hm a ha ⟨hac, htB ha⟩
    · obtain ⟨p, q, pq, rfl⟩ := Finset.card_eq_two.1 h2
      have hpq := hor p (by simp) q (by simp) pq
      have hD := close p (htB (by simp)) q (htB (by simp)) hpq h hh (hh' p (by simp)) (hh' q (by simp))
      obtain ⟨i, hi⟩ := hc.meets ![h, p, q] (by
        intro i j hij
        have a1 := hh' p (by simp)
        have a2 := hh' q (by simp)
        fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl hij
          | exact a1
          | exact a2
          | exact hpq
          | exact symm0 a1
          | exact symm0 a2
          | exact symm0 hpq) fun _ => trivial
      fin_cases i
      exacts [h0 h hD hi, hm p (by simp) ⟨hi, htB (by simp)⟩, hm q (by simp) ⟨hi, htB (by simp)⟩]

/-! ### Inequality (1) -/

/-- **Inequality (1)** of section 1.  `S` is irredundant in the plane, with at least three rays; `D` are rays of the plane
that cannot all be 0; `B` are active rays such that a pair inside `B` completed by a ray of the plane is completed by one
of `D`.  Then `S = D`, or `|S| + 1 ≤ |D| + (active rays outside B)`, and if the normal is a ray, the rays of the plane
outside `S` count too. -/
theorem count [Fintype Y] (hy : IsRays y) (hn : n ≠ 0) {S : Set Y} (hS : S ⊆ plane y n) (hi : Irredundant y S)
    (h3 : 3 ≤ S.ncard) {B D : Set Y} (hz : ¬CanBeZero y D)
    (hBD : ∀ a ∈ B, ∀ b ∈ B, ⟪y a, y b⟫_ℝ = 0 → ∀ h ∈ plane y n, ⟪y h, y a⟫_ℝ = 0 → ⟪y h, y b⟫_ℝ = 0 → h ∈ D) :
    S = D ∨ S.ncard + 1 ≤ D.ncard + ({w | Active y n w} \ B).ncard +
      {w | w ∈ plane y n \ S ∧ ∃ v, Dir (y v) n}.ncard := by
  classical
  by_cases hDS : D ⊆ S
  · left
    refine Set.Subset.antisymm (fun x hx => ?_) hDS
    by_contra hxD
    obtain ⟨c, hc, -, h0⟩ := hi.single x hx
    exact hz ⟨c, hc, fun w hw => h0 w (hDS hw) fun e => hxD (e ▸ hw)⟩
  right
  have c1 : (S ∩ D).ncard + 1 ≤ D.ncard := by
    refine Set.ncard_lt_ncard ⟨Set.inter_subset_right, fun h => hDS fun w hw => (h hw).1⟩ (Set.toFinite _)
  have mate : ∀ h ∈ S \ D, ∃ g ∈ ({w | Active y n w} \ B) ∪ {w | w ∈ plane y n \ S ∧ ∃ v, Dir (y v) n},
      ⟪y h, y g⟫_ℝ = 0 ∧ ¬Dir (y g) n := by
    rintro h ⟨hhS, hhD⟩
    have hhp := hS hhS
    obtain ⟨c, hc, hhc, h0⟩ := hi.single h hhS
    -- `h` lies in a base
    obtain ⟨t, ht, hht⟩ : ∃ t ∈ bases y, h ∈ t := by
      by_contra hno
      push Not at hno
      refine hi.blocks ⟨c \ {h}, isColouring_of hy (fun a ha b hb => hc.not_orth a ha.1 b hb.1) fun t ht => ?_,
        fun w hw hwc => h0 w hw hwc.2 hwc.1⟩
      obtain ⟨a, ha, hac⟩ := IsColouring.hits hc ht
      exact ⟨a, ha, hac, fun e => hno t ht (e ▸ ha)⟩
    obtain ⟨p, q, hpq, e⟩ := Finset.card_eq_two.1 (show (t.erase h).card = 2 by rw [Finset.card_erase_of_mem hht, ht.1])
    have mp : p ∈ t.erase h := by rw [e]; simp
    have mq : q ∈ t.erase h := by rw [e]; simp
    obtain ⟨np, mp⟩ := Finset.mem_erase.1 mp
    obtain ⟨nq, mq⟩ := Finset.mem_erase.1 mq
    have op := ht.2 h hht p mp np.symm
    have oq := ht.2 h hht q mq nq.symm
    have opq := ht.2 p mp q mq hpq
    -- the normal in the base
    have pole : ∀ p q, Dir (y p) n → ⟪y h, y p⟫_ℝ = 0 → ⟪y h, y q⟫_ℝ = 0 → ⟪y p, y q⟫_ℝ = 0 → q ≠ h →
        ∃ g ∈ ({w | Active y n w} \ B) ∪ {w | w ∈ plane y n \ S ∧ ∃ v, Dir (y v) n}, ⟪y h, y g⟫_ℝ = 0 ∧ ¬Dir (y g) n := by
      intro p q hp op oq opq hqh
      have hq : q ∈ plane y n := (hp.inner (Dir.refl _)).1 opq
      refine ⟨q, Or.inr ⟨⟨hq, fun hqS => ?_⟩, p, hp⟩, oq, fun hd => pole_plane hn hd hq⟩
      -- both `h` and `q` marked: a third marked ray is at a right angle to the normal
      obtain ⟨x, hxS, hx⟩ : ∃ x ∈ S, x ∉ ({h, q} : Set Y) := by
        by_contra hno
        push Not at hno
        have := Set.ncard_le_ncard hno (Set.toFinite _)
        have h2 := Set.ncard_insert_le h {q}
        rw [Set.ncard_singleton] at h2
        omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
      obtain ⟨d, hd, hxd, d0⟩ := hi.single x hxS
      obtain ⟨i, hi'⟩ := hd.meets ![h, q, p] (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl hij
          | exact op
          | exact oq
          | exact opq
          | exact symm0 op
          | exact symm0 oq
          | exact symm0 opq) fun _ => trivial
      fin_cases i
      · exact d0 h hhS (Ne.symm hx.1) hi'
      · exact d0 q hqS (Ne.symm hx.2) hi'
      · have o : Orth y p x := (hp.inner (Dir.refl _)).2 (hS hxS)
        exact hd.not_orth p hi' x hxd (hy.ne_of_orth o) o
    by_cases pp : Dir (y p) n
    · exact pole p q pp op oq opq nq
    by_cases pq : Dir (y q) n
    · exact pole q p pq oq op (symm0 opq) np
    obtain ⟨Ap, Aq⟩ := two_active hy hn hhp op oq opq pp pq
    by_cases hpB : p ∈ B
    · by_cases hqB : q ∈ B
      · exact absurd (hBD p hpB q hqB opq h hhp op oq) hhD
      · exact ⟨q, Or.inl ⟨Aq, hqB⟩, oq, pq⟩
    · exact ⟨p, Or.inl ⟨Ap, hpB⟩, op, pp⟩
  have c2 : (S \ D).ncard ≤ (({w | Active y n w} \ B) ∪ {w | w ∈ plane y n \ S ∧ ∃ v, Dir (y v) n}).ncard := by
    choose! g hg using mate
    refine Set.ncard_le_ncard_of_injOn g (fun h hh => (hg h hh).1) ?_ (Set.toFinite _)
    intro h hh h' hh' e
    obtain ⟨-, a1, a2⟩ := hg h hh
    obtain ⟨-, b1, -⟩ := hg h' hh'
    rw [← e] at b1
    refine (not_dir hy.not_parallel (dir_perp' hn (fun r er => a2 ⟨r, ?_, er⟩) (hy.ne_zero h) (hy.ne_zero h') a1
      (symm0 (hS hh.1)) b1 (symm0 (hS hh'.1)))).symm
    rintro rfl; exact hy.ne_zero _ (by rw [er, zero_smul])
  have c3 := Set.ncard_union_le ({w | Active y n w} \ B) {w | w ∈ plane y n \ S ∧ ∃ v, Dir (y v) n}
  have c4 := Set.ncard_inter_add_ncard_sdiff_eq_ncard S D (Set.toFinite _)
  omega

end FiveOnAPlane
