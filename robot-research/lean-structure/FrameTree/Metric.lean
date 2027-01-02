import FrameTree.Tips

/-!
# The metric of the tree, and the path between two ends
-/

namespace FrameTree
variable {K : Type*} [Field K] {v : K → ℝ} (hv : IsVal v)

section
include hv

theorem four_pppp (p q r t : Pt v) : min (meet p r + meet q t) (meet p t + meet q r) ≤ meet p q + meet r t := by
  have c := meet_comm hv
  refine (four (um_ppp hv p q r) ?_ ?_ (um_ppp hv p q t) ?_ ?_ (um_ppp hv p r t) ?_ ?_ (um_ppp hv q r t) ?_ ?_).1
  · have := um_ppp hv p r q; rwa [c r q] at this
  · have := um_ppp hv q p r; rwa [c q p] at this
  · have := um_ppp hv p t q; rwa [c t q] at this
  · have := um_ppp hv q p t; rwa [c q p] at this
  · have := um_ppp hv p t r; rwa [c t r] at this
  · have := um_ppp hv r p t; rwa [c r p] at this
  · have := um_ppp hv q t r; rwa [c t r] at this
  · have := um_ppp hv r q t; rwa [c r q] at this

theorem four_ppee (p q : Pt v) {a b : End v} (h : det a.1 b.1 ≠ 0) :
    min (toEnd p a + toEnd q b) (toEnd p b + toEnd q a) ≤ meet p q + ht a b ∧ min (meet p q + ht a b) (toEnd p b + toEnd q a) ≤ toEnd p a + toEnd q b ∧ min (meet p q + ht a b) (toEnd p a + toEnd q b) ≤ toEnd p b + toEnd q a := by
  have h' : det b.1 a.1 ≠ 0 := by rw [det_comm]; exact neg_ne_zero.2 h
  have c := ht_comm hv b a
  refine four (um_pep hv p q a) (um_ppe hv p q a) ?_ (um_pep hv p q b) (um_ppe hv p q b) ?_ ?_ ?_ (um_epe hv p h) ?_ ?_ (um_epe hv q h)
  · have := um_pep hv q p a; rwa [meet_comm hv q p] at this
  · have := um_pep hv q p b; rwa [meet_comm hv q p] at this
  · exact um_pee hv p h'
  · have := um_pee hv p h; rwa [c] at this
  · exact um_pee hv q h'
  · have := um_pee hv q h; rwa [c] at this

theorem four_pppe (p q r : Pt v) (a : End v) : min (meet p r + toEnd q a) (toEnd p a + meet q r) ≤ meet p q + toEnd r a := by
  have c := meet_comm hv
  refine (four (um_ppp hv p q r) ?_ ?_ (um_pep hv p q a) (um_ppe hv p q a) ?_ (um_pep hv p r a) (um_ppe hv p r a) ?_ (um_pep hv q r a) (um_ppe hv q r a) ?_).1
  · have := um_ppp hv p r q; rwa [c r q] at this
  · have := um_ppp hv q p r; rwa [c q p] at this
  · have := um_pep hv q p a; rwa [c q p] at this
  · have := um_pep hv r p a; rwa [c r p] at this
  · have := um_pep hv r q a; rwa [c r q] at this

theorem four_eeee {a b c e : End v} (ab : det a.1 b.1 ≠ 0) (ac : det a.1 c.1 ≠ 0) (ae : det a.1 e.1 ≠ 0) (bc : det b.1 c.1 ≠ 0) (be : det b.1 e.1 ≠ 0) (ce : det c.1 e.1 ≠ 0) :
    min (ht a c + ht b e) (ht a e + ht b c) ≤ ht a b + ht c e ∧ min (ht a b + ht c e) (ht a e + ht b c) ≤ ht a c + ht b e ∧ min (ht a b + ht c e) (ht a c + ht b e) ≤ ht a e + ht b c := by
  have f : ∀ {a b : End v}, det a.1 b.1 ≠ 0 → det b.1 a.1 ≠ 0 := fun h => by rw [det_comm]; exact neg_ne_zero.2 h
  have k := ht_comm hv
  refine four (um_eee hv ab bc ac) ?_ ?_ (um_eee hv ab be ae) ?_ ?_ (um_eee hv ac ce ae) ?_ ?_ (um_eee hv bc ce be) ?_ ?_
  · have := um_eee hv ac (f bc) ab; rwa [k c b] at this
  · have := um_eee hv (f ab) ac bc; rwa [k b a] at this
  · have := um_eee hv ae (f be) ab; rwa [k e b] at this
  · have := um_eee hv (f ab) ae be; rwa [k b a] at this
  · have := um_eee hv ae (f ce) ac; rwa [k e c] at this
  · have := um_eee hv (f ac) ae ce; rwa [k c a] at this
  · have := um_eee hv be (f ce) bc; rwa [k e c] at this
  · have := um_eee hv (f bc) be ce; rwa [k c b] at this

/-! ### A tree -/

omit hv in
theorem d_nonneg (p q : Pt v) : 0 ≤ d p q := by have := meet_le p q; unfold d; linarith
omit hv in
theorem d_self (p : Pt v) : d p p = 0 := by unfold d; rw [meet_self]; ring
theorem d_comm (p q : Pt v) : d p q = d q p := by unfold d; rw [meet_comm hv]; ring
theorem d_tri (p q r : Pt v) : d p r ≤ d p q + d q r := by
  have h := um_ppp hv p q r; have := meet_le p q; have := meet_le q r
  unfold d; rcases min_le_iff.1 h with h | h <;> linarith
/-- **The four-point inequality**: of the three sums the two largest agree. -/
theorem d_four (p q r t : Pt v) : d p q + d r t ≤ max (d p r + d q t) (d p t + d q r) := by
  have h := four_pppp hv p q r t
  unfold d; rw [le_max_iff]; rcases min_le_iff.1 h with h | h
  · left; linarith
  · right; linarith
/-- Two points are joined by a path of the right length. -/
theorem geodesic (p q : Pt v) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ d p q) : ∃ w, d p w = α ∧ d w q = d p q - α := by
  have key : ∀ (p q : Pt v) (β : ℝ), 0 ≤ β → β ≤ p.s - meet p q → ∃ w, d p w = β ∧ d w q = d p q - β := fun p q β b0 b1 => by
    have m0 := meet_nonneg hv p q
    have mq := (meet_le p q).2
    let w : Pt v := ⟨p.c, p.s - β, by linarith⟩
    have e : meet p w = p.s - β := by unfold meet; rw [ite_eq_left (det_self _)]; exact min_eq_right (by change p.s - β ≤ _; linarith)
    have e' : meet w q = meet p q := by
      refine le_antisymm ?_ (le_meet.2 ⟨⟨by change _ ≤ p.s - β; linarith, mq⟩, (le_meet.1 (le_refl (meet p q))).2⟩)
      have h := le_meet.1 (le_refl (meet w q))
      exact le_meet.2 ⟨⟨h.1.1.trans (by change p.s - β ≤ _; linarith), h.1.2⟩, h.2⟩
    refine ⟨w, ?_, ?_⟩
    · unfold d; rw [e]; change p.s + (p.s - β) - _ = _; ring
    · unfold d; rw [e']; change p.s - β + q.s - _ = _; ring
  by_cases h : α ≤ p.s - meet p q
  · exact key p q α h0 h
  · obtain ⟨w, h2, h3⟩ := key q p (d p q - α) (by linarith) (by rw [meet_comm hv q p]; unfold d; linarith)
    exact ⟨w, by rw [d_comm hv p w, h3, d_comm hv q p]; ring, by rw [d_comm hv w q, h2]⟩

/-- Any three points have a common point of the three paths between them. -/
theorem median (p q r : Pt v) : ∃ w, d p w + d w q = d p q ∧ d p w + d w r = d p r ∧ d q w + d w r = d q r := by
  have t1 := d_tri hv p q r; have t2 := d_tri hv q p r; have t3 := d_tri hv p r q
  rw [d_comm hv q p] at t2; rw [d_comm hv r q] at t3
  obtain ⟨w, a, b⟩ := geodesic hv p q (α := (d p q + d p r - d q r) / 2) (by linarith) (by linarith)
  have f := d_four hv p q w r
  rw [a, d_comm hv q w, b] at f
  have f : d w r ≤ (d p r + d q r - d p q) / 2 := by rcases le_max_iff.1 f with f | f <;> linarith
  have t4 := d_tri hv p w r; have t5 := d_tri hv q w r
  rw [d_comm hv q w, b] at t5
  exact ⟨w, by linarith, by linarith, by rw [d_comm hv q w, b]; linarith⟩

/-! ### The path between two ends -/

omit hv in
/-- **The distance from a point to the path between the ends `a` and `b`.** -/
noncomputable def dl (a b : End v) (p : Pt v) : ℝ := p.s + ht a b - toEnd p a - toEnd p b

theorem end_le (p : Pt v) {a b : End v} (h : det a.1 b.1 ≠ 0) : toEnd p a + toEnd p b ≤ p.s + ht a b := by
  have := um_epe hv p h; have := toEnd_le p a; have := toEnd_le p b
  rcases le_total (toEnd p a) (toEnd p b) with k | k <;> simp only [k, min_eq_left, min_eq_right] at * <;> linarith
theorem dl_nonneg {a b : End v} (h : det a.1 b.1 ≠ 0) (p : Pt v) : 0 ≤ dl a b p := by have := end_le hv p h; unfold dl; linarith
theorem dl_lip (a b : End v) (p q : Pt v) : dl a b q ≤ dl a b p + d p q := by
  have key : ∀ a : End v, toEnd p a + meet p q ≤ p.s + toEnd q a := fun a => by
    have h := um_pep hv q p a; rw [meet_comm hv q p] at h
    have := (meet_le p q).1; have := toEnd_le p a
    rcases min_le_iff.1 h with h | h <;> linarith
  have := key a; have := key b
  unfold dl d; linarith

theorem toEnd_mk {a b : End v} (h : det a.1 b.1 ≠ 0) (H : ℝ) (h0 : 0 ≤ H) : toEnd ⟨a, H, h0⟩ b = min H (ht a b) := by unfold toEnd; rw [ite_eq_right h]; rfl
theorem toEnd_mk_self (a : End v) (H : ℝ) (h0 : 0 ≤ H) : toEnd ⟨a, H, h0⟩ a = H := by unfold toEnd; rw [ite_eq_left (det_self _)]
theorem ht_nonneg (a b : End v) (h : det a.1 b.1 ≠ 0) : 0 ≤ ht a b := (le_ht h).2 (det_ge hv a.2 b.2)

/-- The path is reached. -/
theorem dl_proj {a b : End v} (h : det a.1 b.1 ≠ 0) (p : Pt v) : ∃ q, dl a b q = 0 ∧ d p q = dl a b p := by
  have key : ∀ {a b : End v}, det a.1 b.1 ≠ 0 → toEnd p b ≤ toEnd p a → ∃ q, dl a b q = 0 ∧ d p q = dl a b p := fun {a b} h le => by
    have h0 := ht_nonneg hv a b h
    have u1 := um_epe hv p h
    have u2 := um_pee hv p (a := b) (b := a) (by rw [det_comm]; exact neg_ne_zero.2 h)
    rw [min_eq_right le] at u1
    have B : toEnd p b = min (toEnd p a) (ht a b) := le_antisymm (le_min le u1) u2
    let q : Pt v := ⟨a, max (ht a b) (toEnd p a), h0.trans (le_max_left _ _)⟩
    have qb : toEnd q b = ht a b := by rw [toEnd_mk hv h]; exact min_eq_right (le_max_left _ _)
    have qa : toEnd q a = max (ht a b) (toEnd p a) := toEnd_mk_self hv _ _ _
    have m : meet p q = toEnd p a := by
      refine le_antisymm (le_toEnd.2 ?_) (le_meet.2 ?_)
      · have := le_meet.1 (le_refl (meet p q)); exact ⟨this.1.1, this.2⟩
      · have := le_toEnd.1 (le_refl (toEnd p a)); exact ⟨⟨this.1, le_max_right _ _⟩, this.2⟩
    refine ⟨q, by unfold dl; rw [qa, qb]; change max _ _ + _ - _ - _ = (0 : ℝ); ring, ?_⟩
    unfold d dl; rw [m, B]; change p.s + max (ht a b) (toEnd p a) - _ = _
    rcases le_total (toEnd p a) (ht a b) with k | k
    · rw [max_eq_left k, min_eq_left k]; ring
    · rw [max_eq_right k, min_eq_right k]; ring
  rcases le_total (toEnd p b) (toEnd p a) with k | k
  · exact key h k
  · obtain ⟨q, h1, h2⟩ := key (a := b) (b := a) (by rw [det_comm]; exact neg_ne_zero.2 h) k
    exact ⟨q, by rw [← h1]; unfold dl; rw [ht_comm hv a b]; ring, by rw [h2]; unfold dl; rw [ht_comm hv a b]; ring⟩

/-- The distance from a path is convex; here: between two points it is at most the larger value. -/
theorem dl_convex {a b : End v} (h : det a.1 b.1 ≠ 0) {p q w : Pt v} (bt : d p w + d w q = d p q) {η : ℝ} (hp : dl a b p ≤ η) (hq : dl a b q ≤ η) : dl a b w ≤ η := by
  have n0 := dl_nonneg hv h p
  have A := four_pppe hv p q w a; have B := four_pppe hv p q w b
  have C := (four_ppee hv p q h).2.1; have D := (four_ppee hv p q h).2.2
  have l1 := meet_le p w; have l2 := meet_le q w
  have dp := d_nonneg p w; have dq := d_nonneg w q
  unfold d at bt dp dq; rw [meet_comm hv w q] at bt dq
  unfold dl at *
  rcases min_le_iff.1 A with A | A <;> rcases min_le_iff.1 B with B | B <;> rcases min_le_iff.1 C with C | C <;> rcases min_le_iff.1 D with D | D <;> linarith

/-! ### Two paths -/

variable {a b c e : End v} (ab : det a.1 b.1 ≠ 0) (ac : det a.1 c.1 ≠ 0) (ae : det a.1 e.1 ≠ 0) (bc : det b.1 c.1 ≠ 0) (be : det b.1 e.1 ≠ 0) (ce : det c.1 e.1 ≠ 0)
include ab ac ae bc be ce

omit hv ab ac ae bc be ce in
/-- The gap between two paths (zero if they meet). -/
noncomputable def gapL (a b c e : End v) : ℝ := ht a b + ht c e - min (ht a c + ht b e) (ht a e + ht b c)

theorem gapL_nonneg : 0 ≤ gapL a b c e := by have := (four_eeee hv ab ac ae bc be ce).1; unfold gapL; linarith

theorem gapL_le (p : Pt v) : gapL a b c e ≤ dl a b p + dl c e p := by
  have h1 := end_le hv p ac; have h2 := end_le hv p ae; have h3 := end_le hv p bc; have h4 := end_le hv p be
  unfold gapL dl
  rcases min_choice (ht a c + ht b e) (ht a e + ht b c) with k | k <;> rw [k] <;> linarith

/-- On the first path there is a point at distance `gapL` from the second. -/
theorem gapL_attained : ∃ w, dl a b w = 0 ∧ dl c e w = gapL a b c e := by
  have F := four_eeee hv ab ac ae bc be ce
  have n1 := ht_nonneg hv _ _ ab; have n2 := ht_nonneg hv _ _ ac; have n3 := ht_nonneg hv _ _ bc
  have f : ∀ {a b : End v}, det a.1 b.1 ≠ 0 → det b.1 a.1 ≠ 0 := fun h => by rw [det_comm]; exact neg_ne_zero.2 h
  have k := ht_comm hv
  have u1 := um_eee hv ab bc ac
  have u2 := um_eee hv ac (f bc) ab; rw [k c b] at u2
  have u3 := um_eee hv (f ab) ac bc; rw [k b a] at u3
  have u4 := um_eee hv ab be ae
  have u5 := um_eee hv ae (f be) ab; rw [k e b] at u5
  have u6 := um_eee hv (f ab) ae be; rw [k b a] at u6
  have u7 := um_eee hv ac ce ae
  have u8 := um_eee hv ae (f ce) ac; rw [k e c] at u8
  have u9 := um_eee hv (f ac) ae ce; rw [k c a] at u9
  by_cases q : ht b c ≤ max (ht a b) (ht a c)
  · refine ⟨⟨a, max (ht a b) (ht a c), n1.trans (le_max_left _ _)⟩, ?_, ?_⟩
    · unfold dl; rw [toEnd_mk hv ab, toEnd_mk_self hv, min_eq_right (le_max_left _ _)]; simp
    · unfold dl gapL; rw [toEnd_mk hv ac, toEnd_mk hv ae, min_eq_right (le_max_right _ _)]; dsimp only
      generalize ht a b = ab at *; generalize ht a c = ac at *; generalize ht a e = ae at *; generalize ht b c = bc at *; generalize ht b e = be at *; generalize ht c e = ce at *
      clear k f
      grind
  · have q := not_le.1 q
    have q1 := (max_lt_iff.1 q).1; have q2 := (max_lt_iff.1 q).2
    refine ⟨⟨b, ht b c, n3⟩, ?_, ?_⟩
    · unfold dl; rw [toEnd_mk hv (f ab), toEnd_mk_self hv, k b a, min_eq_right q1.le]; dsimp only; ring
    · unfold dl gapL; rw [toEnd_mk hv bc, toEnd_mk hv be, min_self]; dsimp only
      generalize ht a b = ab at *; generalize ht a c = ac at *; generalize ht a e = ae at *; generalize ht b c = bc at *; generalize ht b e = be at *; generalize ht c e = ce at *
      clear k f
      grind

/-- **Interpolation**: points between the two paths. -/
theorem between_paths {α β : ℝ} (α0 : 0 ≤ α) (β0 : 0 ≤ β) (s : α + β = gapL a b c e) : ∃ w, dl a b w = α ∧ dl c e w = β := by
  obtain ⟨p, p1, p2⟩ := gapL_attained hv ab ac ae bc be ce
  obtain ⟨q, q1, q2⟩ := dl_proj hv ce p
  obtain ⟨w, w1, w2⟩ := geodesic hv p q (α := α) α0 (by rw [q2, p2]; linarith)
  have l1 := dl_lip hv a b p w; have l2 := dl_lip hv c e q w
  rw [d_comm hv q w] at l2
  have g := gapL_le hv ab ac ae bc be ce w
  exact ⟨w, by linarith, by linarith⟩

/-- A point `w` on the gap between two disjoint paths: every point is farther than `w` from one of the two, by its distance from `w`. -/
theorem from_gap {w : Pt v} (D : 0 < gapL a b c e) (hw : dl a b w + dl c e w = gapL a b c e) (p : Pt v) : dl a b w + d p w ≤ dl a b p ∨ dl c e w + d p w ≤ dl c e p := by
  obtain ⟨F, F2, F3⟩ := four_eeee hv ab ac ae bc be ce
  have st : ht a c + ht b e = ht a e + ht b c := by unfold gapL at D; grind
  unfold gapL at hw D; rw [st, min_self] at hw D
  have h1 := end_le hv w ac; have h2 := end_le hv w ae; have h3 := end_le hv w bc; have h4 := end_le hv w be
  have g1 := (four_ppee hv p w ac).1; have g2 := (four_ppee hv p w ae).1; have g3 := (four_ppee hv p w bc).1; have g4 := (four_ppee hv p w be).1
  unfold dl d at *
  by_contra n
  rw [not_or, not_le, not_le] at n
  obtain ⟨n1, n2⟩ := n
  rcases min_le_iff.1 g1 with g1 | g1 <;> rcases min_le_iff.1 g2 with g2 | g2 <;> rcases min_le_iff.1 g3 with g3 | g3 <;> rcases min_le_iff.1 g4 with g4 | g4 <;> linarith

omit hv ab ac ae bc be ce in
theorem half {m ab ce ac be s s' η A B C G A' B' C' G' : ℝ} (h1 : A + B' = m + ab) (h2 : C + G' = m + ce) (a1 : s + ab - η ≤ A + B) (a2 : s' + ab - η ≤ A' + B') (a3 : s + ce - η ≤ C + G) (a4 : s' + ce - η ≤ C' + G')
    (b1 : min (A + C') (C + A') ≤ m + ac) (b2 : min (B + G') (G + B') ≤ m + be) : s + s' - 2 * m - 2 * η ≤ ac + be - (ab + ce) := by
  rcases min_le_iff.1 b1 with b1 | b1 <;> rcases min_le_iff.1 b2 with b2 | b2 <;> linarith

/-- **The bound (6)**: if two points at distance `L` are both within `η` of both paths, the difference of the two cross sums is large. -/
theorem overlap_bound {η : ℝ} {p q : Pt v} (p1 : dl a b p ≤ η) (p2 : dl c e p ≤ η) (q1 : dl a b q ≤ η) (q2 : dl c e q ≤ η) :
    min (2 * (d p q - 2 * η)) (d p q - 2 * η) ≤ (ht a c + ht b e) + (ht a e + ht b c) - 2 * (ht a b + ht c e) := by
  obtain ⟨F, F2, F3⟩ := four_eeee hv ab ac ae bc be ce
  by_cases D : 0 < gapL a b c e
  · obtain ⟨w, w1, w2⟩ := between_paths hv ab ac ae bc be ce (α := gapL a b c e / 2) (β := gapL a b c e / 2) (by linarith) (by linarith) (by ring)
    have P := from_gap hv ab ac ae bc be ce D (by rw [w1, w2]; ring) p
    have Q := from_gap hv ab ac ae bc be ce D (by rw [w1, w2]; ring) q
    have t := d_tri hv p w q
    rw [d_comm hv w q] at t
    have st : ht a c + ht b e = ht a e + ht b c := by unfold gapL at D; grind
    have L : d p q ≤ 2 * η - gapL a b c e := by rcases P with P | P <;> rcases Q with Q | Q <;> linarith
    refine (min_le_left _ _).trans ?_
    unfold gapL at L; rw [st, min_self] at L; linarith
  · have D0 : gapL a b c e = 0 := le_antisymm (not_lt.1 D) (gapL_nonneg hv ab ac ae bc be ce)
    unfold gapL at D0
    by_cases s : d p q ≤ 2 * η
    · refine (min_le_left _ _).trans ?_
      have := min_add_max (ht a c + ht b e) (ht a e + ht b c)
      have := min_le_max (a := ht a c + ht b e) (b := ht a e + ht b c)
      linarith
    · refine (min_le_right _ _).trans ?_
      have g1 := four_ppee hv p q ab; have g2 := four_ppee hv p q ce
      have g3 := (four_ppee hv p q ac).1; have g4 := (four_ppee hv p q ae).1; have g5 := (four_ppee hv p q bc).1; have g6 := (four_ppee hv p q be).1
      unfold dl d at *
      generalize ht a b = ab at *; generalize ht a c = ac at *; generalize ht a e = ae at *; generalize ht b c = bc at *; generalize ht b e = be at *; generalize ht c e = ce at *
      generalize toEnd p a = A at *; generalize toEnd p b = B at *; generalize toEnd p c = C at *; generalize toEnd p e = G at *
      generalize toEnd q a = A' at *; generalize toEnd q b = B' at *; generalize toEnd q c = C' at *; generalize toEnd q e = G' at *
      generalize meet p q = m at *
      have mn := min_le_left (ac + be) (ae + bc); have mn' := min_le_right (ac + be) (ae + bc)
      have eq1 : A + B' < B + A' → A + B' = m + ab := fun h => le_antisymm (by rcases min_le_iff.1 g1.1 with k | k <;> linarith) (by rcases min_le_iff.1 g1.2.1 with k | k <;> linarith)
      have eq1' : B + A' < A + B' → B + A' = m + ab := fun h => le_antisymm (by rcases min_le_iff.1 g1.1 with k | k <;> linarith) (by rcases min_le_iff.1 g1.2.2 with k | k <;> linarith)
      have eq2 : C + G' < G + C' → C + G' = m + ce := fun h => le_antisymm (by rcases min_le_iff.1 g2.1 with k | k <;> linarith) (by rcases min_le_iff.1 g2.2.1 with k | k <;> linarith)
      have eq2' : G + C' < C + G' → G + C' = m + ce := fun h => le_antisymm (by rcases min_le_iff.1 g2.1 with k | k <;> linarith) (by rcases min_le_iff.1 g2.2.2 with k | k <;> linarith)
      rcases lt_trichotomy (A + B') (B + A') with h | h | h
      · rcases lt_trichotomy (C + G') (G + C') with k | k | k
        · have := half (s := p.s) (s' := q.s) (η := η) (eq1 h) (eq2 k) (by linarith) (by linarith) (by linarith) (by linarith) g3 g6; linarith
        · rw [k, min_self] at g2; exfalso; linarith [g2.1]
        · have := half (s := p.s) (s' := q.s) (η := η) (eq1 h) (eq2' k) (by linarith) (by linarith) (by linarith) (by linarith) g4 g5; linarith
      · rw [h, min_self] at g1; exfalso; linarith [g1.1]
      · rcases lt_trichotomy (C + G') (G + C') with k | k | k
        · have := half (s := p.s) (s' := q.s) (η := η) (eq1' h) (eq2 k) (by linarith) (by linarith) (by linarith) (by linarith) g5 g4; linarith
        · rw [k, min_self] at g2; exfalso; linarith [g2.1]
        · have := half (s := p.s) (s' := q.s) (η := η) (eq1' h) (eq2' k) (by linarith) (by linarith) (by linarith) (by linarith) g6 g3; linarith

end
end FrameTree
