import AcyclicContacts.Capacity

/-!
# The weighted bound (2) (056bp46, section 3)

`leaf`: the ordinary contacts between the stars of two selected rays, counted by their witnesses.  `normals`: the exceptional bases, counted by the common normal.  `weighted_bound`: the sum over all pairs.
-/

open scoped Classical InnerProductSpace
open TriangleRules hiding cross
open BowTies BalancedCuts

namespace AcyclicContacts

variable {V : Type} {x : V → E} {a b u v : V} {F : Finset (Finset V)} {C P Q : Finset V}

/-- The listed bases with `u`. -/
noncomputable def star (F : Finset (Finset V)) (u : V) : Finset (Finset V) := F.filter fun P => u ∈ P
/-- The selected rays in a common listed base with `u`, with this base. -/
noncomputable def mates (F : Finset (Finset V)) (C : Finset V) (u : V) : Finset (Σ _ : Finset V, V) := (star F u).sigma fun P => (P ∩ C).erase u
/-- The same, if the base does not contain `v`. -/
noncomputable def matesOff (F : Finset (Finset V)) (C : Finset V) (u v : V) : Finset (Σ _ : Finset V, V) := ((star F u).filter fun P => v ∉ P).sigma fun P => (P ∩ C).erase u

theorem mem_star : P ∈ star F u ↔ P ∈ F ∧ u ∈ P := Finset.mem_filter
theorem mult_eq : mult F u = (star F u).card := rfl
theorem mem_allRays : u ∈ allRays F ↔ ∃ P ∈ F, u ∈ P := by simp [allRays]

theorem card_mate (hu : u ∈ P) : (((P ∩ C).erase u).card : ℤ) = inside C P - sel C u := by
  unfold inside sel
  by_cases k : u ∈ C
  · have m : u ∈ P ∩ C := Finset.mem_inter.2 ⟨hu, k⟩
    have := Finset.card_pos.2 ⟨u, m⟩
    rw [Finset.card_erase_of_mem m, if_pos k]; omega
  · rw [Finset.erase_eq_of_notMem fun h => k (Finset.mem_inter.1 h).2, if_neg k, sub_zero]

theorem card_mates (F : Finset (Finset V)) (C : Finset V) (u : V) : ((mates F C u).card : ℤ) = shared F C u := by
  rw [mates, Finset.card_sigma, shared, Nat.cast_sum]
  exact Finset.sum_congr rfl fun P hP => card_mate (mem_star.1 hP).2

theorem card_matesOff_extra (h : ¬∃ P ∈ F, u ∈ P ∧ v ∈ P) : ((matesOff F C u v).card : ℤ) = shared F C u := by
  have e : (star F u).filter (fun P => v ∉ P) = star F u := Finset.filter_true_of_mem fun P hP k => h ⟨P, (mem_star.1 hP).1, (mem_star.1 hP).2, k⟩
  rw [← card_mates, matesOff, mates, e]

theorem card_matesOff_listed (hx : IsRays x) (hF : ∀ P ∈ F, IsBasis x P) (hP : P ∈ F) (hu : u ∈ P) (hv : v ∈ P) (n : u ≠ v) : ((matesOff F C u v).card : ℤ) = weight F C u - inside C P := by
  have e : (star F u).filter (fun Q => v ∉ Q) = (star F u).erase P := by
    ext Q; rw [Finset.mem_filter, Finset.mem_erase, mem_star]
    refine ⟨fun h => ⟨fun k => h.2 (k ▸ hv), h.1⟩, fun h => ⟨h.2, fun k => h.1 (two_common hx (hF Q h.2.1) (hF P hP) n h.2.2 k hu hv)⟩⟩
  have s := card_mates F C u
  rw [mates, Finset.card_sigma, ← Finset.sum_erase_add _ _ (mem_star.2 ⟨hP, hu⟩), Nat.cast_add, card_mate hu] at s
  rw [matesOff, Finset.card_sigma, e, weight]; linarith

/-- A ray at a right angle to two rays of a base belongs to it. -/
theorem mem_of_orth (hx : IsRays x) (h : IsBasis x P) {w : V} (hu : u ∈ P) (hw : w ∈ P) (n : u ≠ w) (h1 : Orth x v u) (h2 : Orth x v w) : v ∈ P := by
  obtain ⟨p, q, pq, pu, qu, e⟩ := h.slots hu
  have hp : p ∈ P := by rw [e]; simp
  have hq : q ∈ P := by rw [e]; simp
  have k := hw; rw [e] at k; simp only [Finset.mem_insert, Finset.mem_singleton] at k
  rcases k with k | rfl | rfl
  · exact absurd k.symm n
  · rwa [normal_unique hx n h1 h2 (h.orth hq hu qu) (h.orth hq hp pq.symm)]
  · rwa [normal_unique hx n h1 h2 (h.orth hp hu pu) (h.orth hp hq pq)]

/-! ### The pairs -/

/-- Selected pairs that are different and not at a right angle. -/
noncomputable def oblique (x : V → E) (C : Finset V) : Finset (V × V) := C.offDiag.filter fun e => ¬Orth x e.1 e.2

theorem mem_oblique {e : V × V} : e ∈ oblique x C ↔ (e.1 ∈ C ∧ e.2 ∈ C ∧ e.1 ≠ e.2) ∧ ¬Orth x e.1 e.2 := by rw [oblique, Finset.mem_filter, Finset.mem_offDiag]

theorem mem_extra {e : V × V} : e ∈ extra x F ↔ (e.1 ∈ allRays F ∧ e.2 ∈ allRays F) ∧ Orth x e.1 e.2 ∧ ¬∃ P ∈ F, e.1 ∈ P ∧ e.2 ∈ P := by rw [extra, Finset.mem_filter, Finset.mem_product]
theorem mem_listed {e : V × V} : e ∈ listed F ↔ e.1 ≠ e.2 ∧ ∃ P ∈ F, e.1 ∈ P ∧ e.2 ∈ P := by
  rw [listed, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨-, P, hP, h1, h2⟩ := h; exact ⟨mem_allRays.2 ⟨P, hP, h1⟩, mem_allRays.2 ⟨P, hP, h2⟩⟩, h⟩⟩

theorem stars (hx : IsRays x) (hF : ∀ P ∈ F, IsBasis x P) (n : a ≠ b) (o : ¬Orth x a b) : TwoStars x a b (star F a) (star F b) :=
  ⟨hx, n, o, fun P hP => ⟨hF P (mem_star.1 hP).1, (mem_star.1 hP).2⟩, fun P hP => ⟨hF P (mem_star.1 hP).1, (mem_star.1 hP).2⟩⟩

theorem disjoint_pairs : Disjoint (extra x F) (listed F) := Finset.disjoint_left.2 fun _ h k => (mem_extra.1 h).2.2 (mem_listed.1 k).2

/-- **The ordinary contacts, counted by witnesses.** -/
theorem leaf (hx : IsRays x) (hF : ∀ P ∈ F, IsBasis x P) : ∑ e ∈ extra x F ∪ listed F, (matesOff F C e.1 e.2).card * (matesOff F C e.2 e.1).card ≤ ∑ e ∈ oblique x C, (inner x e.1 e.2 (star F e.1) (star F e.2)).card := by
  have orth : ∀ e ∈ extra x F ∪ listed F, Orth x e.1 e.2 := fun e he => by
    rcases Finset.mem_union.1 he with h | h
    · exact (mem_extra.1 h).2.1
    · obtain ⟨n, P, hP, h1, h2⟩ := mem_listed.1 h; exact (hF P hP).orth h1 h2 n
  simp only [← Finset.card_product]
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  -- what a member of the first set is
  have data : ∀ s ∈ (extra x F ∪ listed F).sigma fun e => matesOff F C e.1 e.2 ×ˢ matesOff F C e.2 e.1, Orth x s.1.1 s.1.2 ∧ (s.2.1.1 ∈ F ∧ s.1.1 ∈ s.2.1.1 ∧ s.1.2 ∉ s.2.1.1 ∧ s.2.1.2 ∈ s.2.1.1 ∧ s.2.1.2 ∈ C ∧ s.2.1.2 ≠ s.1.1) ∧
      (s.2.2.1 ∈ F ∧ s.1.2 ∈ s.2.2.1 ∧ s.1.1 ∉ s.2.2.1 ∧ s.2.2.2 ∈ s.2.2.1 ∧ s.2.2.2 ∈ C ∧ s.2.2.2 ≠ s.1.2) ∧ Disjoint s.2.1.1 s.2.2.1 := fun s hs => by
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hs
    obtain ⟨h2, h3⟩ := Finset.mem_product.1 h2
    simp only [matesOff, Finset.mem_sigma, Finset.mem_filter, mem_star, Finset.mem_erase, Finset.mem_inter] at h2 h3
    obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4, p5, p6⟩ := h2
    obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4, q5, q6⟩ := h3
    refine ⟨orth _ h1, ⟨p1, p2, p3, p5, p6, p4⟩, ⟨q1, q2, q3, q5, q6, q4⟩, Finset.disjoint_left.2 fun w hw hw' => p3 ?_⟩
    have wu : s.1.1 ≠ w := fun k => q3 (k ▸ hw')
    have wv : s.1.2 ≠ w := fun k => p3 (k ▸ hw)
    exact mem_of_orth hx (hF _ p1) p2 hw wu (orth_symm (orth _ h1)) ((hF _ q1).orth q2 hw' wv)
  refine Finset.card_le_card_of_injOn (fun s => ⟨(s.2.1.2, s.2.2.2), (s.2.1.1, s.2.2.1)⟩) (fun s hs => ?_) fun s hs s' hs' k => ?_
  · obtain ⟨o, ⟨p1, p2, p3, p4, p5, p6⟩, ⟨q1, q2, q3, q4, q5, q6⟩, d⟩ := data s hs
    have uni := fun {r t} (hr : r ∈ s.2.1.1) (ht : t ∈ s.2.2.1) (o' : Orth x r t) => one_contact hx (hF _ p1) (hF _ q1) d hr ht p2 q2 o' o
    refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨mem_oblique.2 ⟨⟨p5, q5, fun k => ?_⟩, fun o' => p6 (uni p4 q4 o').1⟩, ?_⟩)
    · exact Finset.disjoint_left.1 d p4 (show s.2.1.2 ∈ s.2.2.1 from (show s.2.1.2 = s.2.2.2 from k) ▸ q4)
    · exact mem_contacts.2 ⟨mem_ordinary.2 ⟨mem_star.2 ⟨p1, p4⟩, fun ⟨r, hr, o'⟩ => q6 (uni hr q4 o').2⟩, mem_ordinary.2 ⟨mem_star.2 ⟨q1, q4⟩, fun ⟨r, hr, o'⟩ => p6 (uni p4 hr (orth_symm o')).1⟩, d, _, p2, _, q2, o⟩
  · obtain ⟨o, ⟨p1, p2, -⟩, ⟨q1, q2, -⟩, d⟩ := data s hs
    obtain ⟨o', ⟨p1', p2', -⟩, ⟨q1', q2', -⟩, d'⟩ := data s' hs'
    obtain ⟨⟨u, v⟩, ⟨P, a⟩, ⟨Q, b⟩⟩ := s
    obtain ⟨⟨u', v'⟩, ⟨P', a'⟩, ⟨Q', b'⟩⟩ := s'
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at k
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := k
    obtain ⟨rfl, rfl⟩ := one_contact hx (hF _ p1) (hF _ q1) d p2 q2 p2' q2' o o'
    rfl

/-- Selected rays of the list at a right angle to `h`. -/
noncomputable def near (x : V → E) (F : Finset (Finset V)) (C : Finset V) (h : V) : Finset V := C.filter fun b => b ∈ allRays F ∧ Orth x b h
/-- The extra ones. -/
noncomputable def far (x : V → E) (F : Finset (Finset V)) (C : Finset V) (h : V) : Finset V := C.filter fun b => (h, b) ∈ extra x F

theorem card_near (hx : IsRays x) (hF : ∀ P ∈ F, IsBasis x P) {h : V} (hh : h ∈ allRays F) : ((near x F C h).card : ℤ) = shared F C h + (far x F C h).card := by
  rw [← card_mates]
  have e : near x F C h = (mates F C h).image (fun s => s.2) ∪ far x F C h := by
    ext b
    simp only [near, far, mates, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_sigma, mem_star, Finset.mem_erase, Finset.mem_inter]
    constructor
    · rintro ⟨h1, h2, o⟩
      by_cases k : ∃ P ∈ F, h ∈ P ∧ b ∈ P
      · obtain ⟨P, hP, k1, k2⟩ := k
        exact Or.inl ⟨⟨P, b⟩, ⟨⟨hP, k1⟩, hx.ne_of_orth o, k2, h1⟩, rfl⟩
      · exact Or.inr ⟨h1, mem_extra.2 ⟨⟨hh, h2⟩, orth_symm o, k⟩⟩
    · rintro (⟨⟨P, b'⟩, ⟨⟨hP, k1⟩, k2, k3, k4⟩, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨k4, mem_allRays.2 ⟨P, hP, k3⟩, (hF P hP).orth k3 k1 k2⟩
      · obtain ⟨⟨-, k1⟩, k2, -⟩ := mem_extra.1 h2; exact ⟨h1, k1, orth_symm k2⟩
  rw [e, Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Nat.cast_add]
  · rintro ⟨P, b⟩ h1 ⟨P', b'⟩ h2 (rfl : b = b')
    simp only [mates, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, mem_star, Finset.mem_erase, Finset.mem_inter] at h1 h2
    obtain rfl := two_common hx (hF P h1.1.1) (hF P' h2.1.1) h1.2.1 h1.2.2.1 h1.1.2 h2.2.2.1 h2.1.2
    rfl
  · refine Finset.disjoint_left.2 fun b h1 h2 => ?_
    obtain ⟨⟨P, b'⟩, m, rfl⟩ := Finset.mem_image.1 h1
    simp only [mates, Finset.mem_sigma, mem_star, Finset.mem_erase, Finset.mem_inter] at m
    exact (mem_extra.1 (Finset.mem_filter.1 h2).2).2.2 ⟨P, m.1.1, m.1.2, m.2.2.1⟩

/-- **The exceptional bases, counted by the common normal.** -/
theorem normals (hx : IsRays x) (hF : ∀ P ∈ F, IsBasis x P) : ∑ h ∈ allRays F, ∑ P ∈ star F h, ((P ∩ C).erase h).card * (near x F C h \ (P ∩ C).erase h).card ≤ ∑ e ∈ oblique x C, (exceptional x e.2 (star F e.1)).card := by
  simp only [← Finset.card_product]
  simp only [← Finset.card_sigma]
  have data : ∀ s ∈ (allRays F).sigma fun h => (star F h).sigma fun P => (P ∩ C).erase h ×ˢ (near x F C h \ (P ∩ C).erase h), s.2.1 ∈ F ∧ s.1 ∈ s.2.1 ∧ s.2.2.1 ∈ s.2.1 ∧ s.2.2.1 ∈ C ∧ s.2.2.1 ≠ s.1 ∧ s.2.2.2 ∈ C ∧ Orth x s.2.2.2 s.1 ∧ s.2.2.2 ∉ s.2.1 := fun s hs => by
    simp only [Finset.mem_sigma, Finset.mem_product, mem_star, Finset.mem_erase, Finset.mem_inter, Finset.mem_sdiff, near, Finset.mem_filter] at hs
    obtain ⟨-, ⟨h1, h2⟩, ⟨h3, h4, h5⟩, ⟨h6, -, h7⟩, h8⟩ := hs
    exact ⟨h1, h2, h4, h5, h3, h6, h7, fun k => h8 ⟨hx.ne_of_orth h7, k, h6⟩⟩
  refine Finset.card_le_card_of_injOn (fun s => ⟨(s.2.2.1, s.2.2.2), s.2.1⟩) (fun s hs => ?_) fun s hs s' hs' k => ?_
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := data s hs
    refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨mem_oblique.2 ⟨⟨h4, h6, fun k => h8 ((show s.2.2.1 = s.2.2.2 from k) ▸ h3)⟩, fun o => h8 (mem_of_orth hx (hF _ h1) h2 h3 h5.symm h7 (orth_symm o))⟩, ?_⟩)
    exact mem_exceptional.2 ⟨mem_star.2 ⟨h1, h3⟩, _, h2, orth_symm h7⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := data s hs
    obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩ := data s' hs'
    obtain ⟨h, P, a, b⟩ := s
    obtain ⟨h', P', a', b'⟩ := s'
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at k
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := k
    obtain rfl := normal_unique hx (fun k => h8 (show b ∈ P from (show a = b from k) ▸ h3)) ((hF P h1).orth h2 h3 h5.symm) (orth_symm h7) ((hF P h1).orth h2' h3' h5'.symm) (orth_symm h7')
    rfl

/-- In one base: the pairs of selected rays, by the third ray. -/
theorem third_sum (h : IsBasis x P) : ∑ u ∈ P, (inside C P - sel C u) * (inside C P - sel C u - 1) = inside C P * (inside C P - 1) := by
  have s1 : ∑ u ∈ P, sel C u = inside C P := by
    simp only [sel, inside, Finset.sum_boole, Finset.filter_mem_eq_inter]
  have s2 : ∀ u, sel C u * sel C u = sel C u := fun u => by unfold sel; split_ifs <;> simp
  have : ∀ u ∈ P, (inside C P - sel C u) * (inside C P - sel C u - 1) = inside C P * (inside C P - 1) + sel C u * (2 - 2 * inside C P) := fun u _ => by linear_combination s2 u
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, h.1, ← Finset.sum_mul, s1]; ring

/-- Sums over listed pairs, base by base. -/
theorem sum_listed (hx : IsRays x) (hF : ∀ P ∈ F, IsBasis x P) (f : V × V → ℤ) : ∑ e ∈ listed F, f e = ∑ P ∈ F, ∑ e ∈ (P ×ˢ P).filter fun e => e.1 ≠ e.2, f e := by
  have : listed F = F.biUnion fun P => (P ×ˢ P).filter fun e => e.1 ≠ e.2 := by
    ext e; rw [mem_listed]; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨n, P, hP, h1, h2⟩ => ⟨P, hP, ⟨h1, h2⟩, n⟩, fun ⟨P, hP, ⟨h1, h2⟩, n⟩ => ⟨n, P, hP, h1, h2⟩⟩
  rw [this, Finset.sum_biUnion]
  intro P hP Q hQ n
  refine Finset.disjoint_left.2 fun e h1 h2 => n ?_
  simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
  exact two_common hx (hF P hP) (hF Q hQ) h1.2 h1.1.1 h1.1.2 h2.1.1 h2.1.2

/-- The number of listed pairs inside `C`. -/
theorem card_inside (hx : IsRays x) (hF : ∀ P ∈ F, IsBasis x P) : (((listed F).filter fun e => e.1 ∈ C ∧ e.2 ∈ C).card : ℤ) = ∑ P ∈ F, inside C P * (inside C P - 1) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, sum_listed hx hF]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← Finset.sum_filter, Finset.filter_filter]
  have : (P ×ˢ P).filter (fun e => e.1 ≠ e.2 ∧ e.1 ∈ C ∧ e.2 ∈ C) = (P ∩ C).offDiag := by
    ext e; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_inter]; tauto
  rw [this]; simp only [Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), inside]; push_cast; ring

/-- The exceptional bases, in the notation of the statement. -/
theorem normals' (hx : IsRays x) (hF : ∀ P ∈ F, IsBasis x P) : ∑ h ∈ allRays F, shared F C h * (shared F C h - 1) + ∑ e ∈ extra x F, shared F C e.1 * sel C e.2 - ((listed F).filter fun e => e.1 ∈ C ∧ e.2 ∈ C).card
    ≤ ∑ e ∈ oblique x C, ((exceptional x e.2 (star F e.1)).card : ℤ) := by
  have n := normals (C := C) hx hF
  have n : ((∑ h ∈ allRays F, ∑ P ∈ star F h, ((P ∩ C).erase h).card * (near x F C h \ (P ∩ C).erase h).card : ℕ) : ℤ) ≤ ((∑ e ∈ oblique x C, (exceptional x e.2 (star F e.1)).card : ℕ) : ℤ) := by exact_mod_cast n
  rw [Nat.cast_sum, Nat.cast_sum] at n
  refine le_trans (le_of_eq ?_) n
  have one : ∀ h ∈ allRays F, ((∑ P ∈ star F h, ((P ∩ C).erase h).card * (near x F C h \ (P ∩ C).erase h).card : ℕ) : ℤ) =
      shared F C h * (shared F C h - 1) + shared F C h * (far x F C h).card - ∑ P ∈ star F h, (inside C P - sel C h) * (inside C P - sel C h - 1) := fun h hh => by
    have cn := card_near (C := C) hx hF hh
    have : ∀ P ∈ star F h, ((((P ∩ C).erase h).card * (near x F C h \ (P ∩ C).erase h).card : ℕ) : ℤ) = (inside C P - sel C h) * (shared F C h + (far x F C h).card - 1) - (inside C P - sel C h) * (inside C P - sel C h - 1) := fun P hP => by
      obtain ⟨hP, hu⟩ := mem_star.1 hP
      have sub : (P ∩ C).erase h ⊆ near x F C h := fun b hb => by
        simp only [Finset.mem_erase, Finset.mem_inter] at hb
        exact Finset.mem_filter.2 ⟨hb.2.2, mem_allRays.2 ⟨P, hP, hb.2.1⟩, (hF P hP).orth hb.2.1 hu hb.1⟩
      have c := Finset.card_sdiff_add_card_eq_card sub
      have c : ((near x F C h \ (P ∩ C).erase h).card : ℤ) = shared F C h + (far x F C h).card - (inside C P - sel C h) := by rw [← cn, ← card_mate hu, ← c]; push_cast; ring
      rw [Nat.cast_mul, card_mate hu, c]; ring
    rw [Nat.cast_sum, Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, show ∑ P ∈ star F h, (inside C P - sel C h) = shared F C h from rfl]; ring
  rw [Finset.sum_congr rfl one, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    -- the extra neighbours in `C`
    have : ∀ h ∈ allRays F, shared F C h * ((far x F C h).card : ℤ) = ∑ b ∈ allRays F, if (h, b) ∈ extra x F then shared F C h * sel C b else 0 := fun h _ => by
      have e : far x F C h = (allRays F).filter fun b => (h, b) ∈ extra x F ∧ b ∈ C := by
        ext b; simp only [far, Finset.mem_filter]
        exact ⟨fun k => ⟨(mem_extra.1 k.2).1.2, k.2, k.1⟩, fun k => ⟨k.2.2, k.2.1⟩⟩
      rw [e, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases k : (h, b) ∈ extra x F <;> by_cases k' : b ∈ C <;> simp [k, k', sel]
    rw [Finset.sum_congr rfl this, ← Finset.sum_product', ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e; rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun h => ⟨(mem_extra.1 h).1, h⟩, fun h => h.2⟩
  · rw [card_inside hx hF, ← Finset.sum_congr rfl fun P hP => third_sum (C := C) (hF P hP)]
    refine (Finset.sum_comm' fun h P => ?_).symm
    rw [mem_star, mem_allRays]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨⟨P, h2, h1⟩, h2, h1⟩⟩

/-! ### The sum -/

theorem pair_le (hx : IsRays x) (hF : ∀ P ∈ F, IsBasis x P) (hC : ∀ a ∈ C, 2 ≤ mult F a) {e : V × V} (he : e ∈ oblique x C) :
    ((inner x e.1 e.2 (star F e.1) (star F e.2)).card : ℤ) + (exceptional x e.2 (star F e.1)).card + (exceptional x e.1 (star F e.2)).card ≤ mult F e.1 + mult F e.2 - 1 := by
  obtain ⟨⟨h1, h2, n⟩, o⟩ := mem_oblique.1 he
  have t := stars hx hF n o
  have i := inner_le t
  have r1 := hC _ h1; have r2 := hC _ h2
  rw [mult_eq] at r1 r2 ⊢; rw [mult_eq]
  have c1 := card_ordinary (x := x) e.2 (star F e.1); have c2 := card_ordinary (x := x) e.1 (star F e.2)
  have e1 := exceptional_le t; have e2 := exceptional_le t.symm
  unfold cap at i
  omega

theorem weighted_bound : WeightedBound := by
  intro V x F C hx hF hC
  have CR : ∀ a ∈ C, a ∈ allRays F := fun a ha => by
    have := hC a ha
    obtain ⟨P, hP⟩ := Finset.card_pos.1 (show 0 < (star F a).card by rw [mult_eq] at this; omega)
    exact mem_allRays.2 ⟨P, mem_star.1 hP⟩
  -- 1. witnesses
  have l := leaf (C := C) hx hF
  have l : ((∑ e ∈ extra x F ∪ listed F, (matesOff F C e.1 e.2).card * (matesOff F C e.2 e.1).card : ℕ) : ℤ) ≤ ((∑ e ∈ oblique x C, (inner x e.1 e.2 (star F e.1) (star F e.2)).card : ℕ) : ℤ) := by exact_mod_cast l
  rw [Finset.sum_union disjoint_pairs, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum] at l
  have l1 : ∑ e ∈ extra x F, (((matesOff F C e.1 e.2).card * (matesOff F C e.2 e.1).card : ℕ) : ℤ) = ∑ e ∈ extra x F, shared F C e.1 * shared F C e.2 := Finset.sum_congr rfl fun e he => by
    have k := (mem_extra.1 he).2.2
    rw [Nat.cast_mul, card_matesOff_extra k, card_matesOff_extra fun ⟨P, hP, h1, h2⟩ => k ⟨P, hP, h2, h1⟩]
  have l2 : ∑ e ∈ listed F, (((matesOff F C e.1 e.2).card * (matesOff F C e.2 e.1).card : ℕ) : ℤ) = ∑ P ∈ F, ∑ e ∈ (P ×ˢ P).filter fun e => e.1 ≠ e.2, (weight F C e.1 - inside C P) * (weight F C e.2 - inside C P) := by
    rw [sum_listed hx hF]
    refine Finset.sum_congr rfl fun P hP => Finset.sum_congr rfl fun e he => ?_
    simp only [Finset.mem_filter, Finset.mem_product] at he
    rw [Nat.cast_mul, card_matesOff_listed hx hF hP he.1.1 he.1.2 he.2, card_matesOff_listed hx hF hP he.1.2 he.1.1 he.2.symm]
  rw [l1, l2] at l
  -- 2. exceptional bases, for both orders
  have n1 := normals' (C := C) hx hF
  have flip : ∑ e ∈ oblique x C, ((exceptional x e.1 (star F e.2)).card : ℤ) = ∑ e ∈ oblique x C, ((exceptional x e.2 (star F e.1)).card : ℤ) := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
    all_goals exact fun e he => by obtain ⟨⟨h1, h2, n⟩, o⟩ := mem_oblique.1 he; exact mem_oblique.2 ⟨⟨h2, h1, n.symm⟩, fun k => o (orth_symm k)⟩
  have flip' : ∑ e ∈ extra x F, shared F C e.2 * sel C e.1 = ∑ e ∈ extra x F, shared F C e.1 * sel C e.2 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
    all_goals exact fun e he => by obtain ⟨⟨h1, h2⟩, o, k⟩ := mem_extra.1 he; exact mem_extra.2 ⟨⟨h2, h1⟩, orth_symm o, fun ⟨P, hP, k1, k2⟩ => k ⟨P, hP, k2, k1⟩⟩
  -- 3. the pairs of selected rays
  have p := Finset.sum_le_sum fun e (he : e ∈ oblique x C) => pair_le hx hF hC he
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, flip] at p
  have split : ∀ f : V × V → ℤ, ∑ e ∈ C.offDiag, f e = ∑ e ∈ oblique x C, f e + ∑ e ∈ (listed F).filter (fun e => e.1 ∈ C ∧ e.2 ∈ C), f e + ∑ e ∈ extra x F, sel C e.1 * sel C e.2 * f e := fun f => by
    have x1 : ∑ e ∈ extra x F, sel C e.1 * sel C e.2 * f e = ∑ e ∈ (extra x F).filter (fun e => e.1 ∈ C ∧ e.2 ∈ C), f e := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ => ?_
      by_cases k : e.1 ∈ C <;> by_cases k' : e.2 ∈ C <;> simp [sel, k, k']
    rw [x1, ← Finset.sum_filter_not_add_sum_filter C.offDiag (fun e => Orth x e.1 e.2) f, add_assoc]
    congr 1
    rw [← Finset.sum_union (Finset.disjoint_filter_filter (disjoint_pairs (x := x)).symm)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union, mem_listed, mem_extra]
    constructor
    · rintro ⟨⟨h1, h2, n⟩, o⟩
      by_cases k : ∃ P ∈ F, e.1 ∈ P ∧ e.2 ∈ P
      · exact Or.inl ⟨⟨n, k⟩, h1, h2⟩
      · exact Or.inr ⟨⟨⟨CR _ h1, CR _ h2⟩, o, k⟩, h1, h2⟩
    · rintro (⟨⟨n, P, hP, k1, k2⟩, h1, h2⟩ | ⟨⟨-, o, -⟩, h1, h2⟩)
      · exact ⟨⟨h1, h2, n⟩, (hF P hP).orth k1 k2 n⟩
      · exact ⟨⟨h1, h2, hx.ne_of_orth o⟩, o⟩
  have off : ∑ e ∈ C.offDiag, (mult F e.1 + mult F e.2 - 1) = 2 * ((C.card - 1) * ∑ a ∈ C, mult F a) - C.card * (C.card - 1) := by
    have h1 : ∑ e ∈ C ×ˢ C, (mult F e.1 + mult F e.2 - 1) = ∑ e ∈ C.offDiag, (mult F e.1 + mult F e.2 - 1) + ∑ e ∈ C.diag, (mult F e.1 + mult F e.2 - 1) := by
      rw [← Finset.sum_union (Finset.disjoint_diag_offDiag C).symm, Finset.union_comm, Finset.diag_union_offDiag]
    rw [Finset.sum_product, Finset.sum_diag] at h1
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at h1 ⊢
    linear_combination -h1
  rw [← off, split]
  have s1 : ∑ e ∈ (listed F).filter (fun e => e.1 ∈ C ∧ e.2 ∈ C), (mult F e.1 + mult F e.2 - 1) = ∑ e ∈ (listed F).filter (fun e => e.1 ∈ C ∧ e.2 ∈ C), (mult F e.1 + mult F e.2 - 3) + 2 * ((listed F).filter fun e => e.1 ∈ C ∧ e.2 ∈ C).card := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have s2 : ∑ e ∈ extra x F, (weight F C e.1 * weight F C e.2 + (mult F e.1 + mult F e.2 - 2) * (sel C e.1 * sel C e.2)) = ∑ e ∈ extra x F, shared F C e.1 * shared F C e.2 + ∑ e ∈ extra x F, shared F C e.1 * sel C e.2 +
      ∑ e ∈ extra x F, shared F C e.2 * sel C e.1 + ∑ e ∈ extra x F, sel C e.1 * sel C e.2 * (mult F e.1 + mult F e.2 - 1) := by
    simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by unfold weight; ring
  rw [s1, s2, flip']
  linarith

end AcyclicContacts
