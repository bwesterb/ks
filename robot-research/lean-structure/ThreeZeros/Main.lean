import ThreeZeros.Small
import ThreeZeros.FiveAll
import NineRequired.General

/-!
# 000 at three independent rays: main theorems (math-model 056bt)  READ THIS

`Terminals x X Y Z`: three different rays, no two at a right angle.  `T`: any finite list of bases of the family; a base may miss all terminals, a terminal may be
in no base, and other bases of the family need not be listed.  `AllZero x T X Y Z`: 000 is possible.  No hypothesis is left: the searches of the text are certificates that
the kernel checks, and 027c is the finished theorem `NineRequired.exists_choice`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting StarsApart ThreeCentres

namespace ThreeZeros

variable {V : Type} {x : V → E} {X Y Z : V} {T : Finset (Finset V)}

/-! ### Two terminals: a common perpendicular is set to 1 -/

/-- **Any two rays can be 0 together with at most eight bases** (their common perpendicular, which need not be in the family, is prescribed at 1). -/
theorem two_zero (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (h8 : T.card ≤ 8) (n : Y ≠ Z) :
    ∃ c : Set V, NoRightAngle x c ∧ Y ∉ c ∧ Z ∉ c ∧ ∀ t ∈ T, ∃ a ∈ t, a ∈ c := by
  classical
  obtain ⟨p, p0, pY, pZ⟩ := TypeCosts.exists_normal (hx.ne_zero Y) (ray_ne hx n)
  by_cases h : ∃ v, ∃ r : ℝ, x v = r • p
  · obtain ⟨v, r, hv⟩ := h
    obtain ⟨c, h1, h2, h3⟩ := NineRequired.exists_choice_through hx v hT ((Finset.card_filter_le _ _).trans h8)
    have off : ∀ {W}, ⟪p, x W⟫_ℝ = 0 → W ∉ c := fun {W} o hW => by
      have o' : ⟪x v, x W⟫_ℝ = 0 := by rw [hv, real_inner_smul_left, o, mul_zero]
      by_cases e : v = W
      · subst e; exact hx.ne_zero v (inner_self_eq_zero.1 o')
      · exact h1 v h2 W hW e o'
    exact ⟨c, h1, off pY, off pZ, h3⟩
  · push Not at h
    let x' : Option V → E := fun o => o.elim p x
    have hx' : IsRays x' := by
      constructor
      · rintro (_ | v); exacts [p0, hx.ne_zero v]
      · rintro (_ | v) (_ | w) hvw r e
        · exact hvw rfl
        · exact h w r e
        · have e' : p = r • x v := e
          have r0 : r ≠ 0 := by rintro rfl; rw [zero_smul] at e'; exact p0 e'
          exact h v r⁻¹ (by rw [e', smul_smul, inv_mul_cancel₀ r0, one_smul])
        · exact hx.not_parallel v w (fun e => hvw (e ▸ rfl)) r e
    let T' : Finset (Finset (Option V)) := T.image fun t => t.map Function.Embedding.some
    obtain ⟨c, h1, h2, h3⟩ := NineRequired.exists_choice hx' (v := none) (F := T') (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      refine ⟨⟨?_, by rw [Finset.card_map]; exact (hT s hs).card_eq⟩, by simp⟩
      intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
      exact ⟨hab, StarsApart.base_orth (hT s hs) ha' hb' fun e => hab (e ▸ rfl)⟩) (Finset.card_image_le.trans h8)
    refine ⟨{v | some v ∈ c}, fun a ha b hb hab => h1 _ ha _ hb fun e => hab (Option.some_injective _ e), fun hY => h1 _ h2 _ hY (by simp) pY,
      fun hZ => h1 _ h2 _ hZ (by simp) pZ, fun t ht => ?_⟩
    obtain ⟨a, ha, hc⟩ := h3 _ (Finset.mem_image_of_mem _ ht)
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
    exact ⟨a', ha', hc⟩

/-- Rays in no base can be made 0. -/
theorem restrict {c : Set V} (h1 : NoRightAngle x c) (h2 : ∀ t ∈ T, ∃ a ∈ t, a ∈ c) :
    NoRightAngle x (c ∩ (covered T : Set V)) ∧ ∀ t ∈ T, ∃ a ∈ t, a ∈ c ∩ (covered T : Set V) :=
  ⟨fun a ha b hb n => h1 a ha.1 b hb.1 n, fun t ht => by
    obtain ⟨a, ha, hc⟩ := h2 t ht
    exact ⟨a, ha, hc, Finset.mem_coe.2 (mem_covered.2 ⟨t, ht, ha⟩)⟩⟩

/-- **A terminal in no base**: 000 is possible with at most eight bases. -/
theorem zero_of_uncovered (C : Terminals x X Y Z) (hT : ∀ t ∈ T, IsBase x t) (h8 : T.card ≤ 8) (h : X ∉ covered T ∨ Y ∉ covered T ∨ Z ∉ covered T) :
    AllZero x T X Y Z := by
  have key : ∀ {X Y Z : V}, Y ≠ Z → X ∉ covered T → AllZero x T X Y Z := fun n h => by
    obtain ⟨c, h1, h2, h3, h4⟩ := two_zero C.rays hT h8 n
    obtain ⟨k1, k2⟩ := restrict h1 h4
    exact ⟨_, k1, fun m => h (Finset.mem_coe.1 m.2), fun m => h2 m.1, fun m => h3 m.1, k2⟩
  rcases h with h | h | h
  · exact key C.neYZ h
  · exact (key C.neXZ.symm h).rot.rot
  · exact (key C.neXY h).rot

/-! ### Section 3: at most 13 rays -/

section Thirteen
open Check

theorem mem_trip {i j k n : ℕ} (hi : i < n) (hj : j < i) (hk : k < j) : [i, j, k] ∈ trip n :=
  List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩⟩

theorem exists_trip {a b c n : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ m ∈ trip n, (∀ i, i ∈ m ↔ i = a ∨ i = b ∨ i = c) ∧ ∀ p ∈ pairs m, p.1 ≠ p.2 := by
  have key : ∀ i j k : ℕ, i < n → j < i → k < j → [i, j, k] ∈ trip n ∧ ∀ p ∈ pairs [i, j, k], p.1 ≠ p.2 := fun i j k hi hj hk => by
    refine ⟨mem_trip hi hj hk, ?_⟩
    intro p hp
    simp only [pairs, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp only <;> omega
  rcases lt_or_gt_of_ne ab with h1 | h1 <;> rcases lt_or_gt_of_ne ac with h2 | h2 <;> rcases lt_or_gt_of_ne bc with h3 | h3
  · obtain ⟨h, h'⟩ := key c b a hc h3 h1; exact ⟨_, h, by intro i; simp; tauto, h'⟩
  · obtain ⟨h, h'⟩ := key b c a hb h3 h2; exact ⟨_, h, by intro i; simp; tauto, h'⟩
  · omega
  · obtain ⟨h, h'⟩ := key b a c hb h1 h2; exact ⟨_, h, by intro i; simp; tauto, h'⟩
  · obtain ⟨h, h'⟩ := key c a b hc h2 h1; exact ⟨_, h, by intro i; simp; tauto, h'⟩
  · omega
  · obtain ⟨h, h'⟩ := key a c b ha h2 h3; exact ⟨_, h, by intro i; simp; tauto, h'⟩
  · obtain ⟨h, h'⟩ := key a b c ha h1 h3; exact ⟨_, h, by intro i; simp, h'⟩

theorem Clear.ofAll {S : List Sys} (h : (S.all fun L => marksRun L (trip L.n) []) = true) : Clear S := fun L hL => marksRun_sound (List.all_eq_true.1 h L hL)

/-- **At most thirteen covered rays: 000 is possible**, for any list of bases, and also if all bases among the covered rays are required. -/
theorem zero_of_thirteen (C : Terminals x X Y Z) (hT : ∀ t ∈ T, IsBase x t) (h13 : (covered T).card ≤ 13) : AllZero x T X Y Z := by
  classical
  -- all bases that consist of covered rays
  set F : Finset (Finset V) := (covered T).powerset.filter (IsBase x) with hF
  have mF : ∀ {t}, t ∈ F ↔ t ⊆ covered T ∧ IsBase x t := by intro t; rw [hF, Finset.mem_filter, Finset.mem_powerset]
  have TF : T ⊆ F := fun t ht => mF.2 ⟨fun v hv => mem_covered.2 ⟨t, ht, hv⟩, hT t ht⟩
  have cF : covered F = covered T := by
    ext v; constructor
    · intro h; obtain ⟨t, ht, hv⟩ := mem_covered.1 h; exact (mF.1 ht).1 hv
    · intro h; obtain ⟨t, ht, hv⟩ := mem_covered.1 h; exact mem_covered.2 ⟨t, TF ht, hv⟩
  have bF : ∀ t ∈ F, IsBase x t := fun t ht => (mF.1 ht).2
  suffices h : AllZero x F X Y Z by
    obtain ⟨c, h1, h2, h3, h4, h5⟩ := h; exact ⟨c, h1, h2, h3, h4, fun t ht => h5 t (TF ht)⟩
  have adm : ∀ T' ⊆ F, ∀ L f, Check.Real 0 ∅ T' L f → small L = true := fun T' hT' L f R => by
    refine Nat.ble_eq_true_of_le ?_
    rw [← R.card, Finset.empty_union]
    refine (Finset.card_le_card fun v hv => ?_).trans h13
    obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.1 hv
    exact (mF.1 (hT' ht)).1 h
  have : Nonempty V := ⟨X⟩
  have c0 : Chain 0 ∅ F L0 0 := Chain.zero rfl
  have c1 := c0.step C.rays bF adm l1
  have c2 := c1.step C.rays bF adm l2
  have c3 := c2.step C.rays bF adm l3
  have c4 := c3.step C.rays bF adm l4
  have c5 := c4.step C.rays bF adm l5
  have c6 := c5.step C.rays bF adm l6
  have c7 := c6.step C.rays bF adm l7
  have c8 := c7.step C.rays bF adm l8
  have h7 : F.card ≤ 7 := by
    by_contra n
    obtain ⟨T', hT', h⟩ := Finset.exists_subset_card_eq (show 8 ≤ F.card by omega)
    obtain ⟨L, hL, -⟩ := c8 T' hT' h
    simp [L8] at hL
  have all : ∃ S, Clear S ∧ Chain 0 ∅ F S F.card := by
    have : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 ∨ F.card = 3 ∨ F.card = 4 ∨ F.card = 5 ∨ F.card = 6 ∨ F.card = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> rw [h]
    exacts [⟨_, Clear.ofAll (by decide +kernel), c0⟩, ⟨_, Clear.ofAll (by decide +kernel), c1⟩, ⟨_, Clear.ofAll (by decide +kernel), c2⟩, ⟨_, clear3, c3⟩,
      ⟨_, clear4, c4⟩, ⟨_, clear5, c5⟩, ⟨_, clear6, c6⟩, ⟨_, clear7, c7⟩]
  obtain ⟨S, hS, hc⟩ := all
  obtain ⟨L, hL, f, R⟩ := hc F le_rfl rfl
  by_contra no
  -- all terminals are covered
  have cov : ∀ W, W = X ∨ W = Y ∨ W = Z → ∃ i < L.n, f i = W := by
    intro W hW
    have : W ∈ covered F := by
      by_contra n
      refine no (zero_of_uncovered C bF (by omega) ?_)
      rcases hW with rfl | rfl | rfl
      exacts [Or.inl n, Or.inr (Or.inl n), Or.inr (Or.inr n)]
    obtain ⟨t, ht, h⟩ := mem_covered.1 this
    exact R.cov t ht W h
  obtain ⟨a, ha, eX⟩ := cov X (Or.inl rfl)
  obtain ⟨b, hb, eY⟩ := cov Y (Or.inr (Or.inl rfl))
  obtain ⟨c, hc, eZ⟩ := cov Z (Or.inr (Or.inr rfl))
  obtain ⟨m, hm, mm, mp⟩ := exists_trip ha hb hc (fun e => C.neXY (by rw [← eX, ← eY, e])) (fun e => C.neXZ (by rw [← eX, ← eZ, e]))
    (fun e => C.neYZ (by rw [← eY, ← eZ, e]))
  have h16 : L.n ≤ 16 := by have := Nat.le_of_ble_eq_true (adm F le_rfl L f R); omega
  have lt : ∀ i ∈ m, i < L.n := fun i hi => by rcases (mm i).1 hi with rfl | rfl | rfl <;> assumption
  have orth : ∀ i ∈ m, ∀ j ∈ m, i ≠ j → ⟪x (f i), x (f j)⟫_ℝ ≠ 0 := by
    intro i hi j hj n
    rcases (mm i).1 hi with rfl | rfl | rfl <;> rcases (mm j).1 hj with rfl | rfl | rfl <;>
      first | exact absurd rfl n | (rw [eX, eY]; exact C.XY) | (rw [eX, eZ]; exact C.XZ) | (rw [eY, eZ]; exact C.YZ) | (rw [eY, eX]; exact fun h => C.XY (StarsApart.sy h)) |
        (rw [eZ, eX]; exact fun h => C.XZ (StarsApart.sy h)) | (rw [eZ, eY]; exact fun h => C.YZ (StarsApart.sy h))
  rcases hS L hL m hm with h | h | h
  · -- two terminals in one base
    simp only [clash, List.any_eq_true, Bool.and_eq_true, tb_eq] at h
    obtain ⟨b', hb', p, hp, h1, h2⟩ := h
    have hp' := of_mem_pairs hp
    obtain ⟨t, -, -, -, o⟩ := R.inBase bF (lt _ hp'.1) (lt _ hp'.2) (mp p hp) ⟨b', hb', h1, h2⟩
    exact orth _ hp'.1 _ hp'.2 (mp p hp) o
  · -- three stars
    have C' : Centred x X Y Z F := ⟨C, bF, fun t ht => by
      obtain ⟨b', hb', e⟩ := R.mask t ht
      simp only [starAt, List.all_eq_true, List.any_eq_true, tb_eq] at h
      obtain ⟨i, hi, hbit⟩ := h b' hb'
      have := (e i (lt i hi)).1 hbit
      rcases (mm i).1 hi with rfl | rfl | rfl
      exacts [Or.inl (eX ▸ this), Or.inr (Or.inl (eY ▸ this)), Or.inr (Or.inr (eZ ▸ this))]⟩
    have h15 := (bounds C' no).2
    have : allRays F X Y Z ⊆ covered F := fun v hv => by
      have cv : ∀ i < L.n, f i ∈ covered F := fun i hi => mem_covered.2 ((R.used i hi).resolve_left (by omega))
      rcases mem_allRays.1 hv with rfl | rfl | rfl | h
      exacts [eX ▸ cv a ha, eY ▸ cv b hb, eZ ▸ cv c hc, mem_covered.2 h]
    have := Finset.card_le_card this
    rw [cF] at this
    omega
  · have fit := R.fits h16 C.rays bF (ms := m) (tg := []) (geo := true) (flag := true) (bud := 1000) orth (fun _ i hi j hj k hk ij ik jk o1 o2 o3 => by
        have fne : ∀ {i j}, i < L.n → j < L.n → i ≠ j → f i ≠ f j := fun hi hj n e => n (R.inj _ hi _ hj e)
        have cv : ∀ i < L.n, f i ∈ covered T := fun i hi => cF ▸ mem_covered.2 ((R.used i hi).resolve_left (by omega))
        refine ⟨{f i, f j, f k}, mF.2 ⟨?_, SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ⟨fne hi hj ij, o1⟩, ⟨fne hi hk ik, o2⟩, ⟨fne hj hk jk, o3⟩, rfl⟩⟩, by simp, by simp⟩
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        exacts [cv i hi, cv j hj, cv k hk]) (fun G hG => few_all h16 G hG)
    obtain ⟨s, h1, h2, -, h4⟩ := R.select (x := x) lt (h _ fit)
    have off : ∀ i ∈ m, f i ∉ s := fun i hi hs => by simpa using h2 i hi hs
    exact no ⟨s, h1, eX ▸ off a ((mm a).2 (Or.inl rfl)), eY ▸ off b ((mm b).2 (Or.inr (Or.inl rfl))), eZ ▸ off c ((mm c).2 (Or.inr (Or.inr rfl))), h4⟩

end Thirteen

theorem covered_le (hT : ∀ t ∈ T, IsBase x t) : (covered T).card ≤ 3 * T.card := by
  classical
  refine Finset.card_biUnion_le.trans ?_
  rw [Finset.sum_congr rfl fun t ht => show (id t).card = 3 from (hT t ht).card_eq, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **The two bounds**: to forbid 000 at three pairwise nonorthogonal rays, the listed bases must cover at least fourteen rays, and there must be at least five of them. -/
theorem lower_bounds (C : Terminals x X Y Z) (hT : ∀ t ∈ T, IsBase x t) (h : ¬AllZero x T X Y Z) : 14 ≤ (covered T).card ∧ 5 ≤ T.card := by
  have h1 : 14 ≤ (covered T).card := by by_contra n; exact h (zero_of_thirteen C hT (by omega))
  have := covered_le hT
  exact ⟨h1, by omega⟩

/-! ### Contacts between disjoint bases -/

/-- A ray at a right angle to two rays of a base is its third ray. -/
theorem mem_of_two (hx : IsRays x) {t : Finset V} (ht : IsBase x t) {a b d : V} (hb : b ∈ t) (hd : d ∈ t) (n : b ≠ d) (o : ⟪x a, x b⟫_ℝ = 0) (o' : ⟪x a, x d⟫_ℝ = 0) :
    a ∈ t := by
  obtain ⟨e, he, e1, e2, -⟩ := StarsApart.split ht hb hd n
  obtain ⟨r, -, hr⟩ := StarsApart.par (hx.ne_zero b) (hx.ne_zero d) (StarsApart.base_orth ht hb hd n) (hx.ne_zero e) (hx.ne_zero a) (StarsApart.base_orth ht he hb e1)
    (StarsApart.base_orth ht he hd e2) o o'
  exact eq_of_smul hx hr ▸ he

/-- **Two disjoint bases have at most one right angle between them.** -/
theorem one_between (hx : IsRays x) {s t : Finset V} (hs : IsBase x s) (ht : IsBase x t) (hd : Disjoint s t) {a a' b b' : V} (ha : a ∈ s) (ha' : a' ∈ s) (hb : b ∈ t)
    (hb' : b' ∈ t) (o : ⟪x a, x b⟫_ℝ = 0) (o' : ⟪x a', x b'⟫_ℝ = 0) : a = a' ∧ b = b' := by
  have dj : ∀ {v}, v ∈ s → v ∉ t := fun h => Finset.disjoint_left.1 hd h
  by_cases e : a = a'
  · subst e
    refine ⟨rfl, ?_⟩
    by_contra n
    exact dj ha (mem_of_two hx ht hb hb' n o o')
  · exfalso
    by_cases e' : b = b'
    · subst e'
      exact dj (mem_of_two hx hs ha ha' e (StarsApart.sy o) (StarsApart.sy o')) hb
    · obtain ⟨d, hdt, d1, d2, -⟩ := StarsApart.split ht hb hb' e'
      have P := ThreeTerminals.parseval (hx.ne_zero b) (hx.ne_zero b') (hx.ne_zero d) (StarsApart.base_orth ht hb hb' e') (StarsApart.base_orth ht hb hdt d1.symm)
        (StarsApart.base_orth ht hb' hdt d2.symm) (x a) (x a')
      rw [StarsApart.base_orth hs ha ha' e, o, o', zero_mul, mul_zero, zero_div, zero_div, zero_add, zero_add] at P
      have hdd : ⟪x d, x d⟫_ℝ ≠ 0 := fun h => hx.ne_zero d (inner_self_eq_zero.1 h)
      rcases mul_eq_zero.1 ((div_eq_zero_iff.1 P.symm).resolve_right hdd) with k | k
      · exact dj ha (mem_of_two hx ht hb hdt d1.symm o k)
      · exact dj ha' (mem_of_two hx ht hb' hdt d2.symm o' k)

/-- The number of extra pairs is at most the number of pairs of disjoint bases. -/
theorem extras_total [DecidableEq V] (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) :
    (extras x T ∅).ncard ≤ ((T.powersetCard 2).filter fun q => ∀ s ∈ q, ∀ t ∈ q, s ≠ t → Disjoint s t).card := by
  classical
  have ex : ∀ e ∈ extras x T ∅, ∃ a b : V, ∃ s ∈ T, ∃ t ∈ T, a ∈ s ∧ b ∈ t ∧ Disjoint s t ∧ ⟪x a, x b⟫_ℝ = 0 ∧ e = s(a, b) := by
    rintro e ⟨a, ha, b, hb, -, -, ab, o, no, rfl⟩
    obtain ⟨s, hs, as⟩ := mem_covered.1 ha
    obtain ⟨t, ht, bt⟩ := mem_covered.1 hb
    refine ⟨a, b, s, hs, t, ht, as, bt, Finset.disjoint_left.2 fun v vs vt => ?_, o, rfl⟩
    have va : v ≠ a := by rintro rfl; exact no t ht ⟨vt, bt⟩
    have vb : v ≠ b := by rintro rfl; exact no s hs ⟨as, vs⟩
    exact no s hs ⟨as, mem_of_two hx (hT s hs) as vs va.symm (StarsApart.sy o) (StarsApart.base_orth (hT t ht) bt vt vb.symm)⟩
  choose! a b s hs t ht as bt dj o ee using ex
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun e => ({s e, t e} : Finset (Finset V))) (fun e he => ?_) (fun e he e' he' q => ?_) (Finset.finite_toSet _)
  · have n : s e ≠ t e := fun h => Finset.disjoint_left.1 (dj e he) (as e he) (h ▸ as e he)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair n⟩, ?_⟩)
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      exacts [hs e he, (Finset.mem_singleton.1 hu) ▸ ht e he]
    · intro u hu v hv uv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      exacts [absurd rfl uv, dj e he, (dj e he).symm, absurd rfl uv]
  · simp only at q
    have h1 : s e = s e' ∨ s e = t e' := by have : s e ∈ ({s e', t e'} : Finset (Finset V)) := q ▸ Finset.mem_insert_self _ _; simpa using this
    have h2 : t e = s e' ∨ t e = t e' := by have : t e ∈ ({s e', t e'} : Finset (Finset V)) := q ▸ (by simp); simpa using this
    have n : s e ≠ t e := fun h => Finset.disjoint_left.1 (dj e he) (as e he) (h ▸ as e he)
    rw [ee e he, ee e' he']
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) n
    · obtain ⟨k1, k2⟩ := one_between hx (hT _ (hs e he)) (hT _ (ht e he)) (dj e he) (as e he) (h1 ▸ as e' he') (bt e he) (h2 ▸ bt e' he') (o e he) (o e' he')
      rw [k1, k2]
    · obtain ⟨k1, k2⟩ := one_between hx (hT _ (hs e he)) (hT _ (ht e he)) (dj e he) (as e he) (h1 ▸ bt e' he') (bt e he) (h2 ▸ as e' he') (o e he) (StarsApart.sy (o e' he'))
      rw [k1, k2]; exact Sym2.eq_swap
    · exact absurd (h1.trans h2.symm) n

/-! ### Section 4: exactly five bases -/

section Five
open Check

theorem count_covered (hT : ∀ t ∈ T, IsBase x t) : ∑ v ∈ covered T, (star T v).card = 3 * T.card := by
  classical
  have e : ∀ v, (star T v).card = ∑ t ∈ T, if v ∈ t then 1 else 0 := fun v => by
    rw [← Finset.card_filter]; exact congrArg Finset.card (by ext t; rw [mem_star, Finset.mem_filter])
  rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_comm, Finset.sum_congr rfl fun t ht => show _ = 3 from ?_, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← Finset.card_filter, ← (hT t ht).card_eq]
  congr 1; ext v; rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_covered.2 ⟨t, ht, h⟩, h⟩⟩

theorem star_pos {v : V} (h : v ∈ covered T) : 1 ≤ (star T v).card := by
  obtain ⟨t, ht, hv⟩ := mem_covered.1 h
  exact Finset.card_pos.2 ⟨t, mem_star.2 ⟨ht, hv⟩⟩

theorem five_ok [DecidableEq V] (C : Terminals x X Y Z) (hT : ∀ t ∈ T, IsBase x t) (h5 : T.card = 5) (h14 : 14 ≤ (covered T).card)
    (hc : X ∈ covered T ∧ Y ∈ covered T ∧ Z ∈ covered T) : ∀ T' ⊆ T, ∀ L f, Check.Real 3 {X, Y, Z} T' L f → five L = true := by
  intro T' hT' L f R
  have u : (covered T).card ≤ (covered T').card + 3 * (5 - T'.card) := by
    have e : covered T ⊆ covered T' ∪ covered (T \ T') := fun v hv => by
      obtain ⟨t, ht, h⟩ := mem_covered.1 hv
      by_cases k : t ∈ T'
      exacts [Finset.mem_union_left _ (mem_covered.2 ⟨t, k, h⟩), Finset.mem_union_right _ (mem_covered.2 ⟨t, Finset.mem_sdiff.2 ⟨ht, k⟩, h⟩)]
    have h1 := (Finset.card_le_card e).trans (Finset.card_union_le _ _)
    have h2 := covered_le (T := T \ T') (x := x) fun t ht => hT t (Finset.mem_sdiff.1 ht).1
    rw [Finset.card_sdiff_of_subset hT', h5] at h2
    omega
  have k5 : T'.card ≤ 5 := h5 ▸ Finset.card_le_card hT'
  have c3 := covered_le hT
  simp only [five, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq]
  refine ⟨⟨Nat.ble_eq_true_of_le ?_, Nat.ble_eq_true_of_le ?_⟩, fun b hb => ?_⟩
  · rw [← R.card]
    refine le_trans (Finset.card_le_card (t := covered T) fun v hv => ?_) (by omega)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion, id] at hv
    rcases hv with (rfl | rfl | rfl) | ⟨t, ht, h⟩
    exacts [hc.1, hc.2.1, hc.2.2, mem_covered.2 ⟨t, hT' ht, h⟩]
  · rw [R.len]
    have : (covered T').card ≤ (List.range L.n).countP (covers L) := by
      have e : covered T' ⊆ (((List.range L.n).filter (covers L)).toFinset).image f := fun v hv => by
        obtain ⟨t, ht, h⟩ := mem_covered.1 hv
        obtain ⟨i, hi, rfl⟩ := R.cov t ht v h
        obtain ⟨b, hb, e⟩ := R.mask t ht
        refine Finset.mem_image_of_mem _ (List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_range.2 hi, ?_⟩))
        simp only [covers, List.any_eq_true, tb_eq]
        exact ⟨b, hb, (e i hi).2 h⟩
      rw [List.countP_eq_length_filter]
      exact (Finset.card_le_card e).trans (Finset.card_image_le.trans (List.toFinset_card_le _))
    omega
  · obtain ⟨t, ht, e⟩ := R.base b hb
    have n := C.not_perp_mem (hT t (hT' ht))
    have lt : ∀ {i}, i < 3 → i < L.n := fun h => h.trans_le R.le
    have bit : ∀ i < 3, (b % 8).testBit i = b.testBit i := fun i hi => by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.testBit_mod_two_pow]; simp [hi]
    have key : ∀ r < 8, (r.testBit 0 && r.testBit 1) = false → (r.testBit 0 && r.testBit 2) = false → (r.testBit 1 && r.testBit 2) = false → Nat.ble r 2 = true ∨ r = 4 := by
      intro r hr; interval_cases r <;> decide
    have no : ∀ i < 3, ∀ j < 3, i ≠ j → ((b % 8).testBit i && (b % 8).testBit j) = false := fun i hi j hj nij => by
      rw [bit i hi, bit j hj, Bool.eq_false_iff]
      intro h
      rw [Bool.and_eq_true, e i (lt hi), e j (lt hj)] at h
      have a := R.mark i hi
      have b := R.mark j hj
      have nf : f i ≠ f j := fun e => nij (R.inj i (lt hi) j (lt hj) e)
      simp only [Finset.mem_insert, Finset.mem_singleton] at a b
      obtain ⟨h1, h2⟩ := h
      rcases a with a | a | a <;> rcases b with b | b | b <;> rw [a] at h1 nf <;> rw [b] at h2 nf <;>
        first | exact nf rfl | exact n.1 ⟨h1, h2⟩ | exact n.1 ⟨h2, h1⟩ | exact n.2.1 ⟨h1, h2⟩ | exact n.2.1 ⟨h2, h1⟩ | exact n.2.2 ⟨h1, h2⟩ | exact n.2.2 ⟨h2, h1⟩
    exact key _ (Nat.mod_lt _ (by norm_num)) (no 0 (by decide) 1 (by decide) (by decide)) (no 0 (by decide) 2 (by decide) (by decide)) (no 1 (by decide) 2 (by decide) (by decide))

/-- What a settled task gives. -/
theorem job_select [DecidableEq V] (C : Terminals x X Y Z) (hT : ∀ t ∈ T, IsBase x t) {L : Sys} {f : ℕ → V} (R : Check.Real 3 {X, Y, Z} T L f) (h16 : L.n ≤ 16)
    {tg : List ℕ} {flag : Bool} {u : ℕ}
    (hu : ∀ F : Finset (ℕ × ℕ), (∀ p ∈ F, Extra (fiveJob L tg flag u) (fun i => x (f i)) p) → F.card ≤ u) (h : Settled (fiveJob L tg flag u)) (_ht : ∀ i ∈ tg, i < 3) :
    ∃ c : Set V, NoRightAngle x c ∧ (∀ i < 3, f i ∈ c ↔ i ∈ tg) ∧ ∀ t ∈ T, ∃ a ∈ t, a ∈ c := by
  have lt : ∀ i ∈ [0, 1, 2], i < 3 := by decide
  have marks : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], i ≠ j → ⟪x (f i), x (f j)⟫_ℝ ≠ 0 := by
    intro i hi j hj n
    have a := R.mark i (lt i hi)
    have b := R.mark j (lt j hj)
    have n' : f i ≠ f j := fun e => n (R.inj i ((lt i hi).trans_le R.le) j ((lt j hj).trans_le R.le) e)
    simp only [Finset.mem_insert, Finset.mem_singleton] at a b
    rcases a with a | a | a <;> rcases b with b | b | b <;> rw [a, b] at n' ⊢ <;>
      first | exact absurd rfl n' | exact C.XY | exact C.XZ | exact C.YZ | exact fun h => C.XY (StarsApart.sy h) | exact fun h => C.XZ (StarsApart.sy h) |
        exact fun h => C.YZ (StarsApart.sy h)
  have F := R.fits h16 C.rays hT (ms := [0, 1, 2]) (tg := tg) (geo := false) (flag := flag) (bud := u) marks (by simp) hu
  obtain ⟨c, h1, h2, h3, h4⟩ := R.select (x := x) (fun i hi => (lt i hi).trans_le R.le) (h _ F)
  exact ⟨c, h1, fun i hi => ⟨h2 i (by interval_cases i <;> decide), h3 i⟩, h4⟩

theorem zero_of_select {f : ℕ → V} (hm : ∀ d ∈ ({X, Y, Z} : Set V), ∃ i < 3, f i = d)
    (h : ∃ c : Set V, NoRightAngle x c ∧ (∀ i < 3, f i ∈ c ↔ i ∈ ([] : List ℕ)) ∧ ∀ t ∈ T, ∃ a ∈ t, a ∈ c) : AllZero x T X Y Z := by
  obtain ⟨c, h1, h2, h3⟩ := h
  have no : ∀ d ∈ ({X, Y, Z} : Set V), d ∉ c := fun d hd hc => by
    obtain ⟨i, hi, rfl⟩ := hm d hd
    exact absurd ((h2 i hi).1 hc) (by simp)
  exact ⟨c, h1, no X (by simp), no Y (by simp), no Z (by simp), h3⟩

/-- Pairs of labels as pairs of rays. -/
theorem pairs_card {m : ℕ} {D : Finset V} {L : Sys} {f : ℕ → V} (R : Check.Real m D T L f) {F : Finset (ℕ × ℕ)} (hF : ∀ p ∈ F, p.1 < p.2 ∧ p.2 < L.n) {S : Set (Sym2 V)}
    (hS : S.Finite) (h : ∀ p ∈ F, s(f p.1, f p.2) ∈ S) : F.card ≤ S.ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun p : ℕ × ℕ => s(f p.1, f p.2)) (fun p hp => h p hp) ?_ hS
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hq e
  obtain ⟨p1, p2⟩ := hF _ hp
  obtain ⟨q1, q2⟩ := hF _ hq
  simp only at p1 p2 q1 q2
  rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [R.inj a (by omega) c (by omega) h1, R.inj b p2 d q2 h2]
  · have := R.inj a (by omega) d q2 h1
    have := R.inj b p2 c (by omega) h2
    omega

/-- **Five bases** that forbid 000: every terminal is covered; every other ray lies in at most one base; and either
* fifteen rays, five disjoint bases, at least nine extra pairs off the terminals, or
* fourteen rays, one terminal in exactly two bases, every other ray in at most one, at least eight extra pairs off the terminals.
At most one extra pair contains a terminal.  And every other string is possible. -/
theorem five_all (C : Terminals x X Y Z) (hT : ∀ t ∈ T, IsBase x t) (h : ¬AllZero x T X Y Z) (h5 : T.card = 5) :
    ((X ∈ covered T ∧ Y ∈ covered T ∧ Z ∈ covered T) ∧
      ((covered T).card = 15 ∧ (∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint s t) ∧ 9 ≤ (extras x T {X, Y, Z}).ncard ∨
        (covered T).card = 14 ∧ (∃ W, (W = X ∨ W = Y ∨ W = Z) ∧ (star T W).card = 2 ∧ ∀ v, v ≠ W → (star T v).card ≤ 1) ∧ 8 ≤ (extras x T {X, Y, Z}).ncard) ∧
      (extras x T ∅).ncard ≤ (extras x T {X, Y, Z}).ncard + 1) ∧
    ∀ p q r : Bool, 2 ≤ p.toNat + q.toNat + r.toNat → Possible x T X Y Z p q r := by
  classical
  have h14 := (lower_bounds C hT h).1
  have h15 := covered_le hT
  have hc : X ∈ covered T ∧ Y ∈ covered T ∧ Z ∈ covered T := by
    refine ⟨?_, ?_, ?_⟩ <;> by_contra n <;> refine h (zero_of_uncovered C hT (by omega) ?_)
    exacts [Or.inl n, Or.inr (Or.inl n), Or.inr (Or.inr n)]
  have adm := five_ok C hT h5 h14 hc
  have : Nonempty V := ⟨X⟩
  have ch : Chain 3 {X, Y, Z} T M5 5 := ((((((Chain.zero (centres_card C)).step C.rays hT adm m1).step C.rays hT adm m2).step C.rays hT adm m3).step C.rays hT adm m4).step
    C.rays hT adm m5)
  obtain ⟨L, hL, f, R⟩ := ch T le_rfl h5
  have hn : (covered T).card = L.n := by
    rw [← R.card]; congr 1; ext v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_covered, Finset.mem_biUnion, id]
    refine ⟨Or.inr, ?_⟩
    rintro ((rfl | rfl | rfl) | h)
    exacts [mem_covered.1 hc.1, mem_covered.1 hc.2.1, mem_covered.1 hc.2.2, h]
  have h16 : L.n ≤ 16 := by omega
  have lt3 : ∀ {i}, i < 3 → i < L.n := fun h => h.trans_le R.le
  have term : ∀ {v}, v ∈ ({X, Y, Z} : Finset V) ↔ v = X ∨ v = Y ∨ v = Z := by intro v; simp
  have hm : ∀ d ∈ ({X, Y, Z} : Set V), ∃ i < 3, f i = d := fun d hd => R.markAll d (term.2 (by simpa using hd))
  have notEasy : easy L ≠ true := by
    intro he
    rw [easy, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false] at he
    rcases he with ⟨i, hi, hci⟩ | he
    · have hi := List.mem_range.1 hi
      have : f i ∈ covered T := by rcases term.1 (R.mark i hi) with e | e | e <;> rw [e]; exacts [hc.1, hc.2.1, hc.2.2]
      obtain ⟨t, ht, hv⟩ := mem_covered.1 this
      obtain ⟨b, hb, e⟩ := R.mask t ht
      refine hci ?_
      simp only [covers, List.any_eq_true, tb_eq]
      exact ⟨b, hb, (e i (lt3 hi)).2 hv⟩
    · have C' : Centred x X Y Z T := ⟨C, hT, fun t ht => by
        obtain ⟨b, hb, e⟩ := R.mask t ht
        have := List.all_eq_true.1 he b hb
        rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, Nat.beq_eq] at this
        obtain ⟨i, hi⟩ := exists_bit this
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
        have m := (e i (lt3 hi.1)).1 hi.2
        rcases term.1 (R.mark i hi.1) with k | k | k <;> rw [k] at m
        exacts [Or.inl m, Or.inr (Or.inl m), Or.inr (Or.inr m)]⟩
      have := (bounds C' h).1
      omega
  rcases (results L hL).resolve_left notEasy with hs | ⟨hl, hs, hstr⟩
  · exact absurd (zero_of_select hm (job_select C hT R h16 (fun F hF => few_all h16 F hF) hs (by simp))) h
  have offd : ∀ {i}, i < L.n → isIn i [0, 1, 2] = false → f i ∉ ({X, Y, Z} : Finset V) := fun {i} hi h m => by
    obtain ⟨j, hj, e⟩ := R.markAll _ m
    obtain rfl := R.inj j (lt3 hj) i hi e
    rw [Bool.eq_false_iff] at h
    exact h (isIn_iff.2 (by interval_cases j <;> decide))
  -- lower bound for the extra pairs
  have few : ∀ {u}, Settled (fiveJob L [] false u) → u < (extras x T {X, Y, Z}).ncard := fun {u} hs => by
    by_contra n
    refine h (zero_of_select hm (job_select C hT R h16 (fun F hF => le_trans (R.extras_card fun p hp => ?_) (by simpa using not_lt.1 n)) hs (by simp)))
    obtain ⟨h1, h2, h3, h4, h5⟩ := hF p hp
    have h6 : isIn p.1 [0, 1, 2] = false ∧ isIn p.2 [0, 1, 2] = false := by
      revert h5
      unfold counts fiveJob
      cases isIn p.1 [0, 1, 2] <;> cases isIn p.2 [0, 1, 2] <;> simp
    exact ⟨h1, h2, h3, h4, offd (h1.trans h2) h6.1, offd h2 h6.2⟩
  have priv : ∀ v, v ∉ ({X, Y, Z} : Finset V) → (star T v).card ≤ 1 := fun v hv => by
    by_cases k : v ∈ covered T
    · obtain ⟨t, ht, hvt⟩ := mem_covered.1 k
      obtain ⟨i, hi, rfl⟩ := R.cov t ht v hvt
      have := List.all_eq_true.1 hl i (List.mem_range.2 hi)
      rw [Bool.or_eq_true] at this
      rcases this with k | k
      · exact absurd (R.mark i (Nat.le_of_ble_eq_true k)) hv
      · refine (R.star_le hi).trans ((le_of_eq ?_).trans (Nat.le_of_ble_eq_true k))
        congr 1; funext b; rw [tb_eq]
    · rw [Finset.card_eq_zero.2]; · omega
      rw [Finset.eq_empty_iff_forall_notMem]
      exact fun t ht => k (mem_covered.2 ⟨t, mem_star.1 ht⟩)
  have sum := count_covered hT
  have tot := extras_total C.rays hT
  have c10 : (T.powersetCard 2).card = 10 := by rw [Finset.card_powersetCard, h5]; rfl
  have struct : ((covered T).card = 15 ∧ (∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint s t) ∧ 9 ≤ (extras x T {X, Y, Z}).ncard ∨
      (covered T).card = 14 ∧ (∃ W, (W = X ∨ W = Y ∨ W = Z) ∧ (star T W).card = 2 ∧ ∀ v, v ≠ W → (star T v).card ≤ 1) ∧ 8 ≤ (extras x T {X, Y, Z}).ncard) ∧
      (extras x T ∅).ncard ≤ (extras x T {X, Y, Z}).ncard + 1 := by
    rcases hs with ⟨n14, hs⟩ | ⟨n15, hs⟩
    · have e8 := few hs
      -- a ray in two bases
      have ex : ∃ W ∈ covered T, 2 ≤ (star T W).card := by
        by_contra n
        push Not at n
        have := Finset.sum_le_card_nsmul (covered T) (fun v => (star T v).card) 1 fun v hv => by have := n v hv; omega
        rw [sum, smul_eq_mul] at this; omega
      obtain ⟨W, hW, h2⟩ := ex
      have low : ∀ S : Finset V, S ⊆ covered T → S.card ≤ ∑ v ∈ S, (star T v).card := fun S hS => by
        have := Finset.card_nsmul_le_sum S (fun v => (star T v).card) 1 fun v hv => star_pos (hS hv)
        simpa using this
      have s1 := Finset.add_sum_erase _ (fun v => (star T v).card) hW
      have s2 := low ((covered T).erase W) (Finset.erase_subset _ _)
      rw [Finset.card_erase_of_mem hW] at s2
      have two : (star T W).card = 2 := by omega
      refine ⟨Or.inr ⟨by omega, ⟨W, ?_, two, fun v hv => ?_⟩, by omega⟩, ?_⟩
      · rw [← term]; by_contra k; have := priv W k; omega
      · by_cases k : v ∈ covered T
        · have hv' : v ∈ (covered T).erase W := Finset.mem_erase.2 ⟨hv, k⟩
          have s3 := Finset.add_sum_erase _ (fun v => (star T v).card) hv'
          have s4 := low (((covered T).erase W).erase v) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
          rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hW] at s4
          omega
        · rw [Finset.card_eq_zero.2]; · omega
          rw [Finset.eq_empty_iff_forall_notMem]
          exact fun t ht => k (mem_covered.2 ⟨t, mem_star.1 ht⟩)
      · -- two bases meet, so at most nine pairs of disjoint bases
        obtain ⟨s, hs, t, ht, st⟩ := Finset.one_lt_card.1 (show 1 < (star T W).card by omega)
        have lt : ((T.powersetCard 2).filter fun q => ∀ s ∈ q, ∀ t ∈ q, s ≠ t → Disjoint s t).card < (T.powersetCard 2).card := by
          refine Finset.card_lt_card (Finset.filter_ssubset.2 ⟨{s, t}, Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair st⟩, fun k => ?_⟩)
          · intro u hu
            rcases Finset.mem_insert.1 hu with rfl | hu
            exacts [(mem_star.1 hs).1, (Finset.mem_singleton.1 hu) ▸ (mem_star.1 ht).1]
          · exact Finset.disjoint_left.1 (k s (by simp) t (by simp) st) (mem_star.1 hs).2 (mem_star.1 ht).2
        omega
    · have e9 := few hs
      have one : ∀ v ∈ covered T, (star T v).card = 1 := fun v hv => by
        have s1 := Finset.add_sum_erase _ (fun v => (star T v).card) hv
        have s2 := Finset.card_nsmul_le_sum ((covered T).erase v) (fun v => (star T v).card) 1 fun w hw => star_pos (Finset.mem_of_mem_erase hw)
        rw [Finset.card_erase_of_mem hv, smul_eq_mul, mul_one] at s2
        have := star_pos hv
        omega
      refine ⟨Or.inl ⟨by omega, fun s hs t ht st => Finset.disjoint_left.2 fun v vs vt => st ?_, by omega⟩, ?_⟩
      · exact Finset.card_le_one.1 (one v (mem_covered.2 ⟨s, hs, vs⟩)).le s (mem_star.2 ⟨hs, vs⟩) t (mem_star.2 ⟨ht, vt⟩)
      · have := Finset.card_filter_le (T.powersetCard 2) fun q => ∀ s ∈ q, ∀ t ∈ q, s ≠ t → Disjoint s t
        omega
  refine ⟨⟨hc, struct⟩, fun p q r hpqr => ?_⟩
  -- the strings with two or three 1s
  let val : V → Prop := fun v => v = X ∧ p = true ∨ v = Y ∧ q = true ∨ v = Z ∧ r = true
  have two : ∃ v w, val v ∧ val w ∧ v ≠ w ∧ v ∈ ({X, Y, Z} : Finset V) ∧ w ∈ ({X, Y, Z} : Finset V) := by
    cases p <;> cases q <;> cases r <;> simp at hpqr
    exacts [⟨Y, Z, by simp [val], by simp [val], C.neYZ, by simp, by simp⟩, ⟨X, Z, by simp [val], by simp [val], C.neXZ, by simp, by simp⟩,
      ⟨X, Y, by simp [val], by simp [val], C.neXY, by simp, by simp⟩, ⟨X, Y, by simp [val], by simp [val], C.neXY, by simp, by simp⟩]
  have choose_tg : ∃ tg ∈ [[0, 1], [0, 2], [1, 2], [0, 1, 2]], ∀ i < 3, (val (f i) ↔ i ∈ tg) := by
    have pick : ∀ tg ∈ [[0, 1], [0, 2], [1, 2], [0, 1, 2]], (val (f 0) ↔ 0 ∈ tg) → (val (f 1) ↔ 1 ∈ tg) → (val (f 2) ↔ 2 ∈ tg) → ∃ tg ∈ [[0, 1], [0, 2], [1, 2], [0, 1, 2]],
        ∀ i < 3, (val (f i) ↔ i ∈ tg) := fun tg h h0 h1 h2 => ⟨tg, h, fun i hi => by interval_cases i <;> assumption⟩
    obtain ⟨v, w, hv, hw, vw, mv, mw⟩ := two
    obtain ⟨i, hi, rfl⟩ := R.markAll v mv
    obtain ⟨j, hj, rfl⟩ := R.markAll w mw
    have ij : i ≠ j := fun e => vw (e ▸ rfl)
    by_cases v0 : val (f 0) <;> by_cases v1 : val (f 1) <;> by_cases v2 : val (f 2)
    · exact pick [0, 1, 2] (by decide) (by simp [v0]) (by simp [v1]) (by simp [v2])
    · exact pick [0, 1] (by decide) (by simp [v0]) (by simp [v1]) (by simp [v2])
    · exact pick [0, 2] (by decide) (by simp [v0]) (by simp [v1]) (by simp [v2])
    · exfalso; interval_cases i <;> interval_cases j <;> first | exact ij rfl | exact v1 hv | exact v2 hv | exact v1 hw | exact v2 hw
    · exact pick [1, 2] (by decide) (by simp [v0]) (by simp [v1]) (by simp [v2])
    · exfalso; interval_cases i <;> interval_cases j <;> first | exact ij rfl | exact v0 hv | exact v2 hv | exact v0 hw | exact v2 hw
    · exfalso; interval_cases i <;> interval_cases j <;> first | exact ij rfl | exact v0 hv | exact v1 hv | exact v0 hw | exact v1 hw
    · exfalso; interval_cases i <;> first | exact v0 hv | exact v1 hv | exact v2 hv
  obtain ⟨tg, htg, hval⟩ := choose_tg
  have ED : extras x T {X, Y, Z} ⊆ extras x T ∅ := by
    rintro e ⟨a, ha, b, hb, -, -, r⟩; exact ⟨a, ha, b, hb, by simp, by simp, r⟩
  obtain ⟨c, k1, k2, k3⟩ := job_select C hT R h16 (tg := tg) (flag := true) (u := 1) (fun F hF => by
      have e1 : (extras x T ∅ \ extras x T {X, Y, Z}).ncard ≤ 1 := by
        rw [Set.ncard_sdiff ED extras_finite]; have := struct.2; omega
      refine (pairs_card R (fun p hp => ⟨(hF p hp).1, (hF p hp).2.1⟩) (extras_finite.subset Set.sdiff_subset) fun p hp => ?_).trans e1
      obtain ⟨h1, h2, h3, h4, h5⟩ := hF p hp
      have h2 : p.2 < L.n := h2
      have cv : ∀ {i}, i < L.n → f i ∈ covered T := fun {i} hi => by
        rcases R.used i hi with k | k
        · rcases term.1 (R.mark i k) with e | e | e <;> rw [e]; exacts [hc.1, hc.2.1, hc.2.2]
        · exact mem_covered.2 k
      refine ⟨⟨f p.1, cv (h1.trans h2), f p.2, cv h2, by simp, by simp, fun e => ?_, h3, fun t ht k => ?_, rfl⟩, ?_⟩
      · have := R.inj _ (h1.trans h2) _ h2 e; omega
      · obtain ⟨b, hb, e⟩ := R.mask t ht
        exact h4 ⟨b, hb, (e _ (h1.trans h2)).2 k.1, (e _ h2).2 k.2⟩
      · have h6 : isIn p.1 [0, 1, 2] = true ∨ isIn p.2 [0, 1, 2] = true := by
          revert h5
          unfold counts fiveJob
          cases isIn p.1 [0, 1, 2] <;> cases isIn p.2 [0, 1, 2] <;> simp
        have lt : ∀ i ∈ [0, 1, 2], i < 3 := by decide
        rintro ⟨a, -, b, -, na, nb, -, -, -, e⟩
        have on : ∀ {i}, isIn i [0, 1, 2] = true → f i ∈ ({X, Y, Z} : Set V) := fun {i} h => by simpa using R.mark i (lt i (isIn_iff.1 h))
        rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h6 with h6 | h6
        exacts [na (e1 ▸ on h6), nb (e2 ▸ on h6), nb (e1 ▸ on h6), na (e2 ▸ on h6)]) (hstr tg htg)
    (fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at htg; rcases htg with rfl | rfl | rfl | rfl <;> simp at hi <;> omega)
  have fin : ∀ d ∈ ({X, Y, Z} : Set V), (d ∈ c ↔ val d) := fun d hd => by
    obtain ⟨i, hi, rfl⟩ := hm d hd
    rw [k2 i hi, hval i hi]
  refine ⟨c, k1, (fin X (by simp)).trans ?_, (fin Y (by simp)).trans ?_, (fin Z (by simp)).trans ?_, k3⟩
  · simp [val, C.neXY, C.neXZ]
  · simp [val, C.neXY.symm, C.neYZ]
  · simp [val, C.neXZ.symm, C.neYZ.symm]

end Five

/-- **The structure of a failure with five bases** (section 4 and the first table of the text). -/
theorem five_structure (C : Terminals x X Y Z) (hT : ∀ t ∈ T, IsBase x t) (h : ¬AllZero x T X Y Z) (h5 : T.card = 5) :
    (X ∈ covered T ∧ Y ∈ covered T ∧ Z ∈ covered T) ∧
      ((covered T).card = 15 ∧ (∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint s t) ∧ 9 ≤ (extras x T {X, Y, Z}).ncard ∨
        (covered T).card = 14 ∧ (∃ W, (W = X ∨ W = Y ∨ W = Z) ∧ (star T W).card = 2 ∧ ∀ v, v ≠ W → (star T v).card ≤ 1) ∧ 8 ≤ (extras x T {X, Y, Z}).ncard) ∧
      (extras x T ∅).ncard ≤ (extras x T {X, Y, Z}).ncard + 1 :=
  (five_all C hT h h5).1

/-- A string with one 1 (up to eight bases). -/
theorem one_one (C : Terminals x X Y Z) (hT : ∀ t ∈ T, IsBase x t) (h : ¬AllZero x T X Y Z) (h8 : T.card ≤ 8) :
    Possible x T X Y Z true false false ∧ Possible x T X Y Z false true false ∧ Possible x T X Y Z false false true := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, h1, h2, h3, h4⟩ := two_zero C.rays hT h8 C.neYZ
    exact ⟨c, h1, by simpa using by_contra fun n => h ⟨c, h1, n, h2, h3, h4⟩, by simpa using h2, by simpa using h3, h4⟩
  · obtain ⟨c, h1, h2, h3, h4⟩ := two_zero C.rays hT h8 C.neXZ
    exact ⟨c, h1, by simpa using h2, by simpa using by_contra fun n => h ⟨c, h1, h2, n, h3, h4⟩, by simpa using h3, h4⟩
  · obtain ⟨c, h1, h2, h3, h4⟩ := two_zero C.rays hT h8 C.neXY
    exact ⟨c, h1, by simpa using h2, by simpa using h3, by simpa using by_contra fun n => h ⟨c, h1, h2, h3, n, h4⟩, h4⟩

/-- **The seven other strings are automatic**: with five bases that forbid 000, exactly the strings other than 000 are possible. -/
theorem others_automatic (C : Terminals x X Y Z) (hT : ∀ t ∈ T, IsBase x t) (h : ¬AllZero x T X Y Z) (h5 : T.card = 5) (p q r : Bool) :
    Possible x T X Y Z p q r ↔ ¬(p = false ∧ q = false ∧ r = false) := by
  constructor
  · rintro ⟨c, h1, h2, h3, h4, h5⟩ ⟨rfl, rfl, rfl⟩
    exact h ⟨c, h1, by simpa using h2, by simpa using h3, by simpa using h4, h5⟩
  · intro n
    have one := one_one C hT h (by omega)
    have two := (five_all C hT h h5).2
    cases p <;> cases q <;> cases r
    exacts [absurd ⟨rfl, rfl, rfl⟩ n, one.2.2, one.2.1, two _ _ _ (by decide), one.1, two _ _ _ (by decide), two _ _ _ (by decide), two _ _ _ (by decide)]

end ThreeZeros
