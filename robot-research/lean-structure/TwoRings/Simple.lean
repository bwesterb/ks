import TwoRings.Cores

/-!
# Graphs of minimum degree three without two disjoint cycles

The direct proof that replaces Lovász's classification.  `no_simple`: a simple graph on at least seven points, all degrees at least
three, in which any two of certain points can be avoided by a cycle, has two disjoint cycles.
-/

open Classical Finset

namespace TwoRings

variable {W : Type*}

/-- A simple graph `S` on at least seven points with all degrees at least three and **no two disjoint cores**, in which a core avoids
any two points `y`, `z` such that `z` has degree at least 4, and `y` too or `y` is a neighbour of `z`. -/
structure Tight (μ : W → W → ℕ) (S : Finset W) : Prop where
  symm : ∀ a b, μ a b = μ b a
  loop : ∀ a, μ a a = 0
  simple : ∀ a b, μ a b ≤ 1
  three : ∀ v ∈ S, 3 ≤ deg μ S v
  seven : 7 ≤ S.card
  meet : ∀ X ⊆ S, ∀ Y ⊆ S, IsCore μ X → IsCore μ Y → ¬Disjoint X Y
  avoid : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → 4 ≤ deg μ S z → (4 ≤ deg μ S y ∨ 1 ≤ μ y z) → ∃ X ⊆ S, IsCore μ X ∧ y ∉ X ∧ z ∉ X

variable {μ : W → W → ℕ} {S : Finset W} {x y z u v w a b c d p t : W}

theorem isCore_triangle (hs : ∀ a b, μ a b = μ b a) (h0 : ∀ a, μ a a = 0) (h1 : 1 ≤ μ x y) (h2 : 1 ≤ μ x z) (h3 : 1 ≤ μ y z) :
    IsCore μ {x, y, z} := by
  have n1 : x ≠ y := by rintro rfl; rw [h0] at h1; omega
  have n2 : x ≠ z := by rintro rfl; rw [h0] at h2; omega
  have n3 : y ≠ z := by rintro rfl; rw [h0] at h3; omega
  refine ⟨⟨x, by simp⟩, fun v hv => ?_⟩
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact two_le_deg (a := y) (b := z) (by simp) (by simp) n3 h1 h2
  · exact two_le_deg (a := x) (b := z) (by simp) (by simp) n2 (by rw [hs]; exact h1) h3
  · exact two_le_deg (a := x) (b := y) (by simp) (by simp) n1 (by rw [hs]; exact h2) (by rw [hs]; exact h3)

theorem isCore_square (hs : ∀ a b, μ a b = μ b a) (hac : a ≠ c) (hbd : b ≠ d) (h1 : 1 ≤ μ a b) (h2 : 1 ≤ μ b c) (h3 : 1 ≤ μ c d)
    (h4 : 1 ≤ μ d a) : IsCore μ {a, b, c, d} := by
  refine ⟨⟨a, by simp⟩, fun v hv => ?_⟩
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact two_le_deg (a := b) (b := d) (by simp) (by simp) hbd h1 (by rw [hs]; exact h4)
  · exact two_le_deg (a := a) (b := c) (by simp) (by simp) hac (by rw [hs]; exact h1) h2
  · exact two_le_deg (a := b) (b := d) (by simp) (by simp) hbd (by rw [hs]; exact h2) h3
  · exact two_le_deg (a := a) (b := c) (by simp) (by simp) hac h4 (by rw [hs]; exact h3)

namespace Tight

variable (T : Tight μ S)
include T

theorem ne (h : 1 ≤ μ a b) : a ≠ b := by rintro rfl; rw [T.loop] at h; omega

theorem adj_symm (h : 1 ≤ μ a b) : 1 ≤ μ b a := by rw [T.symm]; exact h

theorem disj {X Y : Finset W} (hX : X ⊆ S) (hY : Y ⊆ S) (cX : IsCore μ X) (cY : IsCore μ Y) (h : ∀ v ∈ X, v ∉ Y) : False :=
  T.meet X hX Y hY cX cY (disjoint_left.2 h)

/-- A set that is disjoint from a core has no core. -/
theorem rest {X F : Finset W} (hX : X ⊆ S) (cX : IsCore μ X) (hF : F ⊆ S) (h : ∀ v ∈ X, v ∉ F) : NoCore μ F := fun _ hY cY =>
  T.disj hX (hY.trans hF) cX cY fun v hv hv' => h v hv (hY hv')

/-! ### With a triangle -/

/-- The points outside a triangle. -/
theorem rest3 (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (h1 : 1 ≤ μ x y) (h2 : 1 ≤ μ x z) (h3 : 1 ≤ μ y z) :
    NoCore μ (S \ {x, y, z}) :=
  T.rest (X := {x, y, z}) (by simp [insert_subset_iff, hx, hy, hz]) (isCore_triangle T.symm T.loop h1 h2 h3) sdiff_subset
    fun v hv hv' => (mem_sdiff.1 hv').2 hv

theorem deg3 (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (h1 : 1 ≤ μ x y) (h2 : 1 ≤ μ x z) (h3 : 1 ≤ μ y z) (v : W) :
    deg μ S v = deg μ (S \ {x, y, z}) v + μ v x + μ v y + μ v z := by
  have n1 := T.ne h1
  have n2 := T.ne h2
  have n3 := T.ne h3
  have hsub : ({x, y, z} : Finset W) ⊆ S := by simp [insert_subset_iff, hx, hy, hz]
  unfold deg
  rw [← sum_sdiff hsub, sum_insert (by simp [n1, n2]), sum_insert (by simp [n3]), sum_singleton]
  ring

theorem card3 (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    4 ≤ (S \ {x, y, z}).card := by
  have hsub : ({x, y, z} : Finset W) ⊆ S := by simp [insert_subset_iff, hx, hy, hz]
  have := card_sdiff_add_card_eq_card hsub
  have := card_le_three (a := x) (b := y) (c := z)
  have := T.seven
  omega

/-- **Every point of a triangle has degree at least four.** -/
theorem tri4 (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (h1 : 1 ≤ μ x y) (h2 : 1 ≤ μ x z) (h3 : 1 ≤ μ y z) : 4 ≤ deg μ S x := by
  set F := S \ {x, y, z} with hF
  have nF : NoCore μ F := T.rest3 hx hy hz h1 h2 h3
  have dg := T.deg3 hx hy hz h1 h2 h3
  rw [← hF] at dg
  have xF : x ∉ F := by simp [hF]
  have hc := T.card3 hx hy hz
  rw [← hF] at hc
  have sF : F ⊆ S := sdiff_subset
  -- a core in `F + x` is enough
  suffices h : ∃ X ⊆ insert x F, IsCore μ X by
    obtain ⟨X, hX, cX⟩ := h
    have hxX : x ∈ X := by
      by_contra hn
      exact nF X (fun v hv => (mem_insert.1 (hX hv)).resolve_left fun e => hn (e ▸ hv)) cX
    have h4 := (cX.two x hxX).trans (deg_mono hX x)
    rw [deg_insert xF, T.loop] at h4
    have := dg x
    rw [T.loop] at this
    omega
  have key : ∀ y' z', y' ∈ S → z' ∈ S → y' ≠ z' → 1 ≤ μ y' z' → 4 ≤ deg μ S z' → (∀ v ∈ S, v ≠ y' → v ≠ z' → v ∈ insert x F) →
      ∃ X ⊆ insert x F, IsCore μ X := by
    intro y' z' hy' hz' hne hyz h4 hsub
    obtain ⟨X, hX, cX, n1, n2⟩ := T.avoid y' hy' z' hz' hne h4 (.inr hyz)
    exact ⟨X, fun v hv => hsub v (hX hv) (fun e => n1 (e ▸ hv)) fun e => n2 (e ▸ hv), cX⟩
  have mF : ∀ v ∈ S, v ≠ y → v ≠ z → v ∈ insert x F := fun v hv a1 a2 => by
    by_cases e : v = x
    · simp [e]
    · simp [hF, hv, a1, a2, e]
  by_cases z4 : 4 ≤ deg μ S z
  · exact key y z hy hz (T.ne h3) h3 z4 mF
  by_cases y4 : 4 ≤ deg μ S y
  · exact key z y hz hy (T.ne h3).symm (T.adj_symm h3) y4 fun v hv a1 a2 => mF v hv a2 a1
  -- both `y` and `z` have degree three: `F + x` is a core
  have dy : deg μ F y ≤ 1 := by
    have := dg y; have := T.adj_symm h1; rw [T.loop y] at *; omega
  have dz : deg μ F z ≤ 1 := by
    have := dg z; have := T.adj_symm h2; have := T.adj_symm h3; rw [T.loop z] at *; omega
  have nob : ∀ v ∈ F, ∀ w ∈ F, v ≠ w → deg μ F v ≤ 1 → deg μ F w ≤ 1 → ¬(1 ≤ μ v y ∧ 1 ≤ μ v z) := by
    rintro v hv w hw hvw lv lw ⟨a1, a2⟩
    have e1 := dg w
    have e2 := T.three w (sF hw)
    have e3 := T.simple w x
    rcases (by omega : 1 ≤ μ w y ∨ 1 ≤ μ w z) with a3 | a3
    · have := two_le_deg hv hw hvw (T.adj_symm a1) (T.adj_symm a3); omega
    · have := two_le_deg hv hw hvw (T.adj_symm a2) (T.adj_symm a3); omega
  have second : ∀ v ∈ F, ∃ w ∈ F, w ≠ v ∧ deg μ F w ≤ 1 := fun v hv => nF.second T.symm T.loop hv fun e => by
    rw [e, card_singleton] at hc; omega
  have lowx : ∀ v ∈ F, deg μ F v ≤ 1 → 1 ≤ μ v x := fun v hv lv => by
    obtain ⟨w, hw, hwv, lw⟩ := second v hv
    have := nob v hv w hw hwv.symm lv lw
    have e1 := dg v
    have e2 := T.three v (sF hv)
    have := T.simple v y
    have := T.simple v z
    omega
  refine ⟨insert x F, Subset.rfl, ⟨x, mem_insert_self _ _⟩, fun v hv => ?_⟩
  rw [deg_insert xF]
  rcases mem_insert.1 hv with rfl | hv
  · obtain ⟨u, hu, lu⟩ := nF.low Subset.rfl (card_pos.1 (by omega))
    obtain ⟨w, hw, hwu, lw⟩ := second u hu
    have := two_le_deg hu hw hwu.symm (T.adj_symm (lowx u hu lu)) (T.adj_symm (lowx w hw lw))
    omega
  · by_cases lv : deg μ F v ≤ 1
    · have e1 := lowx v hv lv
      have : 1 ≤ deg μ F v := by
        by_contra h0
        obtain ⟨w, hw, hwv, lw⟩ := second v hv
        have := nob v hv w hw hwv.symm lv lw
        have e1 := dg v
        have e2 := T.three v (sF hv)
        have := T.simple v x
        have := T.simple v y
        have := T.simple v z
        omega
      omega
    · omega

/-- **There is no triangle.** -/
theorem no_triangle (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (h1 : 1 ≤ μ x y) (h2 : 1 ≤ μ x z) (h3 : 1 ≤ μ y z) : False := by
  set F := S \ {x, y, z} with hF
  have nF : NoCore μ F := T.rest3 hx hy hz h1 h2 h3
  have dg := T.deg3 hx hy hz h1 h2 h3
  rw [← hF] at dg
  have hc := T.card3 hx hy hz
  rw [← hF] at hc
  have sF : F ⊆ S := sdiff_subset
  have nm : ∀ v ∈ F, v ≠ x ∧ v ≠ y ∧ v ≠ z := fun v hv => by simpa [hF] using (mem_sdiff.1 hv).2
  have sy := T.symm
  -- a point of degree at most one outside is linked to `x`, `y` and `z`
  have low : ∀ v ∈ F, deg μ F v ≤ 1 → 1 ≤ μ v x ∧ 1 ≤ μ v y ∧ 1 ≤ μ v z ∧ deg μ F v = 1 := fun v hv lv => by
    have e1 := dg v
    have e2 := T.three v (sF hv)
    have a1 := T.simple v x
    have a2 := T.simple v y
    have a3 := T.simple v z
    have : 4 ≤ deg μ S v := by
      by_cases k1 : 1 ≤ μ v x
      · by_cases k2 : 1 ≤ μ v y
        · exact T.tri4 (sF hv) hx hy k1 k2 h1
        · exact T.tri4 (sF hv) hx hz k1 (by omega) h2
      · exact T.tri4 (sF hv) hy hz (by omega) (by omega) h3
    omega
  -- three such points, two of them linked: two disjoint triangles
  have three : ∀ u ∈ F, ∀ v ∈ F, ∀ w ∈ F, w ≠ u → w ≠ v → deg μ F u ≤ 1 → deg μ F v ≤ 1 → deg μ F w ≤ 1 → ¬1 ≤ μ u v := by
    intro u hu v hv w hw wu wv lu lv lw huv
    refine T.disj (X := {x, u, v}) (Y := {y, z, w}) ?_ ?_ (isCore_triangle sy T.loop (T.adj_symm (low u hu lu).1)
      (T.adj_symm (low v hv lv).1) huv) (isCore_triangle sy T.loop h3 (T.adj_symm (low w hw lw).2.1)
      (T.adj_symm (low w hw lw).2.2.1)) ?_
    · simp [insert_subset_iff, hx, sF hu, sF hv]
    · simp [insert_subset_iff, hy, hz, sF hw]
    · have := T.ne h1; have := T.ne h2; have := nm u hu; have := nm v hv; have := nm w hw
      simp only [mem_insert, mem_singleton]
      rintro k (rfl | rfl | rfl) <;> grind
  obtain ⟨u, hu, lu⟩ := nF.low Subset.rfl (card_pos.1 (by omega))
  obtain ⟨v, hv, hvu, lv⟩ := nF.second sy T.loop hu fun e => by rw [e, card_singleton] at hc; omega
  obtain ⟨p, hp, hup⟩ := exists_of_deg (μ := μ) (X := F) (v := u) (by have := (low u hu lu).2.2.2; omega)
  have only : ∀ w ∈ F, w ≠ p → μ w u = 0 := fun w hw hwp => by
    by_contra h0
    have := two_le_deg (μ := μ) hw hp hwp (v := u) (by rw [sy]; omega) hup
    omega
  have pu : p ≠ u := (T.ne hup).symm
  have er : ∀ w, deg μ (F.erase u) w + μ w u = deg μ F w := fun w => deg_erase hu w
  by_cases hpv : p = v
  · subst hpv
    -- a third point of degree at most one
    have hne : ((F.erase u).erase p).Nonempty := card_pos.1 (by
      have := card_erase_add_one hu
      have := card_erase_add_one (mem_erase.2 ⟨pu, hp⟩)
      omega)
    obtain ⟨w, hw, lw⟩ := nF.low ((erase_subset _ _).trans (erase_subset _ _)) hne
    simp only [mem_erase] at hw
    have e1 := er w
    have e2 := deg_erase (μ := μ) (mem_erase.2 ⟨pu, hp⟩) w
    have e3 := only w hw.2.2 hw.1
    have e4 : μ w p = 0 := by
      by_contra h0
      have := two_le_deg (μ := μ) hw.2.2 hu hw.2.1 (v := p) (by rw [sy]; omega) (T.adj_symm hup)
      omega
    exact three u hu p hp w hw.2.2 hw.2.1 hw.1 lu lv (by omega) hup
  have lp : 2 ≤ deg μ F p := by
    by_contra hn
    exact three u hu p hp v hv hvu (fun e => hpv e.symm) lu (by omega) lv hup
  -- a core in `F - u + t` is disjoint from the triangle of `u` with the two others
  have fin : ∀ t, (t = x ∨ t = y ∨ t = z) → (∃ w ∈ F, w ≠ u ∧ w ≠ v ∧ 1 ≤ μ w t) → (1 ≤ μ p t ∨ 3 ≤ deg μ F p) → False := by
    rintro t ht ⟨w, hw, hwu, hwv, hwt⟩ hpt
    have tF : t ∉ F := fun h => by have := nm t h; tauto
    have tE : t ∉ F.erase u := fun h => tF (mem_of_mem_erase h)
    have tS : t ∈ S := by rcases ht with rfl | rfl | rfl <;> assumption
    have lt : ∀ w ∈ F, deg μ F w ≤ 1 → 1 ≤ μ w t := fun w hw lw => by
      have := low w hw lw; rcases ht with rfl | rfl | rfl <;> tauto
    have cY : IsCore μ (insert t (F.erase u)) := by
      refine ⟨⟨t, mem_insert_self _ _⟩, fun q hq => ?_⟩
      rw [deg_insert tE]
      rcases mem_insert.1 hq with rfl | hq
      · have := two_le_deg (μ := μ) (mem_erase.2 ⟨hwu, hw⟩) (mem_erase.2 ⟨hvu, hv⟩) hwv (T.adj_symm hwt) (T.adj_symm (lt v hv lv))
        omega
      · have hqF := mem_of_mem_erase hq
        have e1 := er q
        by_cases hqp : q = p
        · subst hqp; have := T.simple q u; omega
        · have e2 := only q hqF hqp
          by_cases lq : deg μ F q ≤ 1
          · have := lt q hqF lq; have := low q hqF lq; omega
          · omega
    have sY : insert t (F.erase u) ⊆ S := insert_subset tS ((erase_subset _ _).trans sF)
    have nu := nm u hu
    have lu' := low u hu lu
    have t1 := T.ne h1
    have t2 := T.ne h2
    have t3 := T.ne h3
    rcases ht with rfl | rfl | rfl
    · refine T.disj ?_ sY (isCore_triangle sy T.loop lu'.2.1 lu'.2.2.1 h3) cY ?_
      · simp [insert_subset_iff, sF hu, *]
      · simp only [mem_insert, mem_singleton]
        rintro k (rfl | rfl | rfl) <;> grind
    · refine T.disj ?_ sY (isCore_triangle sy T.loop lu'.1 lu'.2.2.1 h2) cY ?_
      · simp [insert_subset_iff, sF hu, *]
      · simp only [mem_insert, mem_singleton]
        rintro k (rfl | rfl | rfl) <;> grind
    · refine T.disj ?_ sY (isCore_triangle sy T.loop lu'.1 lu'.2.1 h1) cY ?_
      · simp [insert_subset_iff, sF hu, *]
      · simp only [mem_insert, mem_singleton]
        rintro k (rfl | rfl | rfl) <;> grind
  by_cases hpt : 1 ≤ μ p x ∨ 1 ≤ μ p y ∨ 1 ≤ μ p z
  · rcases hpt with h | h | h
    · exact fin x (by simp) ⟨p, hp, pu, hpv, h⟩ (.inl h)
    · exact fin y (by simp) ⟨p, hp, pu, hpv, h⟩ (.inl h)
    · exact fin z (by simp) ⟨p, hp, pu, hpv, h⟩ (.inl h)
  · have p3 : 3 ≤ deg μ F p := by have := dg p; have := T.three p (sF hp); omega
    obtain ⟨w, hw, hwv, lw⟩ := (nF.mono (erase_subset u F)).second sy T.loop (mem_erase.2 ⟨hvu, hv⟩) fun e => by
      have := mem_erase.2 ⟨pu, hp⟩
      rw [e, mem_singleton] at this
      exact hpv this
    have hwF := mem_of_mem_erase hw
    have hwp : w ≠ p := by rintro rfl; have := er w; have := T.simple w u; omega
    have := er w
    have := only w hwF hwp
    exact fin x (by simp) ⟨w, hwF, ne_of_mem_erase hw, hwv, (low w hwF (by omega)).1⟩ (.inr p3)

/-! ### Without a triangle -/

/-- **There is no such graph.** -/
theorem absurd : False := by
  have sy := T.symm
  have cS : IsCore μ S := ⟨card_pos.1 (by have := T.seven; omega), fun v hv => by have := T.three v hv; omega⟩
  -- a smallest core
  obtain ⟨C, hC, hmin⟩ := exists_min_image (S.powerset.filter (IsCore μ)) card ⟨S, by simp [cS]⟩
  simp only [mem_filter, mem_powerset] at hC hmin
  obtain ⟨CS, cC⟩ := hC
  have dC := min_core_deg sy cC (fun Y hY cY => hmin Y ⟨hY.trans CS, cY⟩) T.loop T.simple
  set F := S \ C with hF
  have sF : F ⊆ S := sdiff_subset
  have nF : NoCore μ F := T.rest CS cC sF fun v hv hv' => (mem_sdiff.1 hv').2 hv
  have dg : ∀ v, deg μ S v = deg μ F v + deg μ C v := fun v => by unfold deg; rw [← sum_sdiff CS]
  have nC : ∀ v ∈ F, v ∉ C := fun v hv => (mem_sdiff.1 hv).2
  have low2 : ∀ v ∈ F, deg μ F v ≤ 1 → 2 ≤ deg μ C v := fun v hv lv => by
    have := dg v; have := T.three v (sF hv); omega
  -- two points of `C` that are deleted from `C + u`
  have rem : ∀ u ∈ F, ∀ a ∈ C, ∀ b ∈ C, a ≠ b → deg μ C u + μ a b < 3 + μ a u + μ b u := by
    intro u hu a ha b hb hab
    by_contra hn
    push Not at hn
    have uC := nC u hu
    obtain ⟨Y, cY, hlt, hY⟩ := core_exchange sy T.loop dC uC ha hb hab.symm hn
    have := hmin Y ⟨fun w hw => (hY w hw).elim (fun e => e ▸ sF hu) fun h => CS h, cY⟩
    omega
  have noT : ∀ {x y z : W}, x ∈ S → y ∈ S → z ∈ S → 1 ≤ μ x y → 1 ≤ μ x z → 1 ≤ μ y z → False := fun hx hy hz => T.no_triangle hx hy hz
  have FS : F.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    obtain ⟨v, hv⟩ := cC.nonempty
    have := dg v
    rw [h0] at this
    have := T.three v (CS hv)
    have := dC v hv
    simp [deg] at *
    omega
  obtain ⟨u, hu, lu⟩ := nF.low Subset.rfl FS
  have ku : deg μ C u = 2 := by
    obtain ⟨a, ha⟩ := cC.nonempty
    obtain ⟨b, hb, hab⟩ := exists_of_deg (μ := μ) (X := C) (v := a) (by have := dC a ha; omega)
    have := rem u hu a ha b hb (T.ne hab)
    have := low2 u hu lu
    have : ¬(1 ≤ μ a u ∧ 1 ≤ μ b u) := fun h => noT (CS ha) (CS hb) (sF hu) hab h.1 h.2
    have := T.simple a u
    have := T.simple b u
    omega
  -- the smallest core is a square `a b c d`, and `u` is linked to `a` and `c`
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hac, hbd, ab, bc, cd, da, ua, uc⟩ : ∃ a b c d, a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C ∧ a ≠ c ∧ b ≠ d ∧
      1 ≤ μ a b ∧ 1 ≤ μ b c ∧ 1 ≤ μ c d ∧ 1 ≤ μ d a ∧ 1 ≤ μ u a ∧ 1 ≤ μ u c := by
    have two : ∀ v, 2 ≤ deg μ C v → ∃ p ∈ C, ∃ q ∈ C, p ≠ q ∧ 1 ≤ μ v p ∧ 1 ≤ μ v q := fun v h => by
      obtain ⟨p, hp, h1⟩ := exists_of_deg (μ := μ) (X := C) (v := v) (by omega)
      have := deg_erase (μ := μ) hp v
      have := T.simple v p
      obtain ⟨q, hq, h2⟩ := exists_of_deg (μ := μ) (X := C.erase p) (v := v) (by omega)
      exact ⟨p, hp, q, mem_of_mem_erase hq, (ne_of_mem_erase hq).symm, h1, h2⟩
    obtain ⟨a, ha, c, hc, hac, ua, uc⟩ := two u ku.ge
    obtain ⟨b, hb, d, hd, hbd, ab, ad⟩ := two a (dC a ha).ge
    have onlyac : ∀ v ∈ C, 1 ≤ μ u v → v = a ∨ v = c := fun v hv h => by
      by_contra hn
      push Not at hn
      have e1 := deg_erase (μ := μ) ha u
      have := two_le_deg (μ := μ) (X := C.erase a) (mem_erase.2 ⟨hn.1, hv⟩) (mem_erase.2 ⟨hac.symm, hc⟩) hn.2 h uc
      omega
    have nbr : ∀ v ∈ C, 1 ≤ μ a v → 1 ≤ μ v c := fun v hv hav => by
      have nuv : ¬1 ≤ μ u v := fun h => noT (sF hu) (CS ha) (CS hv) ua h hav
      obtain ⟨p, hp, q, hq, hpq, h1, h2⟩ := two v (dC v hv).ge
      have lk : ∀ w ∈ C, 1 ≤ μ v w → w = a ∨ w = c := fun w hw hvw => onlyac w hw (by
        have := rem u hu v hv w hw (T.ne hvw)
        rw [sy v u, sy w u] at this
        omega)
      rcases lk p hp h1 with rfl | rfl
      · rcases lk q hq h2 with rfl | rfl
        · exact (hpq rfl).elim
        · exact h2
      · exact h1
    exact ⟨a, b, c, d, ha, hb, hc, hd, hac, hbd, ab, nbr b hb ab, T.adj_symm (nbr d hd ad), T.adj_symm ad, ua, uc⟩
  have CC : ({a, b, c, d} : Finset W) = C := by
    have hsub : ({a, b, c, d} : Finset W) ⊆ C := by simp [insert_subset_iff, ha, hb, hc, hd]
    exact eq_of_subset_of_card_le hsub (hmin _ ⟨hsub.trans CS, isCore_square sy hac hbd ab bc cd da⟩)
  have nab := T.ne ab
  have nbc := T.ne bc
  have ncd := T.ne cd
  have nda := T.ne da
  have dC4 : ∀ v, deg μ C v = μ v a + μ v b + μ v c + μ v d := fun v => by
    rw [← CC]; unfold deg
    rw [sum_insert (by simp [nab, hac, nda.symm]), sum_insert (by simp [nbc, hbd]), sum_insert (by simp [ncd]), sum_singleton]
    ring
  -- every point of degree at most one outside is linked to `a`, `c` or to `b`, `d`
  have type : ∀ v ∈ F, deg μ F v ≤ 1 → (1 ≤ μ v a ∧ 1 ≤ μ v c ∧ μ v b = 0 ∧ μ v d = 0) ∨ (1 ≤ μ v b ∧ 1 ≤ μ v d ∧ μ v a = 0 ∧ μ v c = 0) := by
    intro v hv lv
    have := low2 v hv lv
    have := dC4 v
    have t1 : ¬(1 ≤ μ v a ∧ 1 ≤ μ v b) := fun h => noT (sF hv) (CS ha) (CS hb) h.1 h.2 ab
    have t2 : ¬(1 ≤ μ v b ∧ 1 ≤ μ v c) := fun h => noT (sF hv) (CS hb) (CS hc) h.1 h.2 bc
    have t3 : ¬(1 ≤ μ v c ∧ 1 ≤ μ v d) := fun h => noT (sF hv) (CS hc) (CS hd) h.1 h.2 cd
    have t4 : ¬(1 ≤ μ v d ∧ 1 ≤ μ v a) := fun h => noT (sF hv) (CS hd) (CS ha) h.1 h.2 da
    have := T.simple v a
    have := T.simple v b
    have := T.simple v c
    have := T.simple v d
    omega
  -- no two of the same type
  have same : ∀ {a b c d : W}, ({a, b, c, d} : Finset W) = C → a ≠ c → b ≠ d → 1 ≤ μ a b → 1 ≤ μ b c → 1 ≤ μ c d → 1 ≤ μ d a →
      ∀ u ∈ F, ∀ v ∈ F, u ≠ v → deg μ F u ≤ 1 → deg μ F v ≤ 1 → 1 ≤ μ u a → 1 ≤ μ u c → μ u b = 0 → μ u d = 0 →
      1 ≤ μ v a → 1 ≤ μ v c → μ v b = 0 → μ v d = 0 → False := by
    clear hac hbd ab bc cd da ua uc CC nab nbc ncd nda dC4 type ha hb hc hd a b c d
    intro a b c d CC hac hbd ab bc cd da u hu v hv huv lu lv ua uc ub ud va vc vb vd
    have ha : a ∈ C := by simp [← CC]
    have hb : b ∈ C := by simp [← CC]
    have hc : c ∈ C := by simp [← CC]
    have hd : d ∈ C := by simp [← CC]
    have d4 : ∀ e, e ∈ C → 1 ≤ μ u e → 1 ≤ μ v e → 4 ≤ deg μ S e := fun e he h1 h2 => by
      have := dg e; have := dC e he
      have := two_le_deg (μ := μ) hu hv huv (T.adj_symm h1) (T.adj_symm h2)
      omega
    obtain ⟨X, hX, cX, aX, cX'⟩ := T.avoid a (CS ha) c (CS hc) hac (d4 c hc uc vc) (.inl (d4 a ha ua va))
    have hXF : ∀ w ∈ X, w = b ∨ w = d ∨ w ∈ F := fun w hw => by
      by_cases h : w ∈ C
      · rw [← CC] at h
        simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl
        exacts [(aX hw).elim, .inl rfl, (cX' hw).elim, .inr (.inl rfl)]
      · exact .inr (.inr (mem_sdiff.2 ⟨hX hw, h⟩))
    have bdF : b ∉ insert d F := by
      simp only [mem_insert]; rintro (h | h)
      · exact hbd h
      · exact nC _ h hb
    have hX' : X ⊆ insert b (insert d F) := fun w hw => by simpa using hXF w hw
    have out : ∀ w, deg μ F w ≤ 1 → μ w b = 0 → μ w d = 0 → w ∉ X := fun w lw h1 h2 hw => by
      have := (cX.two w hw).trans (deg_mono hX' w)
      rw [deg_insert bdF, deg_insert fun h => nC _ h hd] at this
      omega
    refine T.disj ?_ hX (isCore_square sy hac huv (T.adj_symm ua) uc (T.adj_symm vc) va) cX ?_
    · simp [insert_subset_iff, CS ha, CS hc, sF hu, sF hv]
    · simp only [mem_insert, mem_singleton]
      rintro k (rfl | rfl | rfl | rfl)
      exacts [aX, out _ lu ub ud, cX', out _ lv vb vd]
  have CC' : ({b, c, d, a} : Finset W) = C := by rw [← CC]; ext; simp; tauto
  have tu : μ u b = 0 ∧ μ u d = 0 := by rcases type u hu lu with h | h <;> omega
  have hcard : 3 ≤ F.card := by
    have := card_sdiff_add_card_eq_card CS
    rw [← hF] at this
    have : C.card ≤ 4 := by rw [← CC]; exact card_le_four
    have := T.seven
    omega
  have tother : ∀ v ∈ F, v ≠ u → deg μ F v ≤ 1 → 1 ≤ μ v b ∧ 1 ≤ μ v d ∧ μ v a = 0 ∧ μ v c = 0 := fun v hv hvu lv => by
    rcases type v hv lv with h | h
    · exact (same CC hac hbd ab bc cd da u hu v hv hvu.symm lu lv ua uc tu.1 tu.2 h.1 h.2.1 h.2.2.1 h.2.2.2).elim
    · exact h
  obtain ⟨v, hv, hvu, lv⟩ := nF.second sy T.loop hu fun e => by rw [e, card_singleton] at hcard; omega
  have tv := tother v hv hvu lv
  -- so `u` and `v` are the only points of degree at most one
  have onlyuv : ∀ w ∈ F, deg μ F w ≤ 1 → w = u ∨ w = v := fun w hw lw => by
    by_contra hn
    push Not at hn
    have tw := tother w hw hn.1 lw
    exact same CC' hbd hac.symm bc cd da ab v hv w hw hn.2.symm lv lw tv.1 tv.2.1 tv.2.2.2 tv.2.2.1 tw.1 tw.2.1 tw.2.2.2 tw.2.2.1
  have fu : deg μ F u = 1 := by have := dg u; have := T.three u (sF hu); omega
  have fv : deg μ F v = 1 := by
    have := dg v; have := T.three v (sF hv); have := dC4 v; have := T.simple v b; have := T.simple v d; omega
  obtain ⟨p, hp, hup⟩ := exists_of_deg (μ := μ) (X := F) (v := u) (by omega)
  have only : ∀ w ∈ F, w ≠ p → μ w u = 0 := fun w hw hwp => by
    by_contra h0
    have := two_le_deg (μ := μ) hw hp hwp (v := u) (by rw [sy]; omega) hup
    omega
  have pu : p ≠ u := (T.ne hup).symm
  have er : ∀ w, deg μ (F.erase u) w + μ w u = deg μ F w := fun w => deg_erase hu w
  by_cases hpv : p = v
  · subst hpv
    have hne : ((F.erase u).erase p).Nonempty := card_pos.1 (by
      have := card_erase_add_one hu
      have := card_erase_add_one (mem_erase.2 ⟨pu, hp⟩)
      omega)
    obtain ⟨w, hw, lw⟩ := nF.low ((erase_subset _ _).trans (erase_subset _ _)) hne
    simp only [mem_erase] at hw
    have e1 := er w
    have e2 := deg_erase (μ := μ) (mem_erase.2 ⟨pu, hp⟩) w
    have e3 := only w hw.2.2 hw.1
    have e4 : μ w p = 0 := by
      by_contra h0
      have := two_le_deg (μ := μ) hw.2.2 hu hw.2.1 (v := p) (by rw [sy]; omega) (T.adj_symm hup)
      omega
    rcases onlyuv w hw.2.2 (by omega) with h | h
    exacts [hw.2.1 h, hw.1 h]
  -- `p` has degree two outside, so a neighbour in the square, and this is `b` or `d`
  have p2 : deg μ F p ≤ 2 := by
    obtain ⟨w, hw, hwv, lw⟩ := (nF.mono (erase_subset u F)).second sy T.loop (mem_erase.2 ⟨hvu, hv⟩) fun e => by
      have := mem_erase.2 ⟨pu, hp⟩
      rw [e, mem_singleton] at this
      exact hpv this
    have hwF := mem_of_mem_erase hw
    have e1 := er w
    by_cases hwp : w = p
    · subst hwp; have := T.simple w u; omega
    · have := only w hwF hwp
      rcases onlyuv w hwF (by omega) with h | h
      exacts [(ne_of_mem_erase hw h).elim, (hwv h).elim]
  have p2' : 2 ≤ deg μ F p := by
    by_contra hn
    rcases onlyuv p hp (by omega) with h | h
    exacts [pu h, hpv h]
  have fin : ∀ t t', t ∈ C → t' ∈ C → t ≠ t' → t ≠ a → t ≠ c → 1 ≤ μ c t' → 1 ≤ μ t' a → 1 ≤ μ v t → 1 ≤ μ p t → False := by
    intro t t' ht ht' htt ta tc h1 h2 hvt hpt
    have tF : t ∉ F := fun h => nC _ h ht
    have tE : t ∉ F.erase u := fun h => tF (mem_of_mem_erase h)
    have ut' : u ≠ t' := fun h => nC _ hu (h ▸ ht')
    have cY : IsCore μ (insert t (F.erase u)) := by
      refine ⟨⟨t, mem_insert_self _ _⟩, fun q hq => ?_⟩
      rw [deg_insert tE]
      rcases mem_insert.1 hq with rfl | hq
      · have := two_le_deg (μ := μ) (mem_erase.2 ⟨pu, hp⟩) (mem_erase.2 ⟨hvu, hv⟩) hpv (T.adj_symm hpt) (T.adj_symm hvt)
        omega
      · have hqF := mem_of_mem_erase hq
        have e1 := er q
        by_cases hqp : q = p
        · subst hqp; have := T.simple q u; omega
        · have e2 := only q hqF hqp
          by_cases hqv : q = v
          · subst hqv; omega
          · have : ¬deg μ F q ≤ 1 := fun h => by
              rcases onlyuv q hqF h with h | h
              exacts [ne_of_mem_erase hq h, hqv h]
            omega
    refine T.disj ?_ (insert_subset (CS ht) ((erase_subset _ _).trans sF)) (isCore_square sy hac ut' (T.adj_symm ua) uc h1 h2) cY ?_
    · simp [insert_subset_iff, CS ha, CS hc, CS ht', sF hu]
    · simp only [mem_insert, mem_singleton]
      rintro k (rfl | rfl | rfl | rfl) (h | h)
      exacts [ta h.symm, nC _ (mem_of_mem_erase h) ha, tF (h ▸ hu), ne_of_mem_erase h rfl, tc h.symm,
        nC _ (mem_of_mem_erase h) hc, htt h.symm, nC _ (mem_of_mem_erase h) ht']
  have e1 := dg p
  have e2 := T.three p (sF hp)
  have e3 := dC4 p
  have q1 : ¬1 ≤ μ p a := fun h => noT (sF hu) (sF hp) (CS ha) hup ua h
  have q2 : ¬1 ≤ μ p c := fun h => noT (sF hu) (sF hp) (CS hc) hup uc h
  rcases (by omega : 1 ≤ μ p b ∨ 1 ≤ μ p d) with h | h
  · exact fin b d hb hd hbd nab.symm nbc cd da tv.1 h
  · exact fin d b hd hb hbd.symm nda ncd.symm (T.adj_symm bc) (T.adj_symm ab) tv.2.1 h

end Tight

end TwoRings
