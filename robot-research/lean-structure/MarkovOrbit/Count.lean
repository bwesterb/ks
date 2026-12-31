import MarkovOrbit.System
import MarkovOrbit.Test
import EqualProducts.Sound
/-! Section 3: inequality (1). -/
open EqualProducts
namespace MarkovOrbit

/-- A ray of `H` or `W` has at most two neighbours in `Z`. -/
theorem twoH : all 133 (fun w => cond (Nat.ble 61 w) (all 61 fun a => cond (Nat.ble 37 a) (cond (od a w) (all 61 fun b => cond (Nat.ble 37 b)
    (cond (od b w) (all 61 fun c => cond (Nat.ble 37 c) (cond (od c w) (Bool.or (Nat.beq a b) (Bool.or (Nat.beq b c) (Nat.beq a c))) true) true)
      true) true) true) true) true) = true := by decide +kernel
/-- A ray of `W` has at most one neighbour in `Z`. -/
theorem oneW : all 133 (fun w => cond (Nat.ble 85 w) (all 61 fun z => cond (Nat.ble 37 z) (cond (od z w) (all 61 fun t => cond (Nat.ble 37 t)
    (cond (od t w) (Nat.beq t z) true) true) true) true) true) = true := by decide +kernel
/-- A base through a ray of `H` contains its mate, or a ray of `W`. -/
theorem baseH : all 85 (fun h => cond (Nat.ble 61 h) (all 133 fun a => cond (od h a) (all 133 fun b => cond (od h b) (cond (od a b)
    (Bool.or (Nat.ble 61 a) (Nat.ble 61 b)) true) true) true) true) = true := by decide +kernel
/-- A ray of `W` has at most two neighbours among the 133. -/
theorem nbW : all 133 (fun w => cond (Nat.ble 85 w) (all 133 fun a => cond (od w a) (all 133 fun b => cond (od w b) (all 133 fun c =>
    cond (od w c) (Bool.or (Nat.beq a b) (Bool.or (Nat.beq b c) (Nat.beq a c))) true) true) true) true) = true := by decide +kernel
/-- A ray of `Z` has at most two neighbours in `V`. -/
theorem nbZV : all 61 (fun w => cond (Nat.ble 37 w) (all 37 fun a => cond (od w a) (all 37 fun b => cond (od w b) (all 37 fun c =>
    cond (od w c) (Bool.or (Nat.beq a b) (Bool.or (Nat.beq b c) (Nat.beq a c))) true) true) true) true) = true := by decide +kernel
/-- No right angles inside `W`. -/
theorem nbWW : all 133 (fun w => cond (Nat.ble 85 w) (all 133 fun m => cond (od w m) (Nat.ble (Nat.succ m) 85) true) true) = true := by
  decide +kernel

theorem two_of {P : ℕ → Prop} (h : ∀ a b c, P a → P b → P c → a = b ∨ b = c ∨ a = c) : ∃ p l, ∀ r, P r → r = p ∨ r = l := by
  by_cases q : ∃ p l, P p ∧ P l ∧ p ≠ l
  · obtain ⟨p, l, hp, hl, ne⟩ := q
    exact ⟨p, l, fun r hr => by rcases h p l r hp hl hr with e | e | e <;> [exact absurd e ne; exact .inr e.symm; exact .inl e.symm]⟩
  · push Not at q
    by_cases k : ∃ p, P p
    · obtain ⟨p, hp⟩ := k; exact ⟨p, p, fun r hr => .inl (q r p hr hp)⟩
    · push Not at k; exact ⟨0, 0, fun r hr => absurd hr (k r)⟩

variable {W : Type} [Fintype W] {y : W → R3}

open Classical in
/-- The present rays among the 133. -/
noncomputable def pr (y : W → R3) : Finset ℕ := (Finset.range 133).filter (Pres y)
omit [Fintype W] in
theorem mem_pr {n : ℕ} : n ∈ pr y ↔ Pres y n := by
  classical
  unfold pr; rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.choose_spec.1, h⟩⟩

/-- The rays outside the 133. -/
def Out (y : W → R3) (w : W) : Prop := ∀ n, ¬On (y w) n

open Classical in
/-- The rays of the system split into those among the 133 and those outside. -/
theorem card_split : (pr y).card + (Finset.univ.filter (Out y)).card ≤ Fintype.card W := by
  choose f hf using fun n (h : n ∈ pr y) => mem_pr.1 h
  have : (pr y).card = ((pr y).attach.image fun n => f n.1 n.2).card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro a b e
    have h1 := hf a.1 a.2; have h2 := hf b.1 b.2
    dsimp only at e; rw [e] at h1
    exact Subtype.ext (h1.uniq h2)
  rw [this, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_univ _
  · rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 h1
    exact (Finset.mem_filter.1 h2).2 _ (hf n.1 n.2)

omit [Fintype W] in
/-- Two different rays of the system lie on different lines. -/
theorem Sys.inj (S : Sys y) {v w : W} {n : ℕ} (h : On (y v) n) (h' : On (y w) n) : v = w := by
  by_contra ne
  obtain ⟨-, r, hr, e⟩ := h; obtain ⟨-, s, hs, f⟩ := h'
  exact S.npar v w ne (s / r) fun i => by rw [e, f]; field_simp

omit [Fintype W] in
/-- Every ray has a neighbour that lies on neither of two given lines of the 133. -/
theorem Sys.third' (S : Sys y) (v : W) (a b : ℕ) : ∃ u, dot (y v) (y u) = 0 ∧ ¬On (y u) a ∧ ¬On (y u) b := by
  classical
  by_cases ha : Pres y a <;> by_cases hb : Pres y b
  · obtain ⟨p, hp⟩ := ha; obtain ⟨q, hq⟩ := hb
    obtain ⟨u, e, h1, h2⟩ := S.third v p q
    exact ⟨u, e, fun h => h1 (S.inj h hp), fun h => h2 (S.inj h hq)⟩
  · obtain ⟨p, hp⟩ := ha
    obtain ⟨u, e, h1, h2⟩ := S.third v p p
    exact ⟨u, e, fun h => h1 (S.inj h hp), fun h => hb ⟨u, h⟩⟩
  · obtain ⟨q, hq⟩ := hb
    obtain ⟨u, e, h1, h2⟩ := S.third v q q
    exact ⟨u, e, fun h => ha ⟨u, h⟩, fun h => h1 (S.inj h hq)⟩
  · obtain ⟨u, e, -, -⟩ := S.third v v v
    exact ⟨u, e, fun h => ha ⟨u, h⟩, fun h => hb ⟨u, h⟩⟩

omit [Fintype W] in
/-- **Every present ray of `Z` has a neighbour in `H` or `W`.** -/
theorem Sys.serve (S : Sys y) {z : ℕ} (z37 : 37 ≤ z) (hz : z < 61) (hp : Pres y z) : ∃ m, 61 ≤ m ∧ Pres y m ∧ od z m = true := by
  obtain ⟨v, oz⟩ := hp
  -- the neighbours in `V`: at most two, at a right angle
  have two : ∃ p l, ∀ r, (r < 37 ∧ od z r = true) → r = p ∨ r = l := two_of fun a b c ha hb hc => by
    have t := all_iff nbZV z hz
    rw [cT, Nat.ble_eq] at t
    have t := all_iff (t z37) a ha.1
    rw [cT] at t
    have t := all_iff (t ha.2) b hb.1
    rw [cT] at t
    have t := all_iff (t hb.2) c hc.1
    rw [cT, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at t
    exact t hc.2
  obtain ⟨p, l, H⟩ := two
  obtain ⟨u, e, n1, n2⟩ := S.third' v p l
  obtain ⟨m, om, -⟩ := neighbour oz (by omega) (by omega) (S.ne u) (S.int u) e
  have o := (oz.od om).2 e
  refine ⟨m, ?_, ⟨u, om⟩, o⟩
  by_contra q
  have t := all_iff nbZ z hz
  rw [cT, Nat.ble_eq] at t
  have t := all_iff (t z37) m (by omega)
  rw [cT, Nat.ble_eq] at t
  rcases H m ⟨t o, o⟩ with rfl | rfl <;> contradiction

omit [Fintype W] in
/-- **Two more rays**: if a ray of `W` is present, two rays of the system lie outside the 133. -/
theorem Sys.two_out (S : Sys y) {w : ℕ} (hw : 85 ≤ w) (hp : Pres y w) : ∃ s t, s ≠ t ∧ Out y s ∧ Out y t := by
  obtain ⟨v, ow⟩ := hp
  obtain ⟨z, h, H⟩ : ∃ z h, ∀ m, (m < 133 ∧ od w m = true) → m = z ∨ m = h := two_of fun a b c ha hb hc => by
    have t := all_iff nbW w ow.1
    rw [cT, Nat.ble_eq] at t
    have t := all_iff (t hw) a ha.1
    rw [cT] at t
    have t := all_iff (t ha.2) b hb.1
    rw [cT] at t
    have t := all_iff (t hb.2) c hc.1
    rw [cT, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at t
    exact t hc.2
  obtain ⟨s, e, n1, n2⟩ := S.third' v z h
  have os : Out y s := fun n on => by
    rcases H n ⟨on.1, (ow.od on).2 e⟩ with rfl | rfl <;> contradiction
  refine ⟨s, ?_⟩
  by_contra no
  push Not at no
  -- all rays other than `s` are among the 133
  have all' : ∀ t, t ≠ s → ∃ n, On (y t) n := by
    intro t ht; by_contra q; push Not at q; exact no t ht.symm os q
  obtain ⟨a, b, e1, e2, e3⟩ := S.base s
  have as : a ≠ s := by rintro rfl; exact dot_self_ne (S.ne _) e1
  have bs : b ≠ s := by rintro rfl; exact dot_self_ne (S.ne _) e2
  obtain ⟨p, op⟩ := all' a as; obtain ⟨q, oq⟩ := all' b bs
  -- a neighbour of `s` among the rays 3-84 is impossible
  have far : ∀ {a : W} {p : ℕ}, On (y a) p → dot (y s) (y a) = 0 → p < 3 ∨ 85 ≤ p := by
    intro a p op e
    by_contra k; push Not at k
    obtain ⟨m, om, -⟩ := neighbour op k.1 k.2 (S.ne s) (S.int s) ((dot_comm _ _).trans e)
    exact os m om
  have intW : ∀ {a : W} {p : ℕ}, On (y a) p → 85 ≤ p → In (y a) := by
    intro a p op hp i h
    have t : ∀ n ∈ List.range 133, 85 ≤ n → ∀ i, tv n i ≠ 0 := by decide +kernel
    exact t p (List.mem_range.2 op.1) hp i ((op.zero i).1 h)
  have axW : ∀ {a : W} {p : ℕ}, On (y a) p → p < 3 → ∃ i, Ax i (y a) := by
    intro a p op hp
    refine ⟨⟨p, hp⟩, fun h => ?_, fun j hj => (op.zero j).2 ?_⟩
    · have := (op.zero _).1 h
      have t := axis_tv ⟨p, hp⟩ ⟨p, hp⟩
      rw [t] at this; simp at this
    · have t := axis_tv ⟨p, hp⟩ j
      rw [t, ite_eq_right hj]
  have o := (op.od oq).2 e3
  rcases far op e1 with hp | hp <;> rcases far oq e2 with hq | hq
  · -- two axes: `s` is the third
    obtain ⟨i, ai⟩ := axW op hp; obtain ⟨j, aj⟩ := axW oq hq
    have ij : i ≠ j := fun h => by subst h; exact ax_ax ai aj e3
    obtain ⟨k, d⟩ := ex_D2 ij
    have z1 : y s i = 0 := by
      rw [d.dot, ai.2 j d.1.symm, ai.2 k d.2.1.symm] at e1
      exact (mul_eq_zero.1 (by linarith : y s i * y a i = 0)).resolve_right ai.1
    have z2 : y s j = 0 := by
      rw [d.dot, aj.2 i d.1, aj.2 k d.2.2.symm] at e2
      exact (mul_eq_zero.1 (by linarith : y s j * y b j = 0)).resolve_right aj.1
    refine os _ (on_axis (i := k) ⟨fun z => S.ne s ?_, fun l hl => ?_⟩)
    · ext l; rcases d.cov l with rfl | rfl | rfl <;> assumption
    · rcases d.cov l with rfl | rfl | rfl
      exacts [z1, z2, absurd rfl hl]
  · obtain ⟨i, ai⟩ := axW op hp
    exact in_ax (intW oq hq) ai ((dot_comm _ _).trans e3)
  · obtain ⟨i, ai⟩ := axW oq hq
    exact in_ax (intW op hp) ai e3
  · -- two rays of `W` are not at a right angle
    have t := all_iff nbWW p op.1
    rw [cT, Nat.ble_eq] at t
    have t := all_iff (t hp) q oq.1
    rw [cT, Nat.ble_eq] at t
    have := t o; omega

/-! ### Inequality (1) -/

open Classical in
/-- The present rays of `Z`, those of `V` and `Z`, those of `H` and `W`; the marked rays. -/
noncomputable def zs (y : W → R3) : Finset ℕ := (pr y).filter fun n => 37 ≤ n ∧ n < 61
open Classical in
noncomputable def lo (y : W → R3) : Finset ℕ := (pr y).filter (· < 61)
open Classical in
noncomputable def hw (y : W → R3) : Finset ℕ := (pr y).filter fun n => ¬n < 61
open Classical in
noncomputable def ms (y : W → R3) : Finset ℕ := (Finset.range 61).filter (Mark y)

omit [Fintype W] in
theorem mem_zs {n : ℕ} : n ∈ zs y ↔ Pres y n ∧ 37 ≤ n ∧ n < 61 := by classical unfold zs; rw [Finset.mem_filter, mem_pr]
omit [Fintype W] in
theorem mem_lo {n : ℕ} : n ∈ lo y ↔ Pres y n ∧ n < 61 := by classical unfold lo; rw [Finset.mem_filter, mem_pr]
omit [Fintype W] in
theorem mem_hw {n : ℕ} : n ∈ hw y ↔ Pres y n ∧ 61 ≤ n := by classical unfold hw; rw [Finset.mem_filter, mem_pr, not_lt]
omit [Fintype W] in
theorem mem_ms {n : ℕ} : n ∈ ms y ↔ Mark y n := by
  classical
  unfold ms; rw [Finset.mem_filter, Finset.mem_range]; exact ⟨fun h => h.2, fun h => ⟨h.1.2.1, h⟩⟩

omit [Fintype W] in
/-- Each marked ray needs a ray of `W` of its own, and all rays of `Z` further neighbours in `H` or `W`, each for at most two:
`z + 2f ≤ 2 |X ∩ (H ∪ W)|`. -/
theorem Sys.count_hw (S : Sys y) : (zs y).card + 2 * (ms y).card ≤ 2 * (hw y).card := by
  classical
  have hm : ∀ n, ∃ h l, n ∈ ms y → (61 ≤ h ∧ h < 85) ∧ 85 ≤ l ∧ Pres y h ∧ Pres y l ∧ od n h = true ∧ od n l = true ∧ od h l = true := by
    intro n
    by_cases q : n ∈ ms y
    · obtain ⟨-, h, l, H⟩ := mem_ms.1 q; exact ⟨h, l, fun _ => H⟩
    · exact ⟨0, 0, fun h => absurd h q⟩
  choose mh child H using hm
  have hs : ∀ n, ∃ m, n ∈ zs y → 61 ≤ m ∧ Pres y m ∧ od n m = true := by
    intro n
    by_cases q : n ∈ zs y
    · obtain ⟨a, b, c⟩ := mem_zs.1 q; obtain ⟨m, H⟩ := S.serve b c a; exact ⟨m, fun _ => H⟩
    · exact ⟨0, fun h => absurd h q⟩
  choose sv K using hs
  have one : ∀ {w z z' : ℕ}, 85 ≤ w → w < 133 → 37 ≤ z → z < 61 → 37 ≤ z' → z' < 61 → od z w = true → od z' w = true → z' = z := by
    intro w z z' h1 h2 h3 h4 h5 h6 o o'
    have t := all_iff oneW w h2
    rw [cT, Nat.ble_eq] at t
    have t := all_iff (t h1) z h4
    rw [cT, cT, Nat.ble_eq] at t
    have t := all_iff (t h3 o) z' h6
    rw [cT, cT, Nat.ble_eq, Nat.beq_eq] at t
    exact t h5 o'
  let g : ℕ → ℕ := fun n => if n ∈ ms y then mh n else sv n
  have G : ∀ n ∈ zs y, 61 ≤ g n ∧ Pres y (g n) ∧ od n (g n) = true := by
    intro n hn
    by_cases q : n ∈ ms y
    · have := H n q; simp only [g, q, ite_true]; exact ⟨this.1.1, this.2.2.1, this.2.2.2.2.1⟩
    · simp only [g, q, ite_false]; exact K n hn
  have mz : ∀ n ∈ ms y, 37 ≤ n ∧ n < 61 := fun n hn => ⟨(mem_ms.1 hn).1.1, (mem_ms.1 hn).1.2.1⟩
  have c1 : ((ms y).image child).card = (ms y).card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb e
    have h1 := H a ha; have h2 := H b hb
    rw [← e] at h2
    exact one h2.2.1 h2.2.2.2.1.choose_spec.1 (mz b hb).1 (mz b hb).2 (mz a ha).1 (mz a ha).2 h2.2.2.2.2.2.1 h1.2.2.2.2.2.1
  have c2 : (zs y).card ≤ 2 * ((zs y).image g).card := by
    apply Finset.card_le_mul_card_image
    intro m hm
    by_contra q; push Not at q
    obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.1 q
    rw [Finset.mem_filter] at ha hb hc
    have ga := G a ha.1; have gb := G b hb.1; have gc := G c hc.1
    rw [ha.2] at ga; rw [hb.2] at gb; rw [hc.2] at gc
    have za := mem_zs.1 ha.1; have zb := mem_zs.1 hb.1; have zc := mem_zs.1 hc.1
    have t := all_iff twoH m ga.2.1.choose_spec.1
    rw [cT, Nat.ble_eq] at t
    have t := all_iff (t ga.1) a za.2.2
    rw [cT, cT, Nat.ble_eq] at t
    have t := all_iff (t za.2.1 ga.2.2) b zb.2.2
    rw [cT, cT, Nat.ble_eq] at t
    have t := all_iff (t zb.2.1 gb.2.2) c zc.2.2
    rw [cT, cT, Nat.ble_eq, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at t
    rcases t zc.2.1 gc.2.2 with h | h | h <;> contradiction
  have dj : Disjoint ((ms y).image child) ((zs y).image g) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h2
    have h1 := H a ha; have h2 := G b hb; have zb := mem_zs.1 hb
    rw [e] at h2
    have := one h1.2.1 h2.2.1.choose_spec.1 (mz a ha).1 (mz a ha).2 zb.2.1 zb.2.2 h1.2.2.2.2.2.1 h2.2.2
    subst this
    simp only [g, ha, ite_true] at e
    have := h1.1.2; have := h1.2.1; omega
  have c3 : ((ms y).image child ∪ (zs y).image g).card ≤ (hw y).card := by
    apply Finset.card_le_card
    intro m hm
    rcases Finset.mem_union.1 hm with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      have h1 := H a ha; exact mem_hw.2 ⟨h1.2.2.2.1, by have := h1.2.1; omega⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      have h1 := G a ha; exact mem_hw.2 ⟨h1.2.1, h1.1⟩
  rw [Finset.card_union_of_disjoint dj] at c3
  omega

omit [Fintype W] in
theorem card_lo_hw : (pr y).card = (lo y).card + (hw y).card := by
  classical
  unfold lo hw; rw [Finset.card_filter_add_card_filter_not]

/-- **Inequality (1), doubled**: `lo` are the present rays of `V` and `Z`, `zs` those of `Z`, `ms` the marked ones. -/
theorem Sys.ineq (S : Sys y) : 2 * (lo y).card + (if (zs y).card = 0 then 0 else max 4 ((zs y).card + 2 * (ms y).card)) +
    (if (ms y).card = 0 then 0 else 4) ≤ 2 * Fintype.card W := by
  classical
  have h1 := S.count_hw
  have h2 := card_split (y := y)
  rw [card_lo_hw] at h2
  have out : (∃ w, 85 ≤ w ∧ Pres y w) → 2 ≤ (Finset.univ.filter (Out y)).card := by
    rintro ⟨w, hw, hp⟩
    obtain ⟨s, t, ne, hs, ht⟩ := S.two_out hw hp
    exact Finset.one_lt_card.2 ⟨s, by simpa using hs, t, by simpa using ht, ne⟩
  have mz : (ms y).card ≤ (zs y).card := Finset.card_le_card fun n hn => by
    have := (mem_ms.1 hn).1; exact mem_zs.2 ⟨this.2.2, this.1, this.2.1⟩
  by_cases f0 : (ms y).card = 0
  · by_cases z0 : (zs y).card = 0
    · simp only [f0, z0, ite_true]; omega
    · have two : 2 ≤ (hw y).card + (Finset.univ.filter (Out y)).card := by
        obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero z0)
        obtain ⟨a, b, c⟩ := mem_zs.1 hz
        obtain ⟨m, m61, pm, -⟩ := S.serve b c a
        by_cases mW : 85 ≤ m
        · have := out ⟨m, mW, pm⟩; omega
        obtain ⟨v, om⟩ := pm
        obtain ⟨p, q, e1, e2, e3⟩ := S.base v
        obtain ⟨r, or, -⟩ := neighbour om (by omega) (by omega) (S.ne p) (S.int p) e1
        obtain ⟨s, os, -⟩ := neighbour om (by omega) (by omega) (S.ne q) (S.int q) e2
        have rm : r ≠ m := by
          rintro rfl; have := S.inj or om; subst this; exact dot_self_ne (S.ne _) e1
        have sm : s ≠ m := by
          rintro rfl; have := S.inj os om; subst this; exact dot_self_ne (S.ne _) e2
        have t := all_iff baseH m (by omega)
        rw [cT, Nat.ble_eq] at t
        have t := all_iff (t m61) r or.1
        rw [cT] at t
        have t := all_iff (t ((om.od or).2 e1)) s os.1
        rw [cT, cT, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at t
        have : 1 < (hw y).card := by
          rcases t ((om.od os).2 e2) ((or.od os).2 e3) with h | h
          · exact Finset.one_lt_card.2 ⟨r, mem_hw.2 ⟨⟨p, or⟩, h⟩, m, mem_hw.2 ⟨⟨v, om⟩, m61⟩, rm⟩
          · exact Finset.one_lt_card.2 ⟨s, mem_hw.2 ⟨⟨q, os⟩, h⟩, m, mem_hw.2 ⟨⟨v, om⟩, m61⟩, sm⟩
        omega
      simp only [f0, z0, ite_true, ite_false]; omega
  · obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero f0)
    obtain ⟨-, h, l, H⟩ := mem_ms.1 hz
    have o := out ⟨l, H.2.1, H.2.2.2.1⟩
    have t : 1 < (hw y).card := Finset.one_lt_card.2 ⟨h, mem_hw.2 ⟨H.2.2.1, H.1.1⟩, l, mem_hw.2 ⟨H.2.2.2.1, by have := H.2.1; omega⟩, by
      have := H.1.2; have := H.2.1; omega⟩
    have z0 : (zs y).card ≠ 0 := by omega
    simp only [f0, z0, ite_false]; omega

end MarkovOrbit
