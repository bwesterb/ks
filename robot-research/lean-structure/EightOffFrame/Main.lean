import EightOffFrame.Hand
import TwoThreefold.Main

/-! # The theorem of 057zj

`eight_base`, `eight_pair`: a present frame, an absent third axis; `eightOff`: the statement `NineOff.EightOff`. -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together mem_bases triangle third close base_eq NoSquare)
open CommonMate (Extra Act extraDeg)
open TwoHighStars (Interiors)
open OneCut (RayCritical)
open NineOff (numB avoid OnAxis)

namespace EightOffFrame

variable {V : Type} [Fintype V] {x : V → E}

theorem off_base (t : Finset V) : off x t = (bases (orthGraph x)).filter fun s => Disjoint s t :=
  Finset.filter_congr fun s _ => by rw [Finset.disjoint_right]

theorem off_pair (u w : V) : off x {u, w} = (bases (orthGraph x)).filter fun t => u ∉ t ∧ w ∉ t := Finset.filter_congr fun s _ => by simp

theorem at_most_three (C : Cited) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : numB x ≤ 13) (v : V) : mul (orthGraph x) v ≤ 3 := by
  have h1 := nine hc.ks v
  have h2 : 12 ≤ numB x := C.twelve x hc.ks h30
  rcases Nat.lt_or_ge (numB x) 13 with k | k
  · omega
  · exact C.three x ⟨hc.ks, hc.needed, h30, by unfold numB at *; omega⟩ v

/-- The bases off two axes, moved to a frame: nothing else lies on its axes. -/
theorem sum_three {u v w : V} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (f : V → ℕ) : ∑ s ∈ ({u, v, w} : Finset V), f s = f u + (f v + f w) := by
  rw [Finset.sum_insert (by simp [uv, uw]), Finset.sum_pair vw]

def Perm (a b c p q r : ℕ) : Prop := (p = a ∧ q = b ∧ r = c) ∨ (p = a ∧ r = b ∧ q = c) ∨ (q = a ∧ p = b ∧ r = c) ∨ (q = a ∧ r = b ∧ p = c) ∨
  (r = a ∧ p = b ∧ q = c) ∨ (r = a ∧ q = b ∧ p = c)

/-- Twelve bases: only 331 and 322. -/
theorem table_twelve {p q r : ℕ} (s : p + (q + r) = 7) (p1 : 1 ≤ p) (q1 : 1 ≤ q) (r1 : 1 ≤ r) (p3 : p ≤ 3) (q3 : q ≤ 3) (r3 : r ≤ 3)
    (a : ¬(p = 3 ∧ q = 3 ∧ r = 1)) (b : ¬(p = 3 ∧ r = 3 ∧ q = 1)) (c : ¬(q = 3 ∧ r = 3 ∧ p = 1)) : Perm 3 2 2 p q r := by
  obtain rfl : r = 7 - p - q := by omega
  unfold Perm
  interval_cases p <;> interval_cases q <;> simp at a b c r1 r3 ⊢

theorem table_thirteen {p q r : ℕ} (s : p + (q + r) = 8) (p3 : p ≤ 3) (q3 : q ≤ 3) (r3 : r ≤ 3) : Perm 3 3 2 p q r := by
  obtain rfl : r = 8 - p - q := by omega
  unfold Perm
  interval_cases p <;> interval_cases q <;> simp at r3 s ⊢

theorem table_fourteen {p q r : ℕ} (s : p + (q + r) = 9) (p2 : 2 ≤ p) (q2 : 2 ≤ q) (r2 : 2 ≤ r) : Perm 3 3 3 p q r ∨ Perm 4 3 2 p q r ∨ Perm 5 2 2 p q r := by
  have a5 : p ≤ 5 := by omega
  have b5 : q ≤ 5 := by omega
  obtain rfl : r = 9 - p - q := by omega
  unfold Perm
  interval_cases p <;> interval_cases q <;> simp at r2 s ⊢

set_option maxHeartbeats 1000000 in
/-- **A present frame**: not exactly seven bases avoid it (section 1, right column of the table). -/
theorem eight_base (C : Cited) (R : Runs) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) {t : Finset V} (ht : t ∈ bases (orthGraph x)) : (off x t).card ≠ 7 := by
  intro h7
  have h := hc.ks
  have S := sides_of C h h30 (axes_base h ht) h7
  have h12 : 12 ≤ numB x := C.twelve x h h30
  have cb := NineOff.count_base h ht
  rw [← off_base, h7] at cb
  have hd := TwoHighStars.degree_bound C.interiors h h30 ht
  have le : ∀ v ∈ t, 2 * mul (orthGraph x) v ≤ (orthGraph x).degree v := fun v _ => by have := NineOff.degree_ge h v; omega
  have hs := Finset.sum_le_sum le
  rw [← Finset.mul_sum] at hs
  have pr := fun v => C.pair x h h30 v
  have full : numB x = 14 → ∀ v ∈ t, (orthGraph x).degree v = 2 * mul (orthGraph x) v := by
    intro e
    have : ∑ v ∈ t, 2 * mul (orthGraph x) v = ∑ v ∈ t, (orthGraph x).degree v := by rw [← Finset.mul_sum]; omega
    exact fun v hv => ((Finset.sum_eq_sum_iff_of_le le).1 this v hv).symm
  have m3 := at_most_three C hc h30
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.1 (mem_bases.1 ht).2
  rw [sum_three uv uw vw] at cb
  have nine := nine h
  have p2 : ({u, w, v} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have p3 : ({v, u, w} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have p4 : ({v, w, u} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have p5 : ({w, u, v} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have p6 : ({w, v, u} : Finset V) = {u, v, w} := by ext z; simp; tauto
  -- a run applies to each order of the axes
  have go : ∀ {N T a b c}, FrameRun N T a b c → Fintype.card V = N → numB x = T → ∀ p q r, ({p, q, r} : Finset V) = {u, v, w} →
      ¬(mul (orthGraph x) p = a ∧ mul (orthGraph x) q = b ∧ mul (orthGraph x) r = c) := by
    rintro N T a b c H e1 e2 p q r e ⟨m1, m2, m3'⟩
    refine H x hc e1 e2 p q r (by rw [e]; exact ht) m1 m2 m3' (by rw [e]; exact S) (fun z n => ?_) (fun k => m3 (by omega)) (fun k => by rw [e]; exact full (by omega))
    have := pr p z n.symm
    unfold numB at e2; omega
  have all : ∀ {N T a b c}, FrameRun N T a b c → Fintype.card V = N → numB x = T →
      ¬Perm a b c (mul (orthGraph x) u) (mul (orthGraph x) v) (mul (orthGraph x) w) := by
    rintro N T a b c H e1 e2 (⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩)
    exacts [go H e1 e2 u v w rfl ⟨m1, m2, m3⟩, go H e1 e2 u w v p2 ⟨m1, m2, m3⟩, go H e1 e2 v u w p3 ⟨m1, m2, m3⟩, go H e1 e2 v w u p4 ⟨m1, m2, m3⟩,
      go H e1 e2 w u v p5 ⟨m1, m2, m3⟩, go H e1 e2 w v u p6 ⟨m1, m2, m3⟩]
  have iu : u ∈ ({u, v, w} : Finset V) := by simp
  have iv : v ∈ ({u, v, w} : Finset V) := by simp
  have iw : w ∈ ({u, v, w} : Finset V) := by simp
  have o1 := NineOff.one_le hc u; have o2 := NineOff.one_le hc v; have o3 := NineOff.one_le hc w
  have n1 := nine u; have n2 := nine v; have n3 := nine w
  have sd := sum_three uv uw vw fun v : V => (orthGraph x).degree v
  rw [sum_three uv uw vw] at hs
  have hT : numB x = 12 ∨ numB x = 13 ∨ numB x = 14 := by omega
  rcases hT with hT | hT | hT
  · -- twelve bases
    have tw : TwoThreefold.Twelve x := ⟨h, hc.needed, h30, hT⟩
    have adj := (mem_bases.1 ht).1
    have a1 := adj u iu v iv uv; have a2 := adj u iu w iw uw; have a3 := adj v iv w iw vw
    have F : SevenApart30.FourteenInterior := TwoHighStars.fourteen (by norm_num) C.interiors
    have b1 := TwoThreefold.Twelve.no_base_331 tw F C.high a1 a2 a3
    have b2 := TwoThreefold.Twelve.no_base_331 tw F C.high a2 a1 a3.symm
    have b3 := TwoThreefold.Twelve.no_base_331 tw F C.high a3 a1.symm a2.symm
    have hN : Fintype.card V ≤ 28 := by
      by_contra k
      have c1 := C.no322 x tw (by omega) _ ht u iu v iv w iw vw
      have c2 := C.no322 x tw (by omega) _ ht v iv u iu w iw uw
      have c3 := C.no322 x tw (by omega) _ ht w iw u iu v iv uv
      have t := table_twelve (by omega) o1 o2 o3 (m3 (by omega) u) (m3 (by omega) v) (m3 (by omega) w) b1 b2 b3
      unfold Perm at t
      rcases t with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
      exacts [c1 x1 x2 x3, c1 x1 x3 x2, c2 x1 x2 x3, c2 x1 x3 x2, c3 x1 x2 x3, c3 x1 x3 x2]
    exact all (R.r322 _ (by omega) hN) rfl hT (table_twelve (by omega) o1 o2 o3 (m3 (by omega) u) (m3 (by omega) v) (m3 (by omega) w) b1 b2 b3)
  · have l1 := m3 (by omega) u; have l2 := m3 (by omega) v; have l3 := m3 (by omega) w
    exact all (R.r332 _ (by omega) h30) rfl hT (table_thirteen (by omega) l1 l2 l3)
  · have q := full hT
    have hN : Fintype.card V = 30 := by omega
    have t1 := SixUntouched.three_le hc u; have t2 := SixUntouched.three_le hc v; have t3 := SixUntouched.three_le hc w
    have d1 := q u iu; have d2 := q v iv; have d3 := q w iw
    rcases table_fourteen (p := mul (orthGraph x) u) (q := mul (orthGraph x) v) (r := mul (orthGraph x) w) (by omega) (by omega) (by omega) (by omega) with k | k | k
    exacts [all R.r333 hN hT k, all R.r432 hN hT k, all R.r522 hN hT k]

/-- **An absent third axis**: not exactly seven bases avoid an extra pair (left column of the table). -/
theorem eight_pair (C : Cited) (R : Runs) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) {u w : V} (a : Extra (orthGraph x) u w) : (off x {u, w}).card ≠ 7 := by
  intro h7
  have h := hc.ks
  have a' := NineOff.Extra.symm a
  have sw : ({w, u} : Finset V) = {u, w} := Finset.pair_comm w u
  have S := sides_of C h h30 (axes_extra a) h7
  have h12 : 12 ≤ numB x := C.twelve x h h30
  have ce := NineOff.count_extra a
  rw [← off_pair, h7] at ce
  have hd := NineOff.degree_extra C.interiors h h30 a
  have d1 := NineOff.degree_ge h u; have d2 := NineOff.degree_ge h w
  have e1 := NineOff.one_extra a; have e2 := NineOff.one_extra a'
  have hT : numB x ≤ 13 := by omega
  have m3 := at_most_three C hc h30 hT
  have l1 := m3 u; have l2 := m3 w
  have third := fun p hp p1 p2 => side_absent C h h30 (u := u) (w := w) h7 (p := p) hp p1 p2
  have tab : (numB x = 12 ∧ Fintype.card V ≤ 28) ∨ numB x = 13 := by
    by_contra k
    have tw : TwoThreefold.Twelve x := ⟨h, hc.needed, h30, by unfold numB at *; omega⟩
    have c1 := C.no32 x tw (by omega) u w a
    have c2 := C.no32 x tw (by omega) w u a'
    omega
  have su := side_exists C hc a (by omega)
  have sv := side_exists C hc a' (by omega)
  rw [sw] at sv
  have su' := S.one u (by simp); have sv' := S.one w (by simp)
  rcases tab with ⟨hT, hN⟩ | hT
  · rcases Nat.lt_or_ge (mul (orthGraph x) u) 3 with k | k
    · exact R.r320 _ (by omega) hN x hc rfl hT w u a' (by omega) (by omega) (by rw [sw]; exact S) (by rw [sw]; omega) (by rw [sw]; omega)
        (fun p hp p1 p2 => by rw [sw]; exact third p hp p2 p1) m3
    · exact R.r320 _ (by omega) hN x hc rfl hT u w a (by omega) (by omega) S (by omega) (by omega) third m3
  · exact R.r330 _ (by omega) h30 x hc rfl hT u w a (by omega) (by omega) S (by omega) (by omega) third m3

/-- Two rays on the axes of a frame are at a right angle. -/
theorem axis_adj (h : IsKS x) {e : Fin 3 → E} (he : Orthonormal ℝ e) {v w : V} (n : v ≠ w) (hv : OnAxis x e v) (hw : OnAxis x e w) : (orthGraph x).Adj v w := by
  have fr : TriangleRules.IsFrame (e 0) (e 1) (e 2) := ⟨he.1 0, he.1 1, he.1 2, he.2 (by decide), he.2 (by decide), he.2 (by decide)⟩
  have inn : ∀ u w : E, ⟪u, w⟫_ℝ = ∑ i, ⟪e i, u⟫_ℝ * ⟪e i, w⟫_ℝ := by
    intro u w
    rw [fr.inner u w, Fin.sum_univ_three, real_inner_comm u, real_inner_comm u, real_inner_comm u, real_inner_comm w, real_inner_comm w, real_inner_comm w]
  obtain ⟨i, hi⟩ := hv
  obtain ⟨j, hj⟩ := hw
  refine orthGraph_adj.2 ⟨n, ?_⟩
  have key : i ≠ j := by
    rintro rfl
    have ni : ⟪e i, x v⟫_ℝ ≠ 0 := by
      intro h0
      apply h.ne_zero v
      rw [← inner_self_eq_zero (𝕜 := ℝ), inn]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases k0 : k = i
      · rw [k0, h0, zero_mul]
      · rw [hi k k0, zero_mul]
    refine h.not_parallel v w n (⟪e i, x w⟫_ℝ / ⟪e i, x v⟫_ℝ) ?_
    refine ext_inner_right ℝ fun z => ?_
    rw [real_inner_smul_left, inn (x w) z, inn (x v) z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases k0 : k = i
    · rw [k0]; field_simp
    · rw [hi k k0, hj k k0]; simp
  rw [inn]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases k0 : k = i
  · rw [hj k (k0 ▸ key), mul_zero]
  · rw [hi k k0, zero_mul]

/-- **The theorem for a ray-critical family.** -/
theorem eight_critical (C : Cited) (R : Runs) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) {e : Fin 3 → E} (he : Orthonormal ℝ e) : 8 ≤ (avoid x e).card := by
  have h := hc.ks
  have ax := fun {v w : V} (n : v ≠ w) => axis_adj h he n
  have h12 : 12 ≤ numB x := C.twelve x h h30
  have h7 := seven_avoid C h h30 he
  by_cases h1 : ∃ u w, u ≠ w ∧ OnAxis x e u ∧ OnAxis x e w
  · obtain ⟨u, w, n, hu, hw⟩ := h1
    rcases NineOff.extra_or_base (ax n hu hw) with a | ⟨z, hz, uw, uz, wz⟩
    · have le : (avoid x e).card ≤ (off x {u, w}).card := Finset.card_le_card fun t ht => by
        obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
        refine Finset.mem_filter.2 ⟨t1, fun b hb bt => t2 b bt ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> assumption
      have ge : (off x {u, w}).card ≤ (avoid x e).card := Finset.card_le_card fun t ht => by
        obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
        refine Finset.mem_filter.2 ⟨t1, fun v hv o => ?_⟩
        have vu : v ≠ u := by rintro rfl; exact t2 v (by simp) hv
        have vw : v ≠ w := by rintro rfl; exact t2 v (by simp) hv
        exact a.2 ⟨_, triangle a.1 (ax vu.symm hu o) (ax vw.symm hw o), by simp, by simp⟩
      have := eight_pair C R hc h30 a
      omega
    · have ge : (off x {u, w, z}).card ≤ (avoid x e).card := Finset.card_le_card fun t ht => by
        obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
        refine Finset.mem_filter.2 ⟨t1, fun v hv o => ?_⟩
        have vu : v ≠ u := by rintro rfl; exact t2 v (by simp) hv
        have vw : v ≠ w := by rintro rfl; exact t2 v (by simp) hv
        exact t2 v (close (NineOff.sq h) hz (by simp : u ∈ _) (by simp : w ∈ _) uw (ax vu o hu) (ax vw o hw)) hv
      -- the third ray of the base lies on the third axis
      obtain ⟨i, hi⟩ := hu
      obtain ⟨j, hj⟩ := hw
      have adj := (mem_bases.1 hz).1
      have uz0 := (adj u (by simp) z (by simp) uz).2
      have wz0 := (adj w (by simp) z (by simp) wz).2
      have coord : ∀ {v : V} {i : Fin 3}, (∀ j, j ≠ i → ⟪e j, x v⟫_ℝ = 0) → ⟪x v, x z⟫_ℝ = 0 → ⟪e i, x z⟫_ℝ = 0 := by
        intro v i hi o
        have fr : TriangleRules.IsFrame (e 0) (e 1) (e 2) := ⟨he.1 0, he.1 1, he.1 2, he.2 (by decide), he.2 (by decide), he.2 (by decide)⟩
        have inn : ∀ u w : E, ⟪u, w⟫_ℝ = ∑ i, ⟪e i, u⟫_ℝ * ⟪e i, w⟫_ℝ := by
          intro u w
          rw [fr.inner u w, Fin.sum_univ_three, real_inner_comm u, real_inner_comm u, real_inner_comm u, real_inner_comm w, real_inner_comm w, real_inner_comm w]
        rw [inn, Finset.sum_eq_single i (fun k _ k0 => by rw [hi k k0, zero_mul]) (by simp)] at o
        refine (mul_eq_zero.1 o).resolve_left fun h0 => h.ne_zero v ?_
        rw [← inner_self_eq_zero (𝕜 := ℝ), inn]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases k0 : k = i
        · rw [k0, h0, zero_mul]
        · rw [hi k k0, zero_mul]
      have ci := coord hi uz0
      have cj := coord hj wz0
      have ij : i ≠ j := by
        rintro rfl
        have a1 := (ax n ⟨i, hi⟩ ⟨i, hj⟩).2
        have fr : TriangleRules.IsFrame (e 0) (e 1) (e 2) := ⟨he.1 0, he.1 1, he.1 2, he.2 (by decide), he.2 (by decide), he.2 (by decide)⟩
        have inn : ∀ u w : E, ⟪u, w⟫_ℝ = ∑ i, ⟪e i, u⟫_ℝ * ⟪e i, w⟫_ℝ := by
          intro u w
          rw [fr.inner u w, Fin.sum_univ_three, real_inner_comm u, real_inner_comm u, real_inner_comm u, real_inner_comm w, real_inner_comm w, real_inner_comm w]
        have nz : ∀ v, (∀ j, j ≠ i → ⟪e j, x v⟫_ℝ = 0) → ⟪e i, x v⟫_ℝ ≠ 0 := fun v hv h0 => h.ne_zero v (by
          rw [← inner_self_eq_zero (𝕜 := ℝ), inn]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases k0 : k = i
          · rw [k0, h0, zero_mul]
          · rw [hv k k0, zero_mul])
        rw [inn, Finset.sum_eq_single i (fun k _ k0 => by rw [hi k k0, zero_mul]) (by simp)] at a1
        exact (mul_ne_zero (nz u hi) (nz w hj)) a1
      have oz : OnAxis x e z := by
        obtain ⟨k, ki, kj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by clear hi hj ci cj; revert i j; decide
        refine ⟨k, fun l hl => ?_⟩
        have : l = i ∨ l = j := by clear hi hj ci cj; revert i j k l; decide
        rcases this with rfl | rfl <;> assumption
      have le : (avoid x e).card ≤ (off x {u, w, z}).card := Finset.card_le_card fun t ht => by
        obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
        refine Finset.mem_filter.2 ⟨t1, fun b hb bt => t2 b bt ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        exacts [⟨i, hi⟩, ⟨j, hj⟩, oz]
      have := eight_base C R hc h30 hz
      omega
  · push Not at h1
    by_cases h2 : ∃ u, OnAxis x e u
    · obtain ⟨u, hu⟩ := h2
      have b1 := nine h u
      have b2 := NineOff.count_one (x := x) u
      refine le_trans (by omega) (Finset.card_le_card (s := (bases (orthGraph x)).filter fun t => u ∉ t) fun t ht => ?_)
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_filter.2 ⟨t1, fun v hv o => h1 u v (by rintro rfl; exact t2 hv) hu o⟩
    · push Not at h2
      have : avoid x e = bases (orthGraph x) := Finset.filter_true_of_mem fun t _ v _ => h2 v
      rw [this]; unfold numB at h12; omega

theorem mem_avoid {e : Fin 3 → E} {t : Finset V} : t ∈ avoid x e ↔ t ∈ bases (orthGraph x) ∧ ∀ v ∈ t, ¬OnAxis x e v := by
  unfold avoid; simp only [Finset.mem_filter]

/-- Passing to a part can only lose bases off a frame. -/
theorem avoid_part_le (h : IsKS x) (P : V → Prop) [F : Fintype {v // P v}] (e : Fin 3 → E) : (avoid (fun v : {v // P v} => x v) e).card ≤ (avoid x e).card := by
  obtain rfl : F = Subtype.fintype P := Subsingleton.elim _ _
  rw [← Finset.card_map (Finset.mapEmbedding (Function.Embedding.subtype P)).toEmbedding]
  refine Finset.card_le_card fun t ht => ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
  obtain ⟨h1, h2⟩ := mem_avoid.1 hs
  rw [(SixUntouched.part_rays (rays h) P).2] at h1
  exact mem_avoid.2 ⟨SixUntouched.lift_bases.1 h1, SixUntouched.forall_lift.2 h2⟩

/-- **The theorem of 057zj**, in the form in which other libraries assume it. -/
theorem eightOff (C : Cited) (R : Runs) : NineOff.EightOff := by
  intro V _ x h h30 e he
  obtain ⟨s, hs⟩ := TwoRings.exists_critical_sub h
  have c : Fintype.card {v // v ∈ s} ≤ 30 := (Fintype.card_subtype_le _).trans h30
  exact (eight_critical C R hs c he).trans (avoid_part_le h (fun v => v ∈ s) e)

/-! ### The inequalities stated with the theorem -/

/-- `∑ r(v) ≤ T - 6` at a present frame, and **`∑ r(v)² ≤ T (T - 6)`**. -/
theorem squares (C : Cited) (R : Runs) (h : IsKS x) (h30 : Fintype.card V ≤ 30) :
    (∀ t ∈ bases (orthGraph x), ∑ v ∈ t, mul (orthGraph x) v + 6 ≤ numB x) ∧ ∑ v, mul (orthGraph x) v ^ 2 + 6 * numB x ≤ numB x * numB x := by
  have b0 : ∀ t ∈ bases (orthGraph x), ∑ v ∈ t, mul (orthGraph x) v + 6 ≤ numB x := fun t ht => by
    have := NineOff.eight_base (eightOff C R) h h30 ht
    have := NineOff.count_base h ht
    omega
  refine ⟨b0, ?_⟩
  have e : ∑ v, mul (orthGraph x) v ^ 2 = ∑ t ∈ bases (orthGraph x), ∑ v ∈ t, mul (orthGraph x) v := by
    have : ∀ t : Finset V, ∑ v ∈ t, mul (orthGraph x) v = ∑ v, if v ∈ t then mul (orthGraph x) v else 0 := fun t => by simp
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← NineOff.mul_eq, pow_two]
  have b := Finset.sum_le_sum fun t ht => b0 t ht
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at b
  rw [e]; unfold numB at *; linarith

/-- **`r(u) + r(w) ≤ T - 7` for two rays at a right angle**; equality needs a third ray of the base, which is private. -/
theorem pair_bound (C : Cited) (R : Runs) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {u w : V} (a : (orthGraph x).Adj u w) :
    mul (orthGraph x) u + mul (orthGraph x) w + 7 ≤ numB x ∧
      (mul (orthGraph x) u + mul (orthGraph x) w + 7 = numB x → ∃ z, {u, w, z} ∈ bases (orthGraph x) ∧ mul (orthGraph x) z = 1) := by
  rcases NineOff.extra_or_base a with a | ⟨z, hz, uw, uz, wz⟩
  · have := NineOff.eight_extra (eightOff C R) h h30 a
    have := NineOff.count_extra a
    omega
  · have b := (squares C R h h30).1 _ hz
    rw [sum_three uw uz wz] at b
    have : 1 ≤ mul (orthGraph x) z := by rw [NineOff.mul_eq]; exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hz, by simp⟩⟩
    exact ⟨by omega, fun e => ⟨z, hz, by omega⟩⟩

end EightOffFrame
