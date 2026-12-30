import EqualProducts.Geometry
import EqualProducts.Minimal
/-! Sections 2 to 4: the rays of a minimal system among the 133 have the property `Good`. -/
namespace EqualProducts

/-- A minimal system in coordinates, with condition (1) and at most 32 rays. -/
structure Conf {W : Type} [Fintype W] (y : W → R3) : Prop where
  ne : ∀ v, y v ≠ 0
  npar : ∀ v w, v ≠ w → ∀ r : ℝ, ¬∀ i, y w i = r * y v i
  card : Fintype.card W ≤ 32
  eqp : ∀ v w, In (y v) → In (y w) → dot (y v) (y w) = 0 → EqProd (y v) (y w)
  uncol : ∀ c : Set W, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → dot (y v) (y w) ≠ 0) →
    ∃ u v w, dot (y u) (y v) = 0 ∧ dot (y u) (y w) = 0 ∧ dot (y v) (y w) = 0 ∧ u ∉ c ∧ v ∉ c ∧ w ∉ c
  base : ∀ v, ∃ a b, dot (y v) (y a) = 0 ∧ dot (y v) (y b) = 0 ∧ dot (y a) (y b) = 0
  third : ∀ v a b, ∃ u, dot (y v) (y u) = 0 ∧ u ≠ a ∧ u ≠ b

open Classical in
/-- The rays among the 133. -/
noncomputable def rays {W : Type} (y : W → R3) : Finset ℕ := (Finset.range 133).filter fun n => ∃ w, G (y w) n

theorem mem_rays {W : Type} {y : W → R3} {n : ℕ} : n ∈ rays y ↔ ∃ w, G (y w) n := by
  classical
  unfold rays; rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.choose_spec.1, h⟩⟩

variable {W : Type} [Fintype W] {y : W → R3}

theorem G.same {v w : R3} {n : ℕ} (h : G v n) (h' : G w n) : ∃ r : ℝ, ∀ i, w i = r * v i := by
  obtain ⟨-, r, hr, e⟩ := h; obtain ⟨-, s, hs, f⟩ := h'
  exact ⟨s / r, fun i => by rw [e, f]; field_simp⟩

theorem Conf.inj (c : Conf y) {v w : W} {n : ℕ} (h : G (y v) n) (h' : G (y w) n) : v = w := by
  by_contra ne
  obtain ⟨r, hr⟩ := h.same h'
  exact c.npar v w ne r hr

/-- **The form of the interiors** (section 1). -/
theorem Conf.form (c : Conf y) (v : W) (hv : In (y v)) : ∃ i, InI i (y v) := by
  obtain ⟨a, b, va, vb, ab⟩ := c.base v
  rcases kinds (c.ne a) with ⟨i, ka⟩ | ⟨i, ka⟩ | ka
  · exact absurd va (in_ax hv ka)
  · rcases kinds (c.ne b) with ⟨l, kb⟩ | ⟨l, kb⟩ | kb
    · exact absurd vb (in_ax hv kb)
    · have := pl_pl ka kb ab; subst this
      obtain ⟨j, k, d⟩ := ex_D l
      rw [dot_comm, d.dot, ka.1] at va; rw [dot_comm, d.dot, kb.1] at vb; rw [d.dot, ka.1] at ab
      exact (flat3 (a := y b j) (c := y v j) (y := y a k) (kb.2 k d.2.1.symm) (hv k) (ka.2 j d.1.symm) (by linarith) (by linarith) (by linarith)).elim
    · obtain ⟨j, k, d⟩ := ex_D i
      exact ⟨i, InI.of d hv (base_plane d ka hv kb (by rw [dot_comm]; exact va) ab vb (c.eqp v b hv kb vb)).1⟩
  · rcases kinds (c.ne b) with ⟨l, kb⟩ | ⟨l, kb⟩ | kb
    · exact absurd vb (in_ax hv kb)
    · obtain ⟨j, k, d⟩ := ex_D l
      exact ⟨l, InI.of d hv (base_plane d kb hv ka (by rw [dot_comm]; exact vb) (by rw [dot_comm]; exact ab) va (c.eqp v a hv ka va)).1⟩
    · obtain ⟨i, h, -⟩ := base_int hv ka kb va vb ab (c.eqp v a hv ka va) (c.eqp v b hv kb vb) (c.eqp a b ka kb ab)
      exact ⟨i, h⟩

/-- **Every test fails inside the 133** (sections 2 and 3). -/
theorem Conf.test (c : Conf y) {a A o e : ℕ} (hA : A < 3) (ho : o < 2) (he : e < 2) (va : valid a A o e = true) :
    ∃ b, b < 440 ∧ viol a b = true ∧ Full b (rays y) := by
  by_contra no
  push Not at no
  have va : valid a (⟨A, hA⟩ : Fin 3).val o e = true := va
  obtain ⟨u, v, w, uv, uw, vw, n1, n2, n3⟩ := c.uncol {w | sel a ⟨A, hA⟩ o e (y w)} (by
    intro v hv w hw ne h0
    refine pair_ok va ho he (c.ne v) (c.ne w) (c.form v) (c.form w) (fun h h' => c.eqp v w h h' h0)
      (fun h h' => c.eqp w v h h' (by rw [dot_comm]; exact h0)) h0 ?_ ⟨hv, hw⟩
    rintro n m gn gm ⟨bn, bm⟩
    obtain ⟨b, hb, e⟩ := edge_index gn.1 gm.1 ((gn.od gm).2 h0)
    refine no b (by omega) ?_ ?_
    · unfold viol
      rw [show Nat.ble 366 b = false by rw [← Bool.not_eq_true, Nat.ble_eq]; omega, Bool.cond_false, sub_iff]
      intro x hx
      rcases (e x).1 hx with rfl | rfl <;> assumption
    · intro x hx
      rcases (e x).1 hx with rfl | rfl
      · exact mem_rays.2 ⟨v, gn⟩
      · exact mem_rays.2 ⟨w, gm⟩)
  have n1 : ¬sel a ⟨A, hA⟩ o e (y u) := n1
  have n2 : ¬sel a ⟨A, hA⟩ o e (y v) := n2
  have n3 : ¬sel a ⟨A, hA⟩ o e (y w) := n3
  have q : ∀ v w, dot (y v) (y w) = 0 → In (y v) → In (y w) → EqProd (y v) (y w) := fun v w h0 h h' => c.eqp v w h h' h0
  have cm : ∀ {v w}, dot (y v) (y w) = 0 → dot (y w) (y v) = 0 := fun h => by rw [dot_comm]; exact h
  by_cases gu : ∃ n, G (y u) n
  · by_cases gv : ∃ n, G (y v) n
    · by_cases gw : ∃ n, G (y w) n
      · obtain ⟨n, gu⟩ := gu; obtain ⟨m, gv⟩ := gv; obtain ⟨l, gw⟩ := gw
        rw [sel_grid gu] at n1; rw [sel_grid gv] at n2; rw [sel_grid gw] at n3
        obtain ⟨b, b1, b2, e⟩ := base_index gu.1 gv.1 gw.1 ((gu.od gv).2 uv) ((gu.od gw).2 uw) ((gv.od gw).2 vw)
        refine no b b2 ?_ ?_
        · unfold viol
          rw [show Nat.ble 366 b = true by rw [Nat.ble_eq]; exact b1, Bool.cond_true, Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro x
          rw [Nat.zero_testBit, ← Bool.not_eq_true, ← bit_iff, bit_land, e]
          rintro ⟨rfl | rfl | rfl, h⟩ <;> contradiction
        · intro x hx
          rcases (e x).1 hx with rfl | rfl | rfl
          · exact mem_rays.2 ⟨u, gu⟩
          · exact mem_rays.2 ⟨v, gv⟩
          · exact mem_rays.2 ⟨w, gw⟩
      · have := base_aux va ho he (c.ne w) (c.ne u) (c.ne v) (q _ _ (cm uw)) (q _ _ (cm vw)) (q _ _ uv) (cm uw) (cm vw) uv gw
        tauto
    · have := base_aux va ho he (c.ne v) (c.ne u) (c.ne w) (q _ _ (cm uv)) (q _ _ vw) (q _ _ uw) (cm uv) vw uw gv
      tauto
  · have := base_aux va ho he (c.ne u) (c.ne v) (c.ne w) (q _ _ uv) (q _ _ uw) (q _ _ vw) uv uw vw gu
    tauto

/-- What ray `n ≥ 9` looks like. -/
theorem late {v : R3} {n : ℕ} (g : G v n) (h9 : 9 ≤ n) (hv : v ≠ 0) : In v ∨ ∃ i j k, D i j k ∧ Pl i v ∧ ∃ m : ℤ, ex v j k = m ∧ m ≠ 0 ∧ (bit LV n = true → -2 ≤ m ∧ m ≤ 2) := by
  have hl : ∀ i j k : Fin 3, D i j k → v i = 0 → cab n i = 0 ∧ cab n j ≠ 0 ∧ cab n j ≠ cab n k ∧ (bit LV n = true → cab n j ≤ cab n k + 2) :=
    fun i j k d h => ⟨(g.zero i).1 h, ray_late n g.1 h9 i j k d ((g.zero i).1 h)⟩
  rcases kinds hv with ⟨i, k⟩ | ⟨i, k⟩ | k
  · obtain ⟨j, l, d⟩ := ex_D i
    have := hl j l i d.r1 (k.2 j d.1.symm)
    exact absurd ((g.zero l).1 (k.2 l d.2.1.symm)) this.2.1
  · right
    obtain ⟨j, l, d⟩ := ex_D i
    obtain ⟨h1, h2, h3, h4⟩ := hl i j l d k.1
    obtain ⟨-, h2', -, h4'⟩ := hl i l j d.s k.1
    refine ⟨i, j, l, d, k, _, g.ex h2 h2', by omega, fun h => ?_⟩
    have := h4 h; have := h4' h; omega
  · exact .inl k

theorem Conf.good (c : Conf y) : Good (rays y) where
  card := by
    classical
    refine le_trans ?_ c.card
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun n => if h : ∃ w, G (y w) n then h.choose else (c.uncol ∅ (by simp)).choose) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    intro n hn m hm h
    have hn := mem_rays.1 (Finset.mem_coe.1 hn); have hm := mem_rays.1 (Finset.mem_coe.1 hm)
    simp only [hn, hm, dite_true] at h
    have g1 := hn.choose_spec; have g2 := hm.choose_spec
    rw [← h] at g2; exact g1.unique g2
  test := fun a A o e hA ho he va => c.test hA ho he va
  base := by
    intro i hi h9
    obtain ⟨v, g⟩ := mem_rays.1 hi
    obtain ⟨a, b, va, vb, ab⟩ := c.base v
    have nb : (∃ m, G (y a) m) ∧ ∃ m, G (y b) m := by
      rcases late g h9 (c.ne v) with k | ⟨i, j, k, d, kv, m, h1, h2, -⟩
      · exact ⟨nbr_in g k (c.ne a) (c.form v) (c.form a) (fun h h' => c.eqp v a h h' va) va,
          nbr_in g k (c.ne b) (c.form v) (c.form b) (fun h h' => c.eqp v b h h' vb) vb⟩
      · exact nbr_base g d kv (by rw [h1]; exact_mod_cast h2) (c.ne a) (c.ne b) va vb ab (fun h h' => c.eqp a b h h' ab)
    obtain ⟨⟨m, gm⟩, l, gl⟩ := nb
    obtain ⟨t, t1, t2, e⟩ := base_index g.1 gm.1 gl.1 ((g.od gm).2 va) ((g.od gl).2 vb) ((gm.od gl).2 ab)
    refine ⟨g.1, t, t1, t2, (e i).2 (.inl rfl), fun x hx => ?_⟩
    rcases (e x).1 hx with rfl | rfl | rfl
    · exact hi
    · exact mem_rays.2 ⟨a, gm⟩
    · exact mem_rays.2 ⟨b, gl⟩
  third := by
    intro i t h9 lv t1 t2 it ft
    obtain ⟨p, q, r, hp, hq, hr, o1, o2, o3, e⟩ := base_rays t1 t2
    have main : ∀ p q r, od p q = true → od p r = true → od q r = true → (∀ x, bit (blk t) x = true ↔ x = p ∨ x = q ∨ x = r) → i = p →
        ∃ e, e < 366 ∧ bit (blk e) i = true ∧ Full e (rays y) ∧ ¬sub (blk e) (blk t) = true := by
      intro p q r o1 o2 o3 e ip
      subst ip
      obtain ⟨v, g⟩ := mem_rays.1 (ft i ((e i).2 (.inl rfl)))
      obtain ⟨a, ga⟩ := mem_rays.1 (ft q ((e q).2 (.inr (.inl rfl))))
      obtain ⟨b, gb⟩ := mem_rays.1 (ft r ((e r).2 (.inr (.inr rfl))))
      obtain ⟨u, vu, ua, ub⟩ := c.third v a b
      obtain ⟨m, gm⟩ : ∃ m, G (y u) m := by
        rcases late g h9 (c.ne v) with k | ⟨i, j, k, d, kv, m, h1, h2, h3⟩
        · exact nbr_in g k (c.ne u) (c.form v) (c.form u) (fun h h' => c.eqp v u h h' vu) vu
        · exact nbr_pl d kv h1 h2 (h3 lv).1 (h3 lv).2 (c.ne u) (c.form u) vu
      have od1 := (g.od gm).2 vu
      obtain ⟨s, hs, f⟩ := edge_index g.1 gm.1 od1
      refine ⟨s, hs, (f i).2 (.inl rfl), fun x hx => ?_, fun h => ?_⟩
      · rcases (f x).1 hx with rfl | rfl
        · exact mem_rays.2 ⟨v, g⟩
        · exact mem_rays.2 ⟨u, gm⟩
      · rcases (e m).1 (sub_iff.1 h m ((f m).2 (.inr rfl))) with rfl | rfl | rfl
        · exact od_self g.1 od1
        · exact ua (c.inj gm ga)
        · exact ub (c.inj gm gb)
    rcases (e i).1 it with h | h | h
    · exact main p q r o1 o2 o3 e h
    · exact main q p r (od_comm p q ▸ o1) o3 o2 (fun x => (e x).trans (by tauto)) h
    · exact main r p q (od_comm p r ▸ o2) (od_comm q r ▸ o3) o1 (fun x => (e x).trans (by tauto)) h

end EqualProducts
