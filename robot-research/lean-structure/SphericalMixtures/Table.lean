import SphericalMixtures.HullData
import SevenAndThree.Shapes

/-! # The exact hull through ten vertices, and the constants of the table that work -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares Finset
open SevenAndThree (RealRays NoSquare)

namespace SphericalMixtures
open Data

section
variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
theorem Data.RulesIf.iso {W : Type} {H : SimpleGraph W} (e : G ≃g H) {P Q : Prop} {p : V → ℝ} (h : RulesIf P Q G p) : RulesIf P Q H fun w => p (e.symm w) where
  nonneg w := h.nonneg _
  base u v w a b c := h.base _ _ _ (e.symm.map_rel_iff.2 a) (e.symm.map_rel_iff.2 b) (e.symm.map_rel_iff.2 c)
  edge v w a := h.edge _ _ (e.symm.map_rel_iff.2 a)
  pentagon k r i a := h.pentagon k (fun j => e.symm (r j)) (e.symm.injective.comp i) fun j => e.symm.map_rel_iff.2 (a j)
  clifton k x y a b c a' b' c' l := h.clifton k _ _ (e.symm a) (e.symm b) (e.symm c) (e.symm a') (e.symm b') (e.symm c')
    ⟨⟨e.symm.map_rel_iff.2 l.base.1, e.symm.map_rel_iff.2 l.base.2.1, e.symm.map_rel_iff.2 l.base.2.2⟩,
     ⟨e.symm.map_rel_iff.2 l.base'.1, e.symm.map_rel_iff.2 l.base'.2.1, e.symm.map_rel_iff.2 l.base'.2.2⟩,
     fun v hv hv' => l.disjoint (e v) (hv.imp (fun q => by rw [q, e.apply_symm_apply]) (Or.imp (fun q => by rw [q, e.apply_symm_apply]) fun q => by rw [q, e.apply_symm_apply]))
       (hv'.imp (fun q => by rw [q, e.apply_symm_apply]) (Or.imp (fun q => by rw [q, e.apply_symm_apply]) fun q => by rw [q, e.apply_symm_apply])),
     ⟨e.symm.map_rel_iff.2 l.left.1, e.symm.map_rel_iff.2 l.left.2⟩, ⟨e.symm.map_rel_iff.2 l.right.1, e.symm.map_rel_iff.2 l.right.2⟩, e.symm.map_rel_iff.2 l.outputs⟩
  plane x y a i b n k := h.plane _ (fun j => e.symm (y j)) (fun j => e.symm (a j)) (e.symm.injective.comp i) (fun i j ij => e.symm.map_rel_iff.2 (b i j ij))
    (fun i => fun q => n i (e.symm.injective q)) fun i => ⟨e.symm.map_rel_iff.2 (k i).1, e.symm.map_rel_iff.2 (k i).2⟩

theorem mixture_empty [IsEmpty V] (p : V → ℝ) : Mixture G p := by
  have c : IsColouring G ∅ := ⟨fun v => isEmptyElim v, fun t ht => by
    obtain ⟨u, -⟩ := SimpleGraph.is3Clique_iff.1 ht; exact isEmptyElim u⟩
  have e : p = ind ∅ := funext fun v => isEmptyElim v
  rw [e]; exact ⟨_, mix_single c⟩

/-- **The hull theorem, with pentagons asked for only from eight vertices, gadgets only at ten.** -/
theorem hull (lc : ListComplete) (sq : NoSquare G) (cov : Covered G) (h10 : Fintype.card V ≤ 10) {p : V → ℝ} (R : RulesIf (8 ≤ Fintype.card V) (10 ≤ Fintype.card V) G p) : Mixture G p := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
  · have := Fintype.card_eq_zero_iff.1 h0; exact mixture_empty p
  · obtain ⟨g, hg, ⟨e⟩⟩ := lc V G sq cov h0 h10
    rw [← datas_listed] at hg
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hg
    have card : Fintype.card V = D.n := by rw [Fintype.card_congr e.toEquiv, Fintype.card_fin]
    have R' := R.iso e
    have R'' : RulesIf (D.hasPent = true) (D.hasClif = true) (graphOf D.n D.edges) fun w => p (e.symm w) :=
      { R' with
        pentagon := fun k => R'.pentagon (by
          by_contra hn
          rw [(datas_small D hD).1 (by omega)] at k; cases k)
        clifton := fun k => R'.clifton (by
          by_contra hn
          rw [(datas_small D hD).2 (by omega)] at k; cases k) }
    have := (mixture (datas_ok D hD) R'').iso e
    simpa using this

theorem exactHull (lc : ListComplete) : ExactHull := fun _ _ _ sq cov h p =>
  ⟨rules_of_mixture, fun R => hull lc sq cov h ⟨R.nonneg, R.base, R.edge, fun _ => R.pentagon, fun _ => R.clifton, R.plane⟩⟩

end

theorem works_of (lc : ListComplete) {V : Type} [Fintype V] {x : V → E} (hx : RealRays x) (cov : Covered (orthGraph x)) (h10 : Fintype.card V ≤ 10) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (h8 : 8 ≤ Fintype.card V → s ≤ 1 / (3 * √5 - 5)) (hc : 10 ≤ Fintype.card V → s ≤ 1 / 2) : Works x s :=
  ⟨h0, h1, fun _ hu => hull lc (SevenAndThree.noSquare hx.1 hx.2) cov h10
    ⟨noisy_nonneg h0 h1, fun _ _ _ => noisy_base hx.1 hu, fun _ _ => noisy_edge hx.1 hu h0 h1, fun k _ _ => noisy_pentagon hx.1 hu h0 (h8 k),
      fun k _ _ _ _ _ _ _ _ => noisy_clifton hx.1 hu h0 (hc k), fun _ _ _ _ hb _ => noisy_plane hx.1 hu h0 h1 hb⟩⟩

theorem root_bounds : 2 < √5 ∧ √5 < 7 / 3 := ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

theorem half_lt : (1 : ℝ) / 2 < 1 / (3 * √5 - 5) := one_div_lt_one_div_of_lt (by linarith [root_bounds.1]) (by linarith [root_bounds.2])
theorem lt_one : 1 / (3 * √5 - 5) < 1 := by rw [div_lt_one (by linarith [root_bounds.1])]; linarith [root_bounds.1]

theorem guaranteed_seven (lc : ListComplete) : Guaranteed 7 1 := fun _ _ _ hx cov h => works_of lc hx cov (by omega) zero_le_one le_rfl (fun k => by omega) fun k => by omega

theorem guaranteed_nine (lc : ListComplete) : Guaranteed 9 (1 / (3 * √5 - 5)) := fun _ _ _ hx cov h =>
  works_of lc hx cov (by omega) (by linarith [half_lt]) lt_one.le (fun _ => le_rfl) fun k => by omega

theorem guaranteed_ten (lc : ListComplete) : Guaranteed 10 (1 / 2) := fun _ _ _ hx cov h =>
  works_of lc hx cov h (by norm_num) (by norm_num) (fun _ => half_lt.le) fun _ => le_rfl

/-- **A proper three-colouring gives the uniform point.** -/
theorem uniform_of_colorable {V : Type} [Fintype V] {G : SimpleGraph V} (h : G.Colorable 3) : Mixture G fun _ => 1 / 3 := by
  classical
  obtain ⟨C⟩ := h
  have col : ∀ k : Fin 3, IsColouring G (univ.filter fun v => C v = k) := fun k => by
    refine ⟨fun v hv w hw a => C.valid a ?_, fun t ht => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hv hw; rw [hv, hw]
    · obtain ⟨u, v, w, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
      have n1 := C.valid h1; have n2 := C.valid h2; have n3 := C.valid h3
      have : ∀ a b c k : Fin 3, a ≠ b → a ≠ c → b ≠ c → k = a ∨ k = b ∨ k = c := by decide
      rcases this _ _ _ k n1 n2 n3 with e | e | e
      exacts [⟨u, by simp, by simp [e]⟩, ⟨v, by simp, by simp [e]⟩, ⟨w, by simp, by simp [e]⟩]
  have := Mix.average (w := fun _ : Fin 3 => (1 / 3 : ℝ)) (fun _ => by norm_num) (by simp) fun k => mix_single (col k)
  suffices e : (fun _ : V => (1 / 3 : ℝ)) = fun v => ∑ k : Fin 3, 1 / 3 * ind (univ.filter fun v => C v = k) v by rw [e]; exact ⟨_, this⟩
  ext v; rw [← mul_sum]
  have : ∑ k : Fin 3, ind (univ.filter fun v => C v = k) v = 1 := by simp [ind]
  rw [this, mul_one]

theorem guaranteed_sixteen (tc : ThreeColours16) : Guaranteed 16 0 := fun _ _ x hx cov h => ⟨le_rfl, zero_le_one, fun u _ => by
  have e : noisy x 0 u = fun _ => 1 / 3 := by ext v; simp [noisy]
  rw [e]; exact uniform_of_colorable (tc _ x hx cov h)⟩

theorem Guaranteed.mono {m n : ℕ} {s : ℝ} (h : Guaranteed n s) (k : m ≤ n) : Guaranteed m s := fun V _ x hx cov l => h V x hx cov (l.trans k)

end SphericalMixtures
