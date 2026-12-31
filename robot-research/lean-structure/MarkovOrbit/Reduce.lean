import MarkovOrbit.System
/-! From an uncolourable system in Euclidean space to a minimal system in coordinates. -/
open scoped InnerProductSpace
open TriangleRules EqualProducts SingleOrbit
namespace MarkovOrbit

/-- A minimal uncolourable set has no repeated rays. -/
theorem min_npar {V : Type} {y : V → R3} {Y : Finset V} (h0 : ∀ v, y v ≠ 0) (h : Unc y Y) (hY : ∀ Z ⊂ Y, ¬Unc y Z) {v w : V} (hv : v ∈ Y)
    (hw : w ∈ Y) (ne : v ≠ w) (r : ℝ) : ¬∀ i, y w i = r * y v i := by
  intro e
  have r0 : r ≠ 0 := by rintro rfl; exact h0 w (by ext i; rw [e]; simp)
  have dw : ∀ u, dot (y w) u = r * dot (y v) u := fun u => by unfold dot; simp only [e]; ring
  have dz : ∀ u, dot (y w) u = 0 ↔ dot (y v) u = 0 := fun u => by rw [dw]; simp [r0]
  have dz' : ∀ u, dot u (y w) = 0 ↔ dot u (y v) = 0 := fun u => by rw [dot_comm, dz, dot_comm]
  obtain ⟨c, h1, -, h3, h4⟩ := drop hY hw
  -- `w` gets the value of `v`
  obtain ⟨a, ha, b, hb, d, hd, e1, e2, e3, n1, n2, n3⟩ := h {u | u ∈ c ∨ (u = w ∧ v ∈ c)} (by
    have self : dot (y v) (y v) ≠ 0 := dot_self_ne (h0 v)
    rintro p (hp | ⟨rfl, hp⟩) q (hq | ⟨rfl, hq⟩) pq
    · exact h3 p hp q hq pq
    · rw [Ne, dz']
      by_cases k : p = v
      · rw [k]; exact self
      · exact h3 p hp v hq k
    · rw [Ne, dz]
      by_cases k : v = q
      · rw [← k]; exact self
      · exact h3 v hp q hq k
    · exact absurd rfl pq)
  simp only [Set.mem_ofPred_eq, not_or, not_and] at n1 n2 n3
  have ns : ∀ {u}, dot (y u) (y u) ≠ 0 := dot_self_ne (h0 _)
  by_cases k1 : a = w
  · subst k1
    have kb : b ≠ a := by rintro rfl; exact ns e1
    have kd : d ≠ a := by rintro rfl; exact ns e2
    have := h4 v hv b hb d hd ne kb kd ((dz _).1 e1) ((dz _).1 e2) e3
    have := n1.2 rfl; tauto
  by_cases k2 : b = w
  · subst k2
    have kd : d ≠ b := by rintro rfl; exact ns e3
    have := h4 a ha v hv d hd k1 ne kd ((dz' _).1 e1) e2 ((dz _).1 e3)
    have := n2.2 rfl; tauto
  by_cases k3 : d = w
  · subst k3
    have := h4 a ha b hb v hv k1 k2 ne e1 ((dz' _).1 e2) ((dz' _).1 e3)
    have := n3.2 rfl; tauto
  have := h4 a ha b hb d hd k1 k2 k3 e1 e2 e3; tauto

/-- **Section 1**: the entries of a triple of the Markov tree are coprime in pairs. -/
theorem markov_coprime {m : Fin 3 → ℤ} (h : Markov m) : ∀ i j, i ≠ j → IsCoprime (m i) (m j) := by
  induction h with
  | root => intro i j _; exact isCoprime_one_left
  | @move i m _ ih =>
    have key : ∀ i j k : Fin 3, D i j k → IsCoprime (3 * m j * m k - m i) (m j) ∧ IsCoprime (3 * m j * m k - m i) (m k) := by
      intro i j k d
      constructor
      · have := (ih i j d.1).neg_left.add_mul_right_left (3 * m k)
        rwa [show -m i + 3 * m k * m j = 3 * m j * m k - m i by ring] at this
      · have := (ih i k d.2.1).neg_left.add_mul_right_left (3 * m j)
        rwa [show -m i + 3 * m j * m k = 3 * m j * m k - m i by ring] at this
    obtain ⟨p, q⟩ := key i (i + 1) (i + 2) (by revert i; unfold D; decide)
    intro a b ab
    have cov : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
    by_cases ha : a = i
    · have hb : b ≠ i := fun h => ab (ha.trans h.symm)
      simp only [ha, ite_true, hb, ite_false]
      rcases cov i b with h | h | h
      exacts [absurd h hb, h ▸ p, h ▸ q]
    · by_cases hb : b = i
      · simp only [ha, ite_false, hb, ite_true]
        rcases cov i a with h | h | h
        exacts [absurd h ha, h ▸ p.symm, h ▸ q.symm]
      · simp only [ha, ite_false, hb]; exact ih a b ab

variable {V : Type} {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

/-- **Interior rays of the orbit of `(1,1,1)` are signed Markov triples.** -/
theorem mk_of {p : E} (hp : Interior b p) {m : Fin 3 → ℤ} {t : ℝ} (hm : Markov m) (ht : 0 < t) (e : ∀ i, |⟪b i, p⟫_ℝ| = t * m i) :
    Mk (co b p) := by
  have mp : ∀ i, 0 < m i := fun i => by
    have h1 := abs_pos.2 (hp i); rw [e] at h1
    exact_mod_cast (pos_iff_pos_of_mul_pos h1).1 ht
  let s : Fin 3 → ℤ := fun i => if 0 < ⟪b i, p⟫_ℝ then 1 else -1
  have s1 : ∀ i, s i = 1 ∨ s i = -1 := fun i => by simp only [s]; split_ifs <;> simp
  have ab : ∀ i, |s i * m i| = m i := fun i => by
    rcases s1 i with h | h <;> rw [h] <;> simp [abs_of_pos (mp i)]
  refine ⟨fun i => s i * m i, t, ⟨fun i => ?_, ?_, fun i j ij => ?_⟩, ht.ne', fun i => ?_⟩
  · refine mul_ne_zero ?_ (mp i).ne'
    rcases s1 i with h | h <;> rw [h] <;> norm_num
  · simp only [ab]
    have := hm.eq
    have q : ∀ i, (s i * m i) ^ 2 = m i ^ 2 := fun i => by rcases s1 i with h | h <;> rw [h] <;> ring
    rw [q, q, q]; linarith
  · have u : ∀ i, IsUnit (s i) := fun i => by rcases s1 i with h | h <;> rw [h] <;> decide
    exact (isCoprime_mul_unit_left_left (u i) _ _).2 ((isCoprime_mul_unit_left_right (u j) _ _).2 (markov_coprime hm i j ij))
  · show ⟪b i, p⟫_ℝ = _
    have := e i
    simp only [s]
    by_cases q : 0 < ⟪b i, p⟫_ℝ
    · rw [abs_of_pos q] at this; rw [ite_eq_left q, this]; push_cast; ring
    · rw [abs_of_nonpos (not_lt.1 q)] at this; simp only [q, ite_false]; push_cast; linarith

/-- **Section 1**: in an uncolourable system with one orbit all interior rays are signed Markov triples (061). -/
theorem markov_of_orbit (h0 : ∀ v, x v ≠ 0) (hu : Uncolourable x) (h1 : OneOrbit b x) (v : V) (hv : Interior b (x v)) :
    Mk (co b (x v)) := by
  obtain ⟨-, hm⟩ := single_orbit_markov b h0 hu h1
  obtain ⟨m, t, M, ht, e⟩ := hm v hv
  exact mk_of b hv M ht e

/-- **The reduction**: a finite uncolourable system all of whose interior rays are signed Markov triples contains a minimal system in
coordinates. -/
theorem reduce [Fintype V] (h0 : ∀ v, x v ≠ 0) (hu : Uncolourable x) (hm : ∀ v, Interior b (x v) → Mk (co b (x v))) :
    ∃ (W : Type) (_ : Fintype W) (f : W → V), Function.Injective f ∧ Sys fun w => co b (x (f w)) := by
  classical
  let y : V → R3 := fun v => co b (x v)
  have hu : Unc y Finset.univ := by
    intro c hc
    by_contra no
    push Not at no
    refine hu ⟨c, fun v hv w hw ne => by rw [← co_dot b]; exact hc v hv w hw ne, fun u v w _ _ _ p1 p2 p3 => ?_⟩
    rw [← co_dot b] at p1 p2 p3
    by_cases q1 : u ∈ c
    · exact .inl q1
    by_cases q2 : v ∈ c
    · exact .inr (.inl q2)
    · exact .inr (.inr (no u (Finset.mem_univ _) v (Finset.mem_univ _) w (Finset.mem_univ _) p1 p2 p3 q1 q2))
  have ne : ∀ v, y v ≠ 0 := fun v h => h0 v (EqualProducts.co_inj b fun i => by simpa [y, co] using congrFun h i)
  obtain ⟨Y, -, hY, hmin⟩ := exists_min hu
  refine ⟨{v // v ∈ Y}, inferInstance, Subtype.val, Subtype.val_injective, ?_⟩
  exact {
    ne := fun v => ne v
    npar := fun v w hvw r => min_npar ne hY hmin v.2 w.2 (fun e => hvw (Subtype.ext e)) r
    int := fun v hv => hm v.1 hv
    uncol := fun s hs => by
      obtain ⟨u, hu, v, hv, w, hw, p1, p2, p3, n1, n2, n3⟩ := hY (Subtype.val '' s) (by
        rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ ne
        exact hs v hv w hw fun e => ne (congrArg _ e))
      exact ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩, p1, p2, p3, fun h => n1 ⟨_, h, rfl⟩, fun h => n2 ⟨_, h, rfl⟩, fun h => n3 ⟨_, h, rfl⟩⟩
    base := fun v => by
      obtain ⟨a, ha, b, hb, h⟩ := min_base hY hmin v.2
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩
    third := fun v a b => by
      obtain ⟨u, hu, h, h1, h2⟩ := min_third ne hY hmin v.2 (a := a.1) (b := b.1)
      exact ⟨⟨u, hu⟩, h, fun e => h1 (congrArg Subtype.val e), fun e => h2 (congrArg Subtype.val e)⟩ }

end MarkovOrbit
