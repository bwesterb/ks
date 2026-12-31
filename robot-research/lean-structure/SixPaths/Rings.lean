import SixPaths.Labels

/-! # Section 3: two odd cycles for each pair of labels, after deleting a point -/

namespace SixPaths

variable {V : Type*} {G : SimpleGraph V} {v : V} {l : V → Fin 3} {i j : Fin 3} {k : ℕ} {a b : ℕ → V} {F : ℕ → Finset V} {n : ℕ} {c : ℕ → V}

theorem cliques_all : Cliques G (allBases G) := fun _ ht => ht.isClique

theorem cliques_off : Cliques G (basesOff G v) := fun _ ht => ht.1.isClique

theorem ProperOff.indep (hl : ProperOff G v l) (i : Fin 3) : Independent G (clsOff v l i) :=
  fun u hu w hw o => hl u w hu.1 hw.1 o (hu.2.trans hw.2.symm)

theorem ProperOff.indepFar (hl : ProperOff G v l) (i : Fin 3) : Independent G (clsFar G v l i) :=
  fun u hu w hw o => hl u w hu.1 hw.1 o (hu.2.2.trans hw.2.2.symm)

open Classical in
/-- Four different points are not in one base. -/
theorem not_four {t : Finset V} (ht : t.card = 3) {p q r s : V} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : p ≠ s) (h4 : q ≠ r) (h5 : q ≠ s) (h6 : r ≠ s)
    (hp : p ∈ t) (hq : q ∈ t) (hr : r ∈ t) (hs : s ∈ t) : False := by
  have h : ({p, q, r, s} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [*]
  have := Finset.card_le_card (show ({p, q, r, s} : Finset V) ⊆ t by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption)
  omega

/-- A base without `v` has all three labels. -/
theorem ProperOff.all_labels (hl : ProperOff G v l) {t : Finset V} (ht : G.IsNClique 3 t) (hv : v ∉ t) (i : Fin 3) : ∃ u ∈ t, l u = i := by
  classical
  have h1 : (t.image l).card = 3 := by
    rw [Finset.card_image_of_injOn, ht.card_eq]
    intro u hu w hw e
    by_contra q
    exact hl u w (fun e => hv (e ▸ hu)) (fun e => hv (e ▸ hw)) (ht.isClique hu hw q) e
  have h2 : t.image l = Finset.univ := Finset.eq_univ_of_card _ (by simpa using h1)
  simpa using (h2 ▸ Finset.mem_univ i : i ∈ t.image l)

/-- A base with `v` consists of `v` and two mates with different labels. -/
theorem ProperOff.mates (hl : ProperOff G v l) {t : Finset V} (ht : G.IsNClique 3 t) (hv : v ∈ t) :
    ∃ p q, p ∈ t ∧ q ∈ t ∧ p ≠ v ∧ q ≠ v ∧ l p ≠ l q ∧ ∀ u ∈ t, u ≠ v → u = p ∨ u = q := by
  obtain ⟨p, hp, h1, -⟩ := exists_third ht.card_eq.ge v v
  obtain ⟨q, hq, h2, h3⟩ := exists_third ht.card_eq.ge v p
  refine ⟨p, q, hp, hq, h1, h2, hl p q h1 h2 (ht.isClique hp hq h3.symm), fun u hu huv => ?_⟩
  by_contra! hn
  exact not_four ht.card_eq h1.symm h2.symm huv.symm h3.symm hn.1.symm hn.2.symm hv hp hq hu

theorem fin3 : ∀ {i j p q : Fin 3}, i ≠ j → p ≠ q → p = i ∨ p = j ∨ q = i ∨ q = j := by decide

/-! ### Both problems have a solution -/

theorem exists_P (hu : Uncolourable G (allBases G)) (hl : ProperOff G v l) (hij : i ≠ j) : ∃ k a b F, PathP G v l i j k a b F := by
  refine exists_path (hl.indep i) (hl.indep j) (fun t ht => ?_) fun c _ ic => hu c ic
  by_cases hv : v ∈ t
  · obtain ⟨p, q, hp, hq, h1, h2, h3, -⟩ := hl.mates ht hv
    rcases fin3 hij h3 with e | e | e | e
    exacts [⟨p, hp, Or.inl ⟨h1, e⟩⟩, ⟨p, hp, Or.inr ⟨h1, e⟩⟩, ⟨q, hq, Or.inl ⟨h2, e⟩⟩, ⟨q, hq, Or.inr ⟨h2, e⟩⟩]
  · obtain ⟨u, hu, e⟩ := hl.all_labels ht hv i
    exact ⟨u, hu, Or.inl ⟨fun q => hv (q ▸ hu), e⟩⟩

/-- A base without `v` has at most one horizontal. -/
theorem NoSquare.one_horizontal (hG : NoSquare G) {t : Finset V} (ht : t ∈ basesOff G v) {p q : V} (hp : p ∈ t) (hq : q ∈ t) (op : G.Adj v p)
    (oq : G.Adj v q) : p = q := by
  by_contra hne
  obtain ⟨z, hz, h1, h2⟩ := exists_third ht.1.card_eq.ge p q
  exact hG v p z q (by rintro rfl; exact ht.2 hz) hne op (ht.1.isClique hp hz h1.symm) (ht.1.isClique hz hq h2) oq.symm

theorem exists_Q (hG : NoSquare G) (hu : Uncolourable G (allBases G)) (hl : ProperOff G v l) (hij : i ≠ j) :
    ∃ k a b F h h', PathQ G v l i j k a b F h h' := by
  obtain ⟨k, a, b, F, h⟩ : ∃ k a b F, IsPath G (basesOff G v) (clsFar G v l j) (clsFar G v l i) k a b F := by
    refine exists_path (hl.indepFar j) (hl.indepFar i) (fun t ht => ?_) fun c hc ic => ?_
    · obtain ⟨p, hp, ep⟩ := hl.all_labels ht.1 ht.2 i
      obtain ⟨q, hq, eq⟩ := hl.all_labels ht.1 ht.2 j
      have hpv : p ≠ v := fun e => ht.2 (e ▸ hp)
      have hqv : q ≠ v := fun e => ht.2 (e ▸ hq)
      by_cases c : G.Adj v p
      · by_cases c' : G.Adj v q
        · exact (hij (by rw [← ep, ← eq, hG.one_horizontal ht hp hq c c'])).elim
        · exact ⟨q, hq, Or.inl ⟨hqv, c', eq⟩⟩
      · exact ⟨p, hp, Or.inr ⟨hpv, c, ep⟩⟩
    · have nv : ∀ u ∈ c, ¬G.Adj v u := fun u hu => (hc hu).elim (fun h => h.2.1) fun h => h.2.1
      obtain ⟨t, ht, h⟩ := hu (insert v c) (by
        rintro p (rfl | hp) q (rfl | hq) o
        · exact G.loopless.irrefl _ o
        · exact nv q hq o
        · exact nv p hp o.symm
        · exact ic p hp q hq o)
      exact ⟨t, ⟨ht, fun hv => h v hv (Or.inl rfl)⟩, fun u hu hc => h u hu (Or.inr hc)⟩
  have h0 := h.base 0 (by omega)
  have hk := h.base k le_rfl
  obtain ⟨p, hp, ep⟩ := hl.all_labels h0.1 h0.2 i
  obtain ⟨q, hq, eq⟩ := hl.all_labels hk.1 hk.2 j
  refine ⟨k, a, b, F, p, q, h, ⟨?_, ep, hp⟩, ⟨?_, eq, hq⟩⟩
  · by_contra c; exact h.first p hp ⟨fun e => h0.2 (e ▸ hp), c, ep⟩
  · by_contra c; exact h.last q hq ⟨fun e => hk.2 (e ▸ hq), c, eq⟩

/-! ### Simple rings -/

/-- A cycle of length at least four without three consecutive points in a base is a simple incidence ring. -/
theorem IsCycle.simple (h : IsCycle G n c) (h4 : 4 ≤ n) (h1 : ∀ m, m + 1 < n → ∀ t ∈ allBases G, c m ∈ t → c (m + 1) ∈ t → c (m + 2) ∉ t)
    (h2 : ∀ t ∈ allBases G, c (n - 1) ∈ t → c 0 ∈ t → c 1 ∉ t) : IsSimpleRing G n c := by
  refine ⟨h, ?_⟩
  have key : ∀ i j, i < j → j < n → ∀ t ∈ allBases G, c i ∈ t → c (i + 1) ∈ t → c j ∈ t → c (j + 1) ∈ t → False := by
    intro i j hij hj t ht p1 p2 p3 p4
    by_cases e : j = i + 1
    · subst e; exact h1 i hj t ht p1 p2 p4
    by_cases e' : i = 0 ∧ j + 1 = n
    · obtain ⟨rfl, e'⟩ := e'
      exact h2 t ht (by rwa [show n - 1 = j by omega]) p1 p2
    have ne : ∀ p q, p < n → q < n → p ≠ q → c p ≠ c q := fun p q hp hq hne e => hne (h.inj p hp q hq e)
    have n1 := ne i (i + 1) (by omega) (by omega) (by omega)
    have n2 := ne i j (by omega) hj (by omega)
    have n3 := ne (i + 1) j (by omega) hj (by omega)
    by_cases e2 : j + 1 = n
    · rw [e2, h.closed] at p4
      exact not_four ht.card_eq n1 n2 (ne i 0 (by omega) (by omega) (by omega)) n3 (ne (i + 1) 0 (by omega) (by omega) (by omega))
        (ne j 0 (by omega) (by omega) (by omega)) p1 p2 p3 p4
    · exact not_four ht.card_eq n1 n2 (ne i (j + 1) (by omega) (by omega) (by omega)) n3 (ne (i + 1) (j + 1) (by omega) (by omega) (by omega))
        (ne j (j + 1) (by omega) (by omega) (by omega)) p1 p2 p3 p4
  intro i hi j hj t ht p1 p2 p3 p4
  rcases lt_trichotomy i j with e | e | e
  · exact (key i j e hj t ht p1 p2 p3 p4).elim
  · exact e
  · exact (key j i e hi t ht p3 p4 p1 p2).elim

/-- If every edge of a simple ring is in a base, all its points are shared. -/
theorem IsSimpleRing.shared (h : IsSimpleRing G n c) (hb : ∀ m < n, ∃ t ∈ allBases G, c m ∈ t ∧ c (m + 1) ∈ t) : ∀ m < n, Shared G (c m) := by
  have n3 := h.1.three
  have key : ∀ p q, p < n → q < n → p ≠ q → c (p + 1) = c q → Shared G (c q) := by
    intro p q hp hq hne e
    obtain ⟨t, ht, h1, h2⟩ := hb p hp
    obtain ⟨t', ht', h3, h4⟩ := hb q hq
    exact ⟨t, ht, t', ht', fun et => hne (h.2 p hp q hq t ht h1 h2 (et ▸ h3) (et ▸ h4)), e ▸ h2, h3⟩
  intro m hm
  rcases m with _ | m
  · exact key (n - 1) 0 (by omega) hm (by omega) (by rw [show n - 1 + 1 = n by omega]; exact h.1.closed)
  · exact key m (m + 1) (by omega) hm (by omega) rfl

/-! ### The cycle P -/

theorem cycP_zero : cycP v k a b 0 = v := by simp [cycP]
theorem cycP_end : cycP v k a b (2 * k + 1) = v := by simp [cycP]
theorem cycP_a {m : ℕ} (hm : m < k) : cycP v k a b (2 * m + 1) = a m := by
  unfold cycP; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
theorem cycP_b {m : ℕ} (hm : m < k) : cycP v k a b (2 * m + 2) = b m := by
  unfold cycP; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega

/-- The four kinds of places on `P`. -/
theorem casesP {m k : ℕ} (hm : m ≤ 2 * k + 1) : m = 0 ∨ (∃ q < k, m = 2 * q + 1) ∨ (∃ q < k, m = 2 * q + 2) ∨ m = 2 * k + 1 := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · rcases q with _ | q
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl ⟨q, by omega, by ring⟩))
  · by_cases h : q < k
    · exact Or.inr (Or.inl ⟨q, h, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (by omega)))

namespace PathP

theorem start_mem (h : PathP G v l i j k a b F) (hl : ProperOff G v l) : v ∈ F 0 := by
  by_contra hv
  obtain ⟨u, hu, e⟩ := hl.all_labels (h.base 0 (by omega)) hv j
  exact h.first u hu ⟨fun q => hv (q ▸ hu), e⟩

theorem stop_mem (h : PathP G v l i j k a b F) (hl : ProperOff G v l) : v ∈ F k := by
  by_contra hv
  obtain ⟨u, hu, e⟩ := hl.all_labels (h.base k le_rfl) hv i
  exact h.last u hu ⟨fun q => hv (q ▸ hu), e⟩

/-- **At least two contacts.** -/
theorem two_le (h : PathP G v l i j k a b F) (hG : NoSquare G) (hl : ProperOff G v l) : 2 ≤ k := by
  by_contra hk
  obtain rfl : k = 1 := by have := h.pos; omega
  exact Finset.disjoint_left.1 (h.disjoint hG cliques_all (fun t ht => ht.card_eq.ge) (hl.indep i) (hl.indep j) (i := 0) one_pos)
    (h.start_mem hl) (h.stop_mem hl)

theorem cycle (h : PathP G v l i j k a b F) (hG : NoSquare G) (hl : ProperOff G v l) (hij : i ≠ j) : IsCycle G (2 * k + 1) (cycP v k a b) := by
  have k2 := h.two_le hG hl
  have ab : ∀ p < k, ∀ q < k, a p ≠ b q := fun p hp q hq e => hij (by rw [← (h.inA p hp).1.2, ← (h.inB q hq).1.2, e])
  have key : ∀ p q, p < q → q < 2 * k + 1 → cycP v k a b p ≠ cycP v k a b q := by
    intro p q hpq hq
    rcases casesP (show p ≤ 2 * k + 1 by omega) with rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | rfl <;>
    rcases casesP hq.le with rfl | ⟨q, hq', rfl⟩ | ⟨q, hq', rfl⟩ | rfl <;> try omega
    · rw [cycP_zero, cycP_a hq']; exact (h.inA q hq').1.1.symm
    · rw [cycP_zero, cycP_b hq']; exact (h.inB q hq').1.1.symm
    · rw [cycP_a hp, cycP_a hq']; intro e; have := h.a_inj p hp q hq' e; omega
    · rw [cycP_a hp, cycP_b hq']; exact ab p hp q hq'
    · rw [cycP_b hp, cycP_a hq']; exact (ab q hq' p hp).symm
    · rw [cycP_b hp, cycP_b hq']; intro e; have := h.b_inj p hp q hq' e; omega
  refine ⟨by omega, by rw [cycP_end, cycP_zero], fun p hp q hq e => ?_, fun m hm => ?_⟩
  · rcases lt_trichotomy p q with c | c | c
    · exact (key p q c hq e).elim
    · exact c
    · exact (key q p c hp e.symm).elim
  · rcases casesP hm.le with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | rfl
    · rw [cycP_zero, show 0 + 1 = 2 * 0 + 1 by rfl, cycP_a (by omega)]
      exact (h.base 0 (by omega)).isClique (h.start_mem hl) (h.inA 0 (by omega)).2 (h.inA 0 (by omega)).1.1.symm
    · rw [cycP_a hq, cycP_b hq]; exact h.contact q hq
    · rw [cycP_b hq]
      by_cases c : q + 1 < k
      · rw [show 2 * q + 2 + 1 = 2 * (q + 1) + 1 by ring, cycP_a c]
        exact (h.base (q + 1) (by omega)).isClique (h.inB q hq).2 (h.inA _ c).2 (ab _ c _ hq).symm
      · obtain rfl : k = q + 1 := by omega
        rw [show 2 * q + 2 + 1 = 2 * (q + 1) + 1 by ring, cycP_end]
        exact (h.base (q + 1) le_rfl).isClique (h.inB q hq).2 (h.stop_mem hl) (h.inB q hq).1.1
    · omega

/-- **The cycle P is a simple incidence ring.** -/
theorem ring (h : PathP G v l i j k a b F) (hG : NoSquare G) (hl : ProperOff G v l) (hij : i ≠ j) :
    IsSimpleRing G (2 * k + 1) (cycP v k a b) := by
  have k2 := h.two_le hG hl
  have a0 := h.inA 0 (by omega)
  have b0 := h.inB (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at b0
  have ia : ∀ p < k, ∀ q < k, p ≠ q → ∀ t ∈ allBases G, a p ∈ t → a q ∉ t := fun p hp q hq hne t ht h1 h2 =>
    hl.indep i _ (h.inA p hp).1 _ (h.inA q hq).1 (ht.isClique h1 h2 fun e => hne (h.a_inj p hp q hq e))
  have ib : ∀ p < k, ∀ q < k, p ≠ q → ∀ t ∈ allBases G, b p ∈ t → b q ∉ t := fun p hp q hq hne t ht h1 h2 =>
    hl.indep j _ (h.inB p hp).1 _ (h.inB q hq).1 (ht.isClique h1 h2 fun e => hne (h.b_inj p hp q hq e))
  refine (h.cycle hG hl hij).simple (by omega) (fun m hm t ht h1 h2 h3 => ?_) fun t ht h1 h2 h3 => ?_
  · rcases casesP (show m ≤ 2 * k + 1 by omega) with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | rfl
    · rw [cycP_zero] at h1
      rw [show 0 + 1 = 2 * 0 + 1 by rfl, cycP_a (by omega)] at h2
      rw [show 0 + 2 = 2 * 0 + 2 by rfl, cycP_b (by omega)] at h3
      have := hG.common ht (h.base 0 (by omega)) a0.1.1.symm h1 h2 (h.start_mem hl) a0.2
      exact h.first _ (this ▸ h3) (h.inB 0 (by omega)).1
    · rw [cycP_a hq] at h1
      rw [cycP_b hq] at h2
      by_cases c : q + 1 < k
      · rw [show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by ring, cycP_a c] at h3
        exact ia q hq _ c (by omega) t ht h1 h3
      · obtain rfl : k = q + 1 := by omega
        rw [show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by ring, cycP_end] at h3
        have := hG.common ht (h.base _ le_rfl) (h.inB q hq).1.1 h2 h3 (h.inB q hq).2 (h.stop_mem hl)
        exact h.last _ (this ▸ h1) (h.inA q hq).1
    · have c : q + 1 < k := by omega
      rw [cycP_b hq] at h1
      rw [show 2 * q + 2 + 2 = 2 * (q + 1) + 2 by ring, cycP_b c] at h3
      exact ib q hq _ c (by omega) t ht h1 h3
    · omega
  · rw [show 2 * k + 1 - 1 = 2 * (k - 1) + 2 by omega, cycP_b (by omega)] at h1
    rw [cycP_zero] at h2
    rw [show 1 = 2 * 0 + 1 by rfl, cycP_a (by omega)] at h3
    have := hG.common ht (h.base 0 (by omega)) a0.1.1.symm h2 h3 (h.start_mem hl) a0.2
    exact h.first _ (this ▸ h1) b0.1

end PathP

/-! ### The cycle Q -/

theorem cycQ_zero {h h' : V} : cycQ v h h' k a b 0 = v := by simp [cycQ]
theorem cycQ_end {h h' : V} : cycQ v h h' k a b (2 * k + 3) = v := by simp [cycQ]
theorem cycQ_one {h h' : V} : cycQ v h h' k a b 1 = h := by
  unfold cycQ; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
theorem cycQ_last {h h' : V} : cycQ v h h' k a b (2 * k + 2) = h' := by
  unfold cycQ; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
theorem cycQ_a {h h' : V} {m : ℕ} (hm : m < k) : cycQ v h h' k a b (2 * m + 2) = a m := by
  unfold cycQ
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  congr 1; omega
theorem cycQ_b {h h' : V} {m : ℕ} (hm : m < k) : cycQ v h h' k a b (2 * m + 3) = b m := by
  unfold cycQ
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  congr 1; omega

/-- The six kinds of places on `Q`. -/
theorem casesQ {m k : ℕ} (hm : m ≤ 2 * k + 3) :
    m = 0 ∨ m = 1 ∨ (∃ q < k, m = 2 * q + 2) ∨ (∃ q < k, m = 2 * q + 3) ∨ m = 2 * k + 2 ∨ m = 2 * k + 3 := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · rcases q with _ | q
    · exact Or.inl rfl
    · by_cases h : q < k
      · exact Or.inr (Or.inr (Or.inl ⟨q, h, by ring⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · rcases q with _ | q
    · exact Or.inr (Or.inl rfl)
    · by_cases h : q < k
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, h, by ring⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

namespace PathQ

variable {h h' : V}

/-- The points `1, ..., 2 k + 2` of `Q`: not `v`, and the label is `i` at odd places and `j` at even ones. -/
theorem labels (H : PathQ G v l i j k a b F h h') {m : ℕ} (h0 : 0 < m) (hm : m < 2 * k + 3) :
    cycQ v h h' k a b m ≠ v ∧ l (cycQ v h h' k a b m) = if m % 2 = 1 then i else j := by
  rcases casesQ hm.le with rfl | rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | rfl | rfl
  · omega
  · rw [cycQ_one]; exact ⟨H.start.1.ne', by simpa using H.start.2.1⟩
  · rw [cycQ_a hq]; exact ⟨(H.path.inA q hq).1.1, by simpa using (H.path.inA q hq).1.2.2⟩
  · rw [cycQ_b hq]; exact ⟨(H.path.inB q hq).1.1, by
      rw [ite_eq_left (by omega)]; exact (H.path.inB q hq).1.2.2⟩
  · rw [cycQ_last]; exact ⟨H.stop.1.ne', by simpa using H.stop.2.1⟩
  · omega

/-- Next points of `Q` off `v`: a contact, or both in one base. -/
theorem next (H : PathQ G v l i j k a b F h h') (hij : i ≠ j) {m : ℕ} (h0 : 0 < m) (hm : m < 2 * k + 2) :
    G.Adj (cycQ v h h' k a b m) (cycQ v h h' k a b (m + 1)) ∧
      (m % 2 = 1 → ∃ t ∈ allBases G, cycQ v h h' k a b m ∈ t ∧ cycQ v h h' k a b (m + 1) ∈ t) := by
  have ne : cycQ v h h' k a b m ≠ cycQ v h h' k a b (m + 1) := fun e => by
    have h1 := (H.labels h0 (by omega)).2
    have h2 := (H.labels (m := m + 1) (by omega) (by omega)).2
    rw [e, h2] at h1
    split_ifs at h1 <;> omega
  have pp := H.path.pos
  have base : ∀ t ∈ basesOff G v, cycQ v h h' k a b m ∈ t → cycQ v h h' k a b (m + 1) ∈ t → G.Adj (cycQ v h h' k a b m) (cycQ v h h' k a b (m + 1)) ∧
      (m % 2 = 1 → ∃ t ∈ allBases G, cycQ v h h' k a b m ∈ t ∧ cycQ v h h' k a b (m + 1) ∈ t) := fun t ht h1 h2 =>
    ⟨ht.1.isClique h1 h2 ne, fun _ => ⟨t, ht.1, h1, h2⟩⟩
  rcases casesQ (show m ≤ 2 * k + 3 by omega) with rfl | rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | rfl | rfl
  · omega
  · refine base _ (H.path.base 0 (by omega)) ?_ ?_
    · rw [cycQ_one]; exact H.start.2.2
    · rw [show 1 + 1 = 2 * 0 + 2 by rfl, cycQ_a pp]; exact (H.path.inA 0 pp).2
  · exact ⟨by rw [cycQ_a hq, show 2 * q + 2 + 1 = 2 * q + 3 by ring, cycQ_b hq]; exact H.path.contact q hq, fun e => by omega⟩
  · refine base _ (H.path.base (q + 1) (by omega)) ?_ ?_
    · rw [cycQ_b hq]; exact (H.path.inB q hq).2
    · by_cases c : q + 1 < k
      · rw [show 2 * q + 3 + 1 = 2 * (q + 1) + 2 by ring, cycQ_a c]; exact (H.path.inA _ c).2
      · obtain rfl : k = q + 1 := by omega
        rw [show 2 * q + 3 + 1 = 2 * (q + 1) + 2 by ring, cycQ_last]; exact H.stop.2.2
  · omega
  · omega

theorem inj (H : PathQ G v l i j k a b F h h') (hij : i ≠ j) : ∀ p < 2 * k + 3, ∀ q < 2 * k + 3, cycQ v h h' k a b p = cycQ v h h' k a b q → p = q := by
  have key : ∀ p q, p < q → q < 2 * k + 3 → cycQ v h h' k a b p ≠ cycQ v h h' k a b q := by
    intro p q hpq hq e
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [cycQ_zero] at e; exact (H.labels hpq hq).1 e.symm
    -- same label, so the same parity
    have par : p % 2 = q % 2 := by
      have h1 := (H.labels hp (by omega)).2
      have h2 := (H.labels (by omega) hq).2
      rw [e, h2] at h1
      split_ifs at h1 <;> omega
    rcases casesQ (show p ≤ 2 * k + 3 by omega) with rfl | rfl | ⟨p, hp', rfl⟩ | ⟨p, hp', rfl⟩ | rfl | rfl <;>
    rcases casesQ hq.le with rfl | rfl | ⟨q, hq', rfl⟩ | ⟨q, hq', rfl⟩ | rfl | rfl <;> try omega
    · rw [cycQ_one, cycQ_b hq'] at e; exact (H.path.inB q hq').1.2.1 (e ▸ H.start.1)
    · rw [cycQ_a hp', cycQ_a hq'] at e; have := H.path.a_inj p hp' q hq' e; omega
    · rw [cycQ_a hp', cycQ_last] at e; exact (H.path.inA p hp').1.2.1 (e ▸ H.stop.1)
    · rw [cycQ_b hp', cycQ_b hq'] at e; have := H.path.b_inj p hp' q hq' e; omega
  intro p hp q hq e
  rcases lt_trichotomy p q with c | c | c
  · exact (key p q c hq e).elim
  · exact c
  · exact (key q p c hp e.symm).elim

/-- **The cycle Q** has odd length `2 k + 3 ≥ 5`. -/
theorem cycle (H : PathQ G v l i j k a b F h h') (hij : i ≠ j) : IsCycle G (2 * k + 3) (cycQ v h h' k a b) := by
  refine ⟨by omega, by rw [cycQ_end, cycQ_zero], H.inj hij, fun m hm => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · rw [cycQ_zero, cycQ_one]; exact H.start.1
  by_cases c : m < 2 * k + 2
  · exact (H.next hij h0 c).1
  · obtain rfl : m = 2 * k + 2 := by omega
    rw [cycQ_last, cycQ_end]; exact H.stop.1.symm

/-- Off `v` no base contains three consecutive points of `Q`. -/
theorem local_ne (H : PathQ G v l i j k a b F h h') (hl : ProperOff G v l) (hij : i ≠ j) {m : ℕ} (h0 : 0 < m) (hm : m + 2 < 2 * k + 3)
    {t : Finset V} (ht : t ∈ allBases G) (h1 : cycQ v h h' k a b m ∈ t) : cycQ v h h' k a b (m + 2) ∉ t := fun h2 => by
  have p := H.labels h0 (by omega)
  have q := H.labels (m := m + 2) (by omega) hm
  refine hl _ _ p.1 q.1 (ht.isClique h1 h2 fun e => ?_) (by rw [p.2, q.2]; simp)
  have := H.inj hij _ (by omega) _ hm e; omega

/-- **Q is a simple incidence ring unless the two horizontals are joined.** -/
theorem ring (H : PathQ G v l i j k a b F h h') (hl : ProperOff G v l) (hij : i ≠ j) (hh : ¬G.Adj h h') :
    IsSimpleRing G (2 * k + 3) (cycQ v h h' k a b) := by
  have pp := H.path.pos
  refine (H.cycle hij).simple (by omega) (fun m hm t ht h1 h2 h3 => ?_) fun t ht h1 h2 h3 => ?_
  · rcases Nat.eq_zero_or_pos m with rfl | h0
    · rw [cycQ_zero] at h1
      rw [show 0 + 2 = 2 * 0 + 2 by rfl, cycQ_a pp] at h3
      have := (H.path.inA 0 pp).1
      exact this.2.1 (ht.isClique h1 h3 this.1.symm)
    by_cases c : m + 2 < 2 * k + 3
    · exact H.local_ne hl hij h0 c ht h1 h3
    · obtain rfl : m = 2 * (k - 1) + 3 := by omega
      rw [cycQ_b (by omega)] at h1
      rw [show 2 * (k - 1) + 3 + 2 = 2 * k + 3 by omega, cycQ_end] at h3
      have := (H.path.inB (k - 1) (by omega)).1
      exact this.2.1 (ht.isClique h3 h1 this.1.symm)
  · rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, cycQ_last] at h1
    rw [cycQ_one] at h3
    exact hh (ht.isClique h3 h1 fun e => hij (by rw [← H.start.2.1, ← H.stop.2.1, e]))

/-- **If the two horizontals are joined**, then `k ≥ 2`, the frame of `v`, `h`, `h'` is met twice in succession by `Q`, and leaving out `v`
gives a simple incidence ring `h, a 0, b 0, ..., b (k - 1), h'` of even length `2 k + 2`. -/
theorem even_ring (H : PathQ G v l i j k a b F h h') (hG : NoSquare G) (hl : ProperOff G v l) (hij : i ≠ j) (hh : G.Adj h h') :
    2 ≤ k ∧ ¬IsSimpleRing G (2 * k + 3) (cycQ v h h' k a b) ∧
      IsSimpleRing G (2 * k + 2) fun m => if m = 2 * k + 2 then h else cycQ v h h' k a b (m + 1) := by
  classical
  have pp := H.path.pos
  have k2 : 2 ≤ k := by
    by_contra hk
    obtain rfl : k = 1 := by omega
    have := H.path.contact_unique hG cliques_off (fun t ht => ht.1.card_eq.ge) (hl.indepFar j) (hl.indepFar i) pp H.start.2.2 H.stop.2.2 hh
    exact (H.path.inA 0 pp).1.2.1 (this.1 ▸ H.start.1)
  refine ⟨k2, fun R => ?_, ?_⟩
  · have := R.2 0 (by omega) (2 * k + 2) (by omega) {v, h, h'} (SimpleGraph.is3Clique_iff.2 ⟨v, h, h', H.start.1, H.stop.1, hh, rfl⟩)
      (by rw [cycQ_zero]; simp) (by rw [cycQ_one]; simp) (by rw [cycQ_last]; simp) (by rw [cycQ_end]; simp)
    omega
  have C : IsCycle G (2 * k + 2) fun m => if m = 2 * k + 2 then h else cycQ v h h' k a b (m + 1) := by
    refine ⟨by omega, ?_, fun p hp q hq e => ?_, fun m hm => ?_⟩
    · simp [cycQ_one]
    · simp only [hp.ne, hq.ne, ite_false] at e
      have := H.inj hij _ (by omega) _ (by omega) e; omega
    · simp only [hm.ne, ite_false]
      by_cases c : m + 1 = 2 * k + 2
      · simp only [c, ite_true, cycQ_last]; exact hh.symm
      · simp only [c, ite_false]; exact (H.next hij (by omega) (by omega)).1
  refine C.simple (by omega) (fun m hm t ht h1 _ h3 => ?_) fun t ht h1 _ h3 => ?_
  · simp only [show ¬m = 2 * k + 2 by omega, ite_false] at h1
    by_cases c : m + 2 = 2 * k + 2
    · simp only [c, ite_true] at h3
      obtain rfl : m = 2 * k := by omega
      have p := H.labels (m := 2 * k + 1) (by omega) (by omega)
      refine hl _ _ H.start.1.ne' p.1 (ht.isClique h3 h1 fun e => ?_) (by rw [p.2, H.start.2.1]; simp)
      have := H.inj hij 1 (by omega) (2 * k + 1) (by omega) (by rw [cycQ_one]; exact e)
      omega
    · simp only [c, ite_false] at h3
      exact H.local_ne hl hij (m := m + 1) (by omega) (by omega) ht h1 h3
  · simp only [show ¬2 * k + 2 - 1 = 2 * k + 2 by omega, ite_false, show 2 * k + 2 - 1 + 1 = 2 * k + 2 by omega, cycQ_last] at h1
    simp only [show ¬1 = 2 * k + 2 by omega, ite_false, show 1 + 1 = 2 * 0 + 2 by rfl, cycQ_a pp] at h3
    have q := (H.path.inA 0 pp).1
    exact hl _ _ H.stop.1.ne' q.1 (ht.isClique h1 h3 fun e => q.2.1 (e ▸ H.stop.1)) (by rw [H.stop.2.1, q.2.2])

end PathQ

end SixPaths
