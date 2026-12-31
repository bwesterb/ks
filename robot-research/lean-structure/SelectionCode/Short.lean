import SelectionCode.Girth

/-!
# Cuts of rank at most eight, and at most one cycle (082b, section 4; 082c, section 3)
-/

namespace SelectionCode

open Classical Module TriangleRules

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)}

/-- A nonzero relation inside `R` gives a list of bases with boundary inside `R`. -/
lemma rel_bd {R : Finset V} {g : V → F2} (hg : g ∈ rel T R) (h0 : g ≠ 0) : ∃ S ⊆ T, S.Nonempty ∧ on g = bd S ∧ bd S ⊆ R := by
  obtain ⟨S, h1, h2, h3⟩ := exists_bd hg.1
  refine ⟨S, h1, h3 h0, h2, fun v hv => ?_⟩
  rw [← h2] at hv
  by_contra n
  have := (Finset.mem_filter.1 hv).2
  rw [hg.2 v n] at this
  exact absurd this (by decide)

/-- **Five labels of rank at most three**: two bases with a common ray. -/
theorem five_labels (hT : Tri G T) (hF : FlatBudget.Flat T) (hg : Girth5 T) (h7 : (shared T).card ≤ 7) {R : Finset V} (h5 : R.card = 5) (hr : rk T R ≤ 3) :
    ∃ s ∈ T, ∃ t ∈ T, s ≠ t ∧ (∃ x, x ∈ s ∧ x ∈ t) ∧ R = s ∪ t := by
  have h2 := rk_add_rel (T := T) R
  obtain ⟨g₁, m₁, g₂, m₂, n₁, n₂, n₃⟩ := two_dim (rel T R) (by omega)
  have key : ∀ g ∈ rel T R, g ≠ 0 → on g ⊆ R ∧ 3 ≤ (on g).card ∧ ((on g).card = 3 → on g ∈ T) := by
    intro g hg' h0
    obtain ⟨S, hS, ne, e, sub⟩ := rel_bd hg' h0
    rw [e]
    refine ⟨sub, ?_, fun h3 => ?_⟩
    · by_contra c
      rcases short_relation hT hF hg h7 hS ne (by omega) with ⟨t, ht, e⟩ | ⟨-, -, -, -, -, -, -, -, -, e⟩
      · have := (hT t ht).card_eq; rw [← e] at this; omega
      · omega
    · rcases short_relation hT hF hg h7 hS ne (by omega) with ⟨t, ht, e⟩ | ⟨-, -, -, -, -, -, -, -, -, e⟩
      · rwa [e]
      · omega
  obtain ⟨s₁, c₁, b₁⟩ := key g₁ m₁ n₁
  obtain ⟨s₂, c₂, b₂⟩ := key g₂ m₂ n₂
  obtain ⟨s₃, c₃, b₃⟩ := key _ (Submodule.add_mem _ m₁ m₂) n₃
  have sum := on_add g₁ g₂
  have ub := Finset.card_le_card (Finset.union_subset s₁ s₂)
  have fin : ∀ {a b : Finset V}, a ∈ T → b ∈ T → a ≠ b → a ⊆ R → b ⊆ R → ∃ s ∈ T, ∃ t ∈ T, s ≠ t ∧ (∃ x, x ∈ s ∧ x ∈ t) ∧ R = s ∪ t := by
    intro a b ha hb ab aR bR
    have c := Finset.card_union_add_card_inter a b
    rw [(hT a ha).card_eq, (hT b hb).card_eq] at c
    have u := Finset.card_le_card (Finset.union_subset aR bR)
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < (a ∩ b).card by omega)
    have one : (a ∩ b).card ≤ 1 := Finset.card_le_one.2 fun p hp q hq => by
      rw [Finset.mem_inter] at hp hq
      exact hg.linear a ha b hb p hp.1 q hq.1 hp.2 hq.2 ab
    exact ⟨a, ha, b, hb, ab, ⟨x, Finset.mem_inter.1 hx⟩, (Finset.eq_of_subset_of_card_le (Finset.union_subset aR bR) (by omega)).symm⟩
  have eq : ∀ {g g' : V → F2}, on g = on g' → g = g' := fun {g g'} h => funext fun v => by
    have : g v = 1 ↔ g' v = 1 := by simpa [on] using Finset.ext_iff.1 h v
    rcases f2_cases (g v) with a | a <;> rcases f2_cases (g' v) with b | b <;> simp [a, b] at this ⊢
  have z : ∀ a b : F2, a + b = a → b = 0 := by decide
  have z' : ∀ a b : F2, a + b = b → a = 0 := by decide
  have z'' : ∀ a : F2, a + a = 0 := by decide
  by_cases h1 : (on g₁).card = 3
  · by_cases h2 : (on g₂).card = 3
    · exact fin (b₁ h1) (b₂ h2) (fun e => n₃ (by rw [eq e]; exact funext fun v => z'' _)) s₁ s₂
    · exact fin (b₁ h1) (b₃ (by omega)) (fun e => n₂ (funext fun v => z _ _ (congrFun (eq e) v).symm)) s₁ s₃
  · exact fin (b₂ (by omega)) (b₃ (by omega)) (fun e => n₁ (funext fun v => z' _ _ (congrFun (eq e) v).symm)) s₂ s₃

/-- **The cuts of rank at most eight**: labels of rank at most three on at least four rays.  Five rays: two bases with a common ray; four rays: a base and a further ray, or the four other rays
of two bases with a common ray; more than five: impossible. -/
theorem low_rank (hT : Tri G T) (hF : FlatBudget.Flat T) (hg : Girth5 T) (h7 : (shared T).card ≤ 7) {R : Finset V} (h4 : 4 ≤ R.card) (hr : rk T R ≤ 3) :
    (R.card = 5 ∧ ∃ s ∈ T, ∃ t ∈ T, s ≠ t ∧ (∃ x, x ∈ s ∧ x ∈ t) ∧ R = s ∪ t) ∨ (R.card = 4 ∧ ∃ t ∈ T, ∃ y ∉ t, R = insert y t) ∨
      (R.card = 4 ∧ ∃ s ∈ T, ∃ t ∈ T, s ≠ t ∧ ∃ x, x ∈ s ∧ x ∈ t ∧ R = (s ∪ t).erase x) := by
  obtain h | h | h : R.card = 4 ∨ R.card = 5 ∨ 6 ≤ R.card := by omega
  · have h2 := rk_add_rel (T := T) R
    obtain ⟨g, hg', g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := rel T R) (fun e => by rw [e, finrank_bot] at h2; omega)
    obtain ⟨S, hS, ne, -, sub⟩ := rel_bd hg' g0
    rcases short_relation hT hF hg h7 hS ne ((Finset.card_le_card sub).trans h.le) with ⟨t, ht, e⟩ | ⟨s, hs, t, ht, st, x, xs, xt, e, e4⟩
    · rw [e] at sub
      have c := Finset.card_sdiff_add_card_eq_card sub
      rw [(hT t ht).card_eq] at c
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (show (R \ t).card = 1 by omega)
      have m := Finset.mem_sdiff.1 (hy ▸ Finset.mem_singleton_self y : y ∈ R \ t)
      exact Or.inr (Or.inl ⟨h, t, ht, y, m.2, by rw [Finset.insert_eq, ← hy, Finset.sdiff_union_of_subset sub]⟩)
    · exact Or.inr (Or.inr ⟨h, s, hs, t, ht, st, x, xs, xt, by rw [← e]; exact (Finset.eq_of_subset_of_card_le sub (by omega)).symm⟩)
  · exact Or.inl ⟨h, five_labels hT hF hg h7 h hr⟩
  · exfalso
    have mono : ∀ {U : Finset V}, U ⊆ R → rk T U ≤ 3 := fun h => (Submodule.finrank_mono (labels_mono h)).trans hr
    obtain ⟨R₅, sub, c5⟩ := Finset.exists_subset_card_eq (show 5 ≤ R.card by omega)
    obtain ⟨s, hs, t, ht, st, ⟨x, xs, xt⟩, e⟩ := five_labels hT hF hg h7 c5 (mono sub)
    obtain ⟨z, zR, zn⟩ : ∃ z ∈ R, z ∉ R₅ := by
      by_contra n
      push Not at n
      have := Finset.card_le_card (show R ⊆ R₅ from n)
      omega
    have xR : x ∈ R₅ := e ▸ Finset.mem_union_left t xs
    have zn' : z ∉ R₅.erase x := fun h => zn (Finset.mem_of_mem_erase h)
    obtain ⟨s', hs', t', ht', st', -, e'⟩ := five_labels hT hF hg h7 (R := insert z (R₅.erase x)) (by rw [Finset.card_insert_of_notMem zn', Finset.card_erase_of_mem xR, c5])
      (mono (Finset.insert_subset zR ((Finset.erase_subset _ _).trans sub)))
    -- a base in the new five rays
    have xn : x ∉ insert z (R₅.erase x) := by
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h => zn (h ▸ xR), Finset.notMem_erase x _⟩
    have xs' : x ∉ s' := fun h => xn (e' ▸ Finset.mem_union_left t' h)
    have zs : z ∉ s := fun h => zn (e ▸ Finset.mem_union_left t h)
    have zt : z ∉ t := fun h => zn (e ▸ Finset.mem_union_right s h)
    have ss : s' ≠ s := fun h => xs' (h ▸ xs)
    have ts : s' ≠ t := fun h => xs' (h ▸ xt)
    have small : ∀ u ∈ T, s' ≠ u → (s' ∩ u).card ≤ 1 := fun u hu n => Finset.card_le_one.2 fun p hp q hq => by
      rw [Finset.mem_inter] at hp hq
      exact hg.linear s' hs' u hu p hp.1 q hq.1 hp.2 hq.2 n
    have cover : s' ⊆ (s' ∩ s) ∪ ((s' ∩ t) ∪ (s' ∩ {z})) := by
      intro v hv
      have : v ∈ insert z (R₅.erase x) := e' ▸ Finset.mem_union_left t' hv
      simp only [Finset.mem_insert, Finset.mem_erase, e, Finset.mem_union] at this
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
      tauto
    have c1 := small s hs ss
    have c2 := small t ht ts
    have c3 : (s' ∩ {z}).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_singleton z).le
    have c := Finset.card_le_card cover
    have u1 := Finset.card_union_le (s' ∩ s) ((s' ∩ t) ∪ (s' ∩ {z}))
    have u2 := Finset.card_union_le (s' ∩ t) (s' ∩ {z})
    rw [(hT s' hs').card_eq] at c
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (show 0 < (s' ∩ s).card by omega)
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < (s' ∩ t).card by omega)
    rw [Finset.mem_inter] at hp hq
    have := hg.three s hs t ht s' hs' x q p xs xt hq.2 hq.1 hp.1 hp.2 st ts.symm ss
    exact xs' (this ▸ hq.1)

/-! ### Cycles -/

lemma mem_shared {v : V} : v ∈ shared T ↔ 2 ≤ (thr T v).card := by simp [shared]

/-- **A cycle has at least five edges.** -/
theorem five_le_cycle (hT : Tri G T) (hF : FlatBudget.Flat T) (hg : Girth5 T) {b : V → F2} (hb : b ∈ cycles T) (h0 : b ≠ 0) : 5 ≤ (on b).card := by
  obtain ⟨hb, hp⟩ := hb
  have mon : ∀ {v}, v ∈ on b ↔ b v = 1 := fun {v} => by simp [on]
  have sh : ∀ v ∈ on b, (thr T v).card = 2 := fun v hv => by
    have h1 : v ∈ shared T := by
      by_contra n
      have := mon.1 hv
      rw [hp v n] at this; exact absurd this (by decide)
    have h2 : (thr T v).card ≤ 2 := by rw [show thr T v = NoFourfold.through T v by ext t; simp [thr, NoFourfold.through]]; exact hF v
    have := mem_shared.1 h1
    omega
  -- each base has zero or two rays of the cycle
  have two : ∀ t ∈ T, {v ∈ t | v ∈ on b}.card = 0 ∨ {v ∈ t | v ∈ on b}.card = 2 := by
    intro t ht
    have s := hb t ht
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := three_of hT ht
    rw [sum_three pq.ne pr.ne qr.ne] at s
    rw [Finset.card_filter, Finset.sum_insert (by simp [pq.ne, pr.ne]), Finset.sum_insert (by simp [qr.ne]), Finset.sum_singleton]
    simp only [mon]
    rcases f2_cases (b p) with h1 | h1 <;> rcases f2_cases (b q) with h2 | h2 <;> rcases f2_cases (b r) with h3 | h3 <;> rw [h1, h2, h3] at s ⊢ <;> first
      | exact absurd s (by decide)
      | (left; decide)
      | (right; decide)
  let S : Finset (Finset V) := {t ∈ T | {v ∈ t | v ∈ on b}.card = 2}
  have hS : S ⊆ T := Finset.filter_subset _ _
  have inS : ∀ t ∈ T, ∀ v ∈ on b, v ∈ t → t ∈ S := fun t ht v hv vt => Finset.mem_filter.2 ⟨ht, (two t ht).resolve_left fun h =>
    Finset.notMem_empty v (Finset.card_eq_zero.1 h ▸ Finset.mem_filter.2 ⟨vt, hv⟩)⟩
  have sub : on b ⊆ both S := fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ v, by
    rw [← sh v hv]; congr 1; ext t
    simp only [thr, Finset.mem_filter]
    exact ⟨fun h => ⟨hS h.1, h.2⟩, fun h => ⟨inS t h.1 v hv h.2, h.2⟩⟩⟩
  have cnt : 2 * S.card = 2 * (on b).card := by
    have h1 : ∑ t ∈ S, {v ∈ t | v ∈ on b}.card = 2 * S.card := by
      rw [Finset.sum_congr rfl fun t ht => (Finset.mem_filter.1 ht).2, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← h1]
    have h2 : ∀ t ∈ S, {v ∈ t | v ∈ on b}.card = ∑ v ∈ on b, if v ∈ t then 1 else 0 := fun t _ => by
      rw [← Finset.card_filter]; congr 1; ext v; simp only [Finset.mem_filter]; tauto
    rw [Finset.sum_congr rfl h2, Finset.sum_comm, Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, smul_eq_mul, mul_comm]
    intro v hv
    rw [← Finset.card_filter]; exact (Finset.mem_filter.1 (sub hv)).2
  have sq := square_bound hF hg hS
  have le := Finset.card_le_card sub
  have pos := (on_nonempty h0).card_pos
  have e : S.card = (on b).card := by omega
  rw [e] at sq
  generalize (on b).card = m at *
  generalize (both S).card = k at *
  by_contra c
  have : m ≤ 4 := by omega
  have : (2 * m) ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  interval_cases m <;> omega

/-- **At most one cycle**: `c ≤ 1`, when there are at most seven shared rays. -/
theorem cycles_le_one (hT : Tri G T) (hF : FlatBudget.Flat T) (hg : Girth5 T) (h7 : (shared T).card ≤ 7) : finrank F2 (cycles T) ≤ 1 := by
  by_contra c
  obtain ⟨g₁, m₁, g₂, m₂, n₁, n₂, n₃⟩ := two_dim (cycles T) (by omega)
  have h1 := five_le_cycle hT hF hg m₁ n₁
  have h2 := five_le_cycle hT hF hg m₂ n₂
  have h3 := five_le_cycle hT hF hg (Submodule.add_mem _ m₁ m₂) n₃
  have sub : ∀ g ∈ cycles T, on g ⊆ shared T := fun g hg' v hv => by
    by_contra n
    have := (Finset.mem_filter.1 hv).2
    rw [hg'.2 v n] at this; exact absurd this (by decide)
  have := Finset.card_le_card (Finset.union_subset (sub _ m₁) (sub _ m₂))
  have := on_add g₁ g₂
  omega

end SelectionCode
