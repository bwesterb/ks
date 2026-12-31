import FourPairs.Tables

/-!
# The finite step: no arrangement of the five outer contexts (math-model 056bo, sections 3 and 4)
-/

namespace FourPairs

theorem N1_ok : N1.all (NG.ok L1) = true := by decide +kernel
theorem N2_ok : N2.all (NG.ok L2) = true := by decide +kernel
theorem N3_ok : N3.all (NG.ok L3) = true := by decide +kernel
theorem N4_ok : N4.all (NG.ok L4) = true := by decide +kernel
theorem T1_ok : T1.check L1 N1 [] none = true := by decide +kernel
theorem T2_ok : T2.check L2 N2 [] none = true := by decide +kernel
theorem T3_ok : T3.check L3 N3 [] none = true := by decide +kernel
theorem T4_ok : T4.check L4 N4 [] none = true := by decide +kernel

/-! ### The four partitions -/

/-- The fourteen slots `4 i + j`; for `i = 0` only `j = 0, 1`. -/
def Sl : List ℕ := [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

/-- The ten triples of slots that can be at right angles. -/
def cand : List (List ℕ) := (Sl.sublistsLen 3).filter fun t => (allPairs t).all fun e => poss e.1 e.2

theorem cand_length : cand.length = 10 := by decide +kernel

def disj (s t : List ℕ) : Bool := s.all fun a => !t.contains a

/-- **Only four partitions**: four disjoint triples from the list, such that the two slots left over may be at a right angle. -/
theorem four_partitions : ∀ t0 ∈ cand, ∀ t1 ∈ cand, disj t0 t1 = true → ∀ t2 ∈ cand, (disj t0 t2 && disj t1 t2) = true → ∀ t3 ∈ cand,
    (disj t0 t3 && (disj t1 t3 && disj t2 t3)) = true →
    ((allPairs (Sl.filter fun a => !(t0.contains a || (t1.contains a || (t2.contains a || t3.contains a))))).all fun e => poss e.1 e.2) = true →
    ∃ L ∈ [L1, L2, L3, L4], ∀ t ∈ L, t ∈ [t0, t1, t2, t3, Sl.filter fun a => !(t0.contains a || (t1.contains a || (t2.contains a || t3.contains a)))] := by
  decide +kernel

theorem lists_ok : ∀ L ∈ [L1, L2, L3, L4], L.length = 5 ∧ L.Nodup ∧ ∀ t ∈ L, t ≠ [] := by decide +kernel

theorem mem_allPairs : ∀ {g : List ℕ} {i j : ℕ} (hj : j < g.length) (h : i < j), (g[i], g[j]) ∈ allPairs g
  | [], i, j, hj, _ => absurd hj (Nat.not_lt_zero _)
  | a :: g, 0, j + 1, hj, _ => List.mem_append_left _ (List.mem_map.2 ⟨g[j]'(by simpa using hj), List.getElem_mem _, rfl⟩)
  | a :: g, i + 1, j + 1, hj, h => List.mem_append_right _ (mem_allPairs (by simpa using hj) (by omega))

theorem isRow_get : ∀ {L : List (List ℕ)} {g : List ℕ}, isRow L g = true → ∃ h : g.length = L.length, ∀ (i : ℕ) (hi : i < L.length), g[i] ∈ L[i]
  | [], [], _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | t :: L, [], h => by simp [isRow] at h
  | [], a :: g, h => by simp [isRow] at h
  | t :: L, a :: g, h => by
    simp only [isRow, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨e, k⟩ := isRow_get h.2
    exact ⟨by simp [e], fun i hi => by cases i with
      | zero => exact h.1
      | succ i => exact k i (by simpa using hi)⟩

/-- **The finite step.**  Slopes `M 0 = 0 < M 1 < M 2 < M 3`, fourteen slots `4 i + j` with lengths `r`, five contexts `c`: four with three slots, one with two.
`H` are right angles.  Slots of one context are at a right angle; there is at most one right angle between two contexts; and every choice of one slot in each
context, in which slots with the same residue have the same parity, contains a right angle.  This is impossible. -/
theorem no_arrangement {M r : ℕ → ℝ} (h0 : M 0 = 0) (h1 : M 0 < M 1) (h2 : M 1 < M 2) (h3 : M 2 < M 3) (hr : ∀ a, 0 < r a) {H : ℕ → ℕ → Prop}
    (symm : ∀ a b, H a b → H b a) (hH : ∀ a b, H a b → poss a b = true ∧ r a * r b * wval M (wc a b) = 1) (c : ℕ → Fin 5)
    (size : ∀ k, (Sl.filter fun a => c a = k).length = if k = 4 then 2 else 3) (inside : ∀ a ∈ Sl, ∀ b ∈ Sl, a ≠ b → c a = c b → H a b)
    (one : ∀ a ∈ Sl, ∀ b ∈ Sl, ∀ a' ∈ Sl, ∀ b' ∈ Sl, H a b → H a' b' → c a = c a' → c b = c b' → c a ≠ c b → a = a' ∧ b = b')
    (row : ∀ g : Fin 5 → ℕ, (∀ k, g k ∈ Sl ∧ c (g k) = k) → (∀ k l, g k / 4 = g l / 4 → g k % 2 = g l % 2) → ∃ k l, k ≠ l ∧ H (g k) (g l)) : False := by
  set fl : Fin 5 → List ℕ := fun k => Sl.filter fun a => c a = k with hfl
  have mem : ∀ k a, a ∈ fl k ↔ a ∈ Sl ∧ c a = k := fun k a => by simp [hfl]
  have nd : ∀ k, (fl k).Nodup := fun k => List.Nodup.filter _ (by decide)
  have ap : ∀ {l : List ℕ}, l.Nodup → ∀ e ∈ allPairs l, e.1 ∈ l ∧ e.2 ∈ l ∧ e.1 ≠ e.2 := by
    intro l
    induction l with
    | nil => intro _ e he; simp [allPairs] at he
    | cons a l ih =>
      intro hl e he
      obtain ⟨n1, n2⟩ := List.nodup_cons.1 hl
      rcases List.mem_append.1 he with he | he
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hb, fun e => n1 ((show a = b from e) ▸ hb)⟩
      · obtain ⟨p, q, r⟩ := ih n2 e he
        exact ⟨List.mem_cons_of_mem _ p, List.mem_cons_of_mem _ q, r⟩
  have ps : ∀ k, ((allPairs (fl k)).all fun e => poss e.1 e.2) = true := fun k => List.all_eq_true.2 fun e he => by
    obtain ⟨p, q, n⟩ := ap (nd k) e he
    obtain ⟨p, p'⟩ := (mem _ _).1 p
    obtain ⟨q, q'⟩ := (mem _ _).1 q
    exact (hH _ _ (inside _ p _ q n (p'.trans q'.symm))).1
  have cd : ∀ k, k ≠ 4 → fl k ∈ cand := fun k hk => List.mem_filter.2 ⟨List.mem_sublistsLen.2 ⟨List.filter_sublist, by rw [size, ite_eq_right hk]⟩, ps k⟩
  have dj : ∀ k l, k ≠ l → disj (fl k) (fl l) = true := fun k l hkl => List.all_eq_true.2 fun a ha => by
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
    exact fun hb => hkl (((mem _ _).1 ha).2.symm.trans ((mem _ _).1 hb).2)
  have rest : (Sl.filter fun a => !((fl 0).contains a || ((fl 1).contains a || ((fl 2).contains a || (fl 3).contains a)))) = fl 4 := by
    refine List.filter_congr fun a ha => ?_
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, Bool.or_eq_true, List.contains_iff_mem, mem, ha, true_and, decide_eq_true_eq]
    generalize c a = k
    revert k; decide
  obtain ⟨L, hL, sub⟩ := four_partitions _ (cd 0 (by decide)) _ (cd 1 (by decide)) (dj _ _ (by decide)) _ (cd 2 (by decide))
    (by rw [dj _ _ (by decide), dj _ _ (by decide)]; rfl) _ (cd 3 (by decide))
    (by rw [dj _ _ (by decide), dj _ _ (by decide), dj _ _ (by decide)]; rfl) (by rw [rest]; exact ps 4)
  rw [rest] at sub
  obtain ⟨l5, ln, le⟩ := lists_ok L hL
  -- the names of the contexts
  have nam : ∀ i : Fin 5, ∃ k, L[(i : ℕ)]'(by omega) = fl k := fun i => by
    have := sub _ (List.getElem_mem (show (i : ℕ) < L.length by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h
    exacts [⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩]
  choose σ hσ using nam
  have inj : Function.Injective σ := fun i j h => by
    have : L[(i : ℕ)]'(by omega) = L[(j : ℕ)]'(by omega) := by rw [hσ, hσ, h]
    exact Fin.ext ((List.Nodup.getElem_inj_iff ln).1 this)
  let τ := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 inj)
  have flL : ∀ k, fl k ∈ L := fun k => by
    have := hσ (τ.symm k)
    rw [show σ (τ.symm k) = k from τ.apply_symm_apply k] at this
    rw [← this]; exact List.getElem_mem _
  have tog : ∀ a b, together L a b = true → a ∈ Sl ∧ b ∈ Sl ∧ c a = c b := by
    intro a b h
    simp only [together, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨t, ht, h1, h2⟩ := h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    have e := hσ ⟨i, by omega⟩
    simp only at e
    rw [e, mem] at h1 h2
    exact ⟨h1.1, h2.1, h1.2.trans h2.2.symm⟩
  have tog' : ∀ a ∈ Sl, ∀ b ∈ Sl, c a = c b → together L a b = true := by
    intro a ha b hb h
    simp only [together, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨_, flL (c a), (mem _ _).2 ⟨ha, rfl⟩, (mem _ _).2 ⟨hb, h.symm⟩⟩
  have St : Setting L H := by
    refine ⟨symm, fun a b h => (hH a b h).1, fun a b a' b' h h' k1 k2 k3 => ?_, fun g hg hp => ?_⟩
    · obtain ⟨m1, m2, e1⟩ := tog _ _ k1
      obtain ⟨m3, m4, e2⟩ := tog _ _ k2
      exact one a m1 b m3 a' m2 b' m4 h h' e1 e2 fun e => by rw [tog' a m1 b m3 e] at k3; exact absurd k3 (by decide)
    · obtain ⟨gl, gm⟩ := isRow_get hg
      have gl5 : g.length = 5 := gl.trans l5
      obtain ⟨k, l, kl, h⟩ := row (fun k => g[(τ.symm k : ℕ)]'(by omega)) (fun k => by
          have m := gm (τ.symm k) (by omega)
          have e := hσ (τ.symm k)
          rw [show σ (τ.symm k) = k from τ.apply_symm_apply k] at e
          rw [e] at m; exact (mem _ _).1 m) (fun k l h => by
          simp only [parity, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hp
          rcases lt_trichotomy (τ.symm k : ℕ) (τ.symm l) with q | q | q
          · exact (hp _ (mem_allPairs (by omega) q)).resolve_left fun n => n h
          · simp only [q]
          · exact ((hp _ (mem_allPairs (by omega) q)).resolve_left fun n => n h.symm).symm)
      rcases lt_trichotomy (τ.symm k : ℕ) (τ.symm l) with q | q | q
      · exact ⟨_, mem_allPairs (by omega) q, h⟩
      · exact absurd (τ.symm.injective (Fin.ext q)) kl
      · exact ⟨_, mem_allPairs (by omega) q, symm _ _ h⟩
  have pne : ∀ a, poss a a = false := fun a => by
    simp [poss, possLt]
  have We : Weighted M r H := ⟨symm, fun a b h e => by subst e; have := (hH a a h).1; rw [pne] at this; exact absurd this (by decide), hr, fun a b h => (hH a b h).2⟩
  have kn : ∀ a b, known L a b = true → H a b := fun a b h => by
    simp only [known, Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨m1, m2, e⟩ := tog a b h.2
    exact inside a m1 b m2 h.1 e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · exact refute St We h0 h1 h2 h3 kn N1_ok T1_ok
  · exact refute St We h0 h1 h2 h3 kn N2_ok T2_ok
  · exact refute St We h0 h1 h2 h3 kn N3_ok T3_ok
  · exact refute St We h0 h1 h2 h3 kn N4_ok T4_ok

end FourPairs
