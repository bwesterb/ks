import EightMargin.SignModel
import NineRequired.Search

/-!
# The search of `SignCheck.lean` finds every sign model
-/

open scoped InnerProductSpace
open TriangleRules
open NineRequired (ds ds_comm ds_lt ds_zero rcd rcd_lt dgt_rcd row33 col33 ent TRm TZm TZ_complete r0 r1 srch_sound)

namespace EightMargin

/-! ### Bits -/

theorem mem_bits {k : ℕ} : ∀ (n m : ℕ), m < 2 ^ n → m.testBit k = true → k ∈ bits n m := by
  intro n
  induction n with
  | zero =>
    intro m hm hk
    obtain rfl : m = 0 := by omega
    simp at hk
  | succ n ih =>
    intro m hm hk
    have h0 : m ≠ 0 := by rintro rfl; simp at hk
    have hb : Nat.beq m 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h0
    simp only [bits, hb, Bool.cond_false, List.mem_cons]
    by_cases hk' : k = Nat.log2 m
    · exact Or.inl hk'
    · right
      have hl : Nat.log2 m ≤ n := by
        have := (Nat.log2_lt h0).2 hm; omega
      have hx : (m ^^^ 2 ^ Nat.log2 m).testBit k = true := by
        rw [Nat.testBit_xor, hk, Nat.testBit_two_pow_of_ne (Ne.symm hk')]; rfl
      refine ih _ ?_ hx
      change m ^^^ 2 ^ Nat.log2 m < _
      refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by norm_num) hl)
      refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
      rw [Nat.testBit_xor]
      rcases hi.eq_or_lt with h | h
      · rw [← h, Nat.testBit_two_pow_self, Nat.testBit_log2 h0]; rfl
      · rw [Nat.testBit_two_pow_of_ne h.ne, Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.lt_log2_self) (Nat.pow_le_pow_right (by norm_num) h))]; rfl

theorem land_eq (a c : ℕ) : Nat.land a c = a &&& c := rfl

theorem exists_bit {m : ℕ} (h : m ≠ 0) : ∃ k, m.testBit k = true := ⟨_, Nat.testBit_log2 h⟩

/-- A set with two members at most one of which exists. -/
theorem one_bit {m : ℕ} (h : ∀ k l, m.testBit k = true → m.testBit l = true → k = l) : Nat.land m (m - 1) = 0 := by
  rw [land_eq]
  by_cases h0 : m = 0
  · subst h0; rfl
  · obtain ⟨k, hk⟩ := exists_bit h0
    have : m = 2 ^ k := Nat.eq_of_testBit_eq fun i => by
      by_cases hi : i = k
      · subst hi; rw [hk, Nat.testBit_two_pow_self]
      · rw [Nat.testBit_two_pow_of_ne (Ne.symm hi), ← Bool.not_eq_true]; exact fun h' => hi (h i k h' hk)
    rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]

/-! ### Packed profiles -/

theorem dw_pk : ∀ (xs : List ℕ), (∀ x ∈ xs, x < 32) → ∀ i < xs.length, dw (pk xs) i = xs.getD i 0 := by
  intro xs
  induction xs with
  | nil => intro _ i hi; simp at hi
  | cons x xs ih =>
    intro h i hi
    have hx := h x (by simp)
    cases i with
    | zero => simp only [dw, pk, List.getD_cons_zero, Nat.mul_zero, Nat.shiftRight_zero]; omega
    | succ i =>
      rw [List.getD_cons_succ, ← ih (fun x hx => h x (by simp [hx])) i (by simpa using hi)]
      unfold dw
      rw [show 5 * (i + 1) = 5 + 5 * i by ring, Nat.shiftRight_add]
      congr 2
      rw [Nat.shiftRight_eq_div_pow, pk]; omega

/-! ### Neighbours -/

theorem zp_lt (m s : ℕ) : zp m s < 4 := by
  unfold zp; cases Nat.beq (dig m s 0) 0 <;> cases Nat.beq (dig m s 1) 0 <;> simp

theorem zp_bit {m s t : ℕ} (h : (zp m s).testBit t = true) : t < 2 ∧ dig m s t = 0 := by
  unfold zp at h
  cases h0 : Nat.beq (dig m s 0) 0
  · cases h1 : Nat.beq (dig m s 1) 0
    · simp [h0, h1] at h
    · simp only [h0, h1, Bool.cond_false, Bool.cond_true] at h
      have : t = 1 := (Nat.testBit_two_pow (n := 1) (m := t) ▸ h : decide (1 = t) = true) |> of_decide_eq_true |>.symm
      subst this; exact ⟨by norm_num, by rwa [Nat.beq_eq] at h1⟩
  · simp only [h0, Bool.cond_true] at h
    have : t = 0 := (Nat.testBit_two_pow (n := 0) (m := t) ▸ h : decide (0 = t) = true) |> of_decide_eq_true |>.symm
    subst this; exact ⟨by norm_num, by rwa [Nat.beq_eq] at h0⟩

theorem nbr_bit (arr : List (List ℕ)) {i s : ℕ} (hs : s < 2) : ∀ n, nbr arr i s n < 2 ^ (2 * n) ∧ ∀ k, (nbr arr i s n).testBit k = true →
    k / 2 < n ∧ ((k / 2 = i ∧ k % 2 ≠ s) ∨ (k / 2 ≠ i ∧ dig (ent arr i (k / 2)) s (k % 2) = 0)) := by
  intro n
  induction n with
  | zero => exact ⟨by simp [nbr], fun k h => by simp [nbr] at h⟩
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set c := cond (Nat.beq j i) (2 - s) (zp (ent arr i j) s) with hc
    have c4 : c < 4 := by
      rw [hc]; cases Nat.beq j i
      · exact zp_lt _ _
      · simp only [Bool.cond_true]; omega
    have e : nbr arr i s (j + 1) = 2 ^ (2 * j) * c + nbr arr i s j := by rw [nbr, add_comm]
    refine ⟨?_, fun k hk => ?_⟩
    · rw [e, show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]; nlinarith
    · rw [e, Nat.testBit_two_pow_mul_add _ ih1] at hk
      split_ifs at hk with hlt
      · obtain ⟨h1, h2⟩ := ih2 k hk
        exact ⟨by omega, h2⟩
      · have hcb : k - 2 * j < 2 ∧ ((j = i ∧ k - 2 * j ≠ s) ∨ (j ≠ i ∧ dig (ent arr i j) s (k - 2 * j) = 0)) := by
          by_cases hji : j = i
          · have hb : Nat.beq j i = true := by rw [Nat.beq_eq]; exact hji
            rw [hc, hb, Bool.cond_true] at hk
            interval_cases s
            · have : k - 2 * j = 1 := (Nat.testBit_two_pow (n := 1) (m := k - 2 * j) ▸ hk : decide (1 = k - 2 * j) = true) |> of_decide_eq_true |>.symm
              exact ⟨by omega, Or.inl ⟨hji, by omega⟩⟩
            · have : k - 2 * j = 0 := (Nat.testBit_two_pow (n := 0) (m := k - 2 * j) ▸ hk : decide (0 = k - 2 * j) = true) |> of_decide_eq_true |>.symm
              exact ⟨by omega, Or.inl ⟨hji, by omega⟩⟩
          · have hb : Nat.beq j i = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hji
            rw [hc, hb, Bool.cond_false] at hk
            obtain ⟨h1, h2⟩ := zp_bit hk
            exact ⟨h1, Or.inr ⟨hji, h2⟩⟩
        obtain ⟨h1, h2⟩ := hcb
        have e1 : k / 2 = j := by omega
        have e2 : k % 2 = k - 2 * j := by omega
        rw [e1, e2]
        exact ⟨by omega, h2⟩

variable {V : Type} {y : V → E} {b f : ℕ} {p : ℕ → ℕ → V} {g : Fin f → ℕ → V} {C : ℕ → ℕ → Prop}

namespace SignModel
variable (M : SignModel y b f p g C)
include M

omit M in
theorem nbs_get (arr : List (List ℕ)) {r : ℕ} (hr : r < 2 * b) : (nbs arr b).getD r 0 = nbr arr (r / 2) (r % 2) b := by
  unfold nbs
  rw [List.getD_eq_getElem _ _ (by simpa using hr)]; simp

/-- A bit of a set of neighbours is a right angle. -/
theorem msk_sound {arr : List (List ℕ)} (hG : M.Good arr) {i s k : ℕ} (hi : i < b) (hs : s < 2)
    (h : (msk (nbs arr b) i s).testBit k = true) : k / 2 < b ∧ ⟪y (p i s), y (p (k / 2) (k % 2))⟫_ℝ = 0 := by
  unfold msk at h
  rw [nbs_get arr (by omega), show (2 * i + s) / 2 = i by omega, show (2 * i + s) % 2 = s by omega] at h
  obtain ⟨h1, h2⟩ := (nbr_bit arr hs b).2 k h
  have k2 : k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  refine ⟨h1, ?_⟩
  rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2]; exact M.p_orth' hi hs k2 (Ne.symm h3)
  · rw [(hG i hi _ h1 (Ne.symm h2)).2 s hs _ k2] at h3
    exact ds_zero.1 h3

theorem quad_free {arr : List (List ℕ)} (hG : M.Good arr) : quadFree (nbs arr b) = true := by
  have two : ∀ r < 2 * b, ∀ r' < 2 * b, r ≠ r' → Nat.land (Nat.land (nbr arr (r / 2) (r % 2) b) (nbr arr (r' / 2) (r' % 2) b))
      (Nat.land (nbr arr (r / 2) (r % 2) b) (nbr arr (r' / 2) (r' % 2) b) - 1) = 0 := by
    intro r hr r' hr' hne
    have hm : ∀ r < 2 * b, nbr arr (r / 2) (r % 2) b = msk (nbs arr b) (r / 2) (r % 2) := fun r hr => by
      unfold msk; rw [show 2 * (r / 2) + r % 2 = r by omega, nbs_get arr hr]
    rw [hm r hr, hm r' hr']
    refine one_bit fun k l hk hl => ?_
    rw [land_eq, Nat.testBit_and, Bool.and_eq_true] at hk hl
    have m2 : ∀ r, r % 2 < 2 := fun r => Nat.mod_lt _ (by norm_num)
    obtain ⟨k1, k2⟩ := M.msk_sound hG (by omega) (m2 r) hk.1
    obtain ⟨-, k3⟩ := M.msk_sound hG (by omega) (m2 r') hk.2
    obtain ⟨l1, l2⟩ := M.msk_sound hG (by omega) (m2 r) hl.1
    obtain ⟨-, l3⟩ := M.msk_sound hG (by omega) (m2 r') hl.2
    by_contra hkl
    refine M.no_ring (a := p (r / 2) (r % 2)) (c := p (k / 2) (k % 2)) (e := p (r' / 2) (r' % 2)) (d := p (l / 2) (l % 2)) (fun h => ?_)
      (fun h => ?_) k2 (by rw [real_inner_comm]; exact k3) l3 (by rw [real_inner_comm]; exact l2)
    · have := M.p_ne _ (by omega) _ (m2 r) _ (by omega) _ (m2 r') h; omega
    · have := M.p_ne _ k1 _ (m2 k) _ l1 _ (m2 l) h; omega
  have key : ∀ l : List ℕ, l.Nodup → (∀ r ∈ l, r < 2 * b) → quadFree (l.map fun r => nbr arr (r / 2) (r % 2) b) = true := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons r l ih =>
      intro hn hl
      rw [List.nodup_cons] at hn
      simp only [List.map_cons, quadFree, Bool.and_eq_true, List.all_eq_true]
      refine ⟨fun m hm => ?_, ih hn.2 fun r hr => hl r (by simp [hr])⟩
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hm
      rw [Nat.beq_eq]
      exact two r (hl r (by simp)) r' (hl r' (by simp [hr'])) fun h => hn.1 (h ▸ hr')
  exact key _ List.nodup_range fun r hr => List.mem_range.1 hr

omit M in
theorem exq_bit {r r' s x m k : ℕ} (hm : m.testBit k = true) (h : Nat.land r r' ≠ 0 → (nsc s (co x)).testBit k = true) :
    (exq r r' s x m).testBit k = true := by
  unfold exq
  by_cases h0 : Nat.land r r' = 0
  · have : Nat.beq (Nat.land r r') 0 = true := by rw [Nat.beq_eq]; exact h0
    rw [this]; exact hm
  · have : Nat.beq (Nat.land r r') 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h0
    rw [this, Bool.cond_false, land_eq, Nat.testBit_and, hm, h h0]; rfl

omit M in
theorem exq_lt {r r' s x m n : ℕ} (hm : m < 2 ^ n) : exq r r' s x m < 2 ^ n := by
  unfold exq
  cases Nat.beq (Nat.land r r') 0
  · exact lt_of_le_of_lt Nat.and_le_left hm
  · exact hm

omit M in
theorem cmask_lt (arr : List (List ℕ)) (N : List ℕ) (i : ℕ) : ∀ (xs : List ℕ) (j t : ℕ), cmask arr N i j t xs < 2 ^ 24 := by
  intro xs
  induction xs with
  | nil => intro j t; exact Nat.mod_lt _ (by norm_num)
  | cons x xs ih => intro j t; exact exq_lt (exq_lt (lt_of_le_of_lt Nat.and_le_right (ih _ _)))

omit M in
theorem cmask_bit (arr : List (List ℕ)) (N : List ℕ) (i : ℕ) {k : ℕ} (hk : k < 24) : ∀ (xs : List ℕ) (j t : ℕ), t < 4 →
    (∀ x ∈ xs, co x < 3) → (co k ≤ t ∨ ∃ x ∈ xs, co k ≤ co x + 1) →
    (∀ n < xs.length, (tq (ent arr (j + n) i) (xs.getD n 0)).testBit k = true ∧
      (Nat.land (msk N (j + n) (sl (xs.getD n 0))) (msk N i (sl k)) ≠ 0 → co k ≠ co (xs.getD n 0))) →
    (cmask arr N i j t xs).testBit k = true := by
  intro xs
  induction xs with
  | nil =>
    intro j t ht _ h _
    exact cmx_complete t ht k hk (h.resolve_right (by simp))
  | cons x xs ih =>
    intro j t ht hx h hn
    have h0 := hn 0 (by simp)
    simp only [List.getD_cons_zero, add_zero] at h0
    have cx := hx x (by simp)
    have ex : ∀ s < 2, Nat.land (msk N j (sl x)) (msk N i s) ≠ 0 → (nsc s (co x)).testBit k = true := fun s hs' h' =>
      nsc_complete s hs' _ cx k hk (by rintro ⟨rfl, h2⟩; exact h0.2 h' h2)
    unfold cmask
    refine exq_bit (exq_bit ?_ (ex 1 (by norm_num))) (ex 0 (by norm_num))
    rw [land_eq, Nat.testBit_and, h0.1, Bool.true_and]
    have ht' : cond (Nat.ble t (co x)) (co x + 1) t = max t (co x + 1) := by
      by_cases h' : t ≤ co x
      · rw [Nat.ble_eq_true_of_le h', Bool.cond_true, max_eq_right (by omega)]
      · have : Nat.ble t (co x) = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h'
        rw [this, Bool.cond_false, max_eq_left (by omega)]
    refine ih _ _ (by rw [ht']; omega) (fun x' h' => hx x' (by simp [h'])) ?_ fun n hn' => ?_
    · rw [ht']
      rcases h with h | ⟨x', hx', h⟩
      · exact Or.inl (by omega)
      · rcases List.mem_cons.1 hx' with rfl | hx'
        · exact Or.inl (by omega)
        · exact Or.inr ⟨x', hx', h⟩
    · have := hn (n + 1) (by simpa using hn')
      rwa [List.getD_cons_succ, show j + (n + 1) = j + 1 + n by ring] at this

/-- **The search finds every model** (with the columns of the full triples numbered in the order of first contact). -/
theorem refute_sound (hb : b = 3 ∨ b = 4) {arr : List (List ℕ)} (hG : M.Good arr)
    (hcanon : ∀ j, ∀ i < b, ∀ s < 2, ∀ t < 3, ⟪y (p i s), y (g j t)⟫_ℝ = 0 → t = 0 ∨
      ∃ i' < i, ∃ s' < 2, ∃ t' < 3, ⟪y (p i' s'), y (g j t')⟫_ℝ = 0 ∧ t ≤ t' + 1)
    (h : refute b f arr = true) : False := by
  classical
  unfold refute at h
  rw [M.quad_free hG, Bool.not_true, Bool.false_or] at h
  have hx' := fun (j : Fin f) (i : ℕ) (hi : i < b) => M.mat_pg hi j
  choose! x xL x0 x1 xs xc xz using hx'
  have hK := fun (j k : Fin f) (hjk : j ≠ k) => M.mat_gg hjk
  choose! K Kn Kr Kc using hK
  let X : Fin f → List ℕ := fun j => [pk ((List.range b).map (x j))]
  have Xget : ∀ j i, i < b → dw ((X j).headD 0) i = x j i := by
    intro j i hi
    simp only [X, List.headD_cons]
    rw [dw_pk _ (by simp only [List.mem_map, List.mem_range]; rintro _ ⟨i, hi, rfl⟩; have := xL j i hi; omega) i (by simpa using hi),
      List.getD_eq_getElem _ _ (by simp [hi])]; simp
  -- profiles are found
  have hprof : ∀ j, X j ∈ profs arr (nbs arr b) b 0 [] := by
    intro j
    have key : ∀ n i, i + n = b → X j ∈ profs arr (nbs arr b) n i ((List.range i).map (x j)) := by
      intro n
      induction n with
      | zero => intro i hi; simp only [profs, List.mem_singleton, X]; rw [← hi, add_zero]
      | succ n ih =>
        intro i hi
        simp only [profs, List.mem_flatMap]
        have hib : i < b := by omega
        refine ⟨x j i, mem_bits _ _ (cmask_lt _ _ _ _ _ _) (cmask_bit _ _ _ (xL j i hib) _ _ _ (by norm_num) ?_ ?_ ?_), ?_⟩
        · simp only [List.mem_map, List.mem_range]
          rintro _ ⟨k, hk, rfl⟩; exact xc j k (by omega)
        · rcases hcanon j i hib _ (xs j i hib) _ (xc j i hib) (xz j i hib) with h | ⟨i', hi', s', hs', t', ht', h1, h2⟩
          · exact Or.inl (by omega)
          · refine Or.inr ⟨x j i', List.mem_map.2 ⟨i', List.mem_range.2 hi', rfl⟩, ?_⟩
            have := (M.uniq_pg (by omega) j hs' ht' (xs j i' (by omega)) (xc j i' (by omega)) h1 (xz j i' (by omega))).2
            omega
        · intro k hk
          have hk : k < i := by simpa using hk
          have hkb : k < b := by omega
          have gx : ((List.range i).map (x j)).getD k 0 = x j k := by
            rw [List.getD_eq_getElem _ _ (by simp [hk])]; simp
          rw [gx, zero_add]
          have G := hG k hkb i hib hk.ne
          constructor
          · refine tq_complete _ G.1 _ (xL j k hkb) _ (xL j i hib) ?_ ?_ ?_ ?_ <;>
              (rw [G.2 _ (by norm_num) _ (by norm_num)]; simp only [x0 j k hkb, x1 j k hkb, x0 j i hib, x1 j i hib]; exact M.bal_g j _ _)
          · intro hl hcol
            obtain ⟨l, hl⟩ := exists_bit hl
            rw [land_eq, Nat.testBit_and, Bool.and_eq_true] at hl
            obtain ⟨l1, a1⟩ := M.msk_sound hG hkb (xs j k hkb) hl.1
            obtain ⟨-, a2⟩ := M.msk_sound hG hib (xs j i hib) hl.2
            have z1 := xz j k hkb
            have z2 := xz j i hib
            rw [hcol] at z2
            exact M.no_ring (a := p k (sl (x j k))) (c := p (l / 2) (l % 2)) (e := p i (sl (x j i))) (d := g j (co (x j k)))
              (fun h => hk.ne (M.p_ne k hkb _ (xs j k hkb) i hib _ (xs j i hib) h).1)
              (M.pg_ne _ l1 _ (Nat.mod_lt _ (by norm_num)) j _ (xc j k hkb)) a1
              (by rw [real_inner_comm]; exact a2) z2 (by rw [real_inner_comm]; exact z1)
        · have := ih (i + 1) (by omega)
          rwa [List.range_succ, List.map_append, List.map_singleton] at this
    simpa using key b 0 (by omega)
  -- two full triples
  have H2 : ∀ j k, j ≠ k → (opt (nbs arr b) b (X j) (X k)).testBit (K j k) = true := by
    intro j k hjk
    have n126 := Kn j k hjk
    have b1 : ∀ i < b, (txm (dw ((X j).headD 0) i) (dw ((X k).headD 0) i)).testBit (K j k) = true := by
      intro i hi
      rw [Xget j i hi, Xget k i hi, txm_eq _ (xL j i hi) _ (xL k i hi), land_eq, land_eq, Nat.testBit_and, Nat.testBit_and, x0 j i hi, x0 k i hi,
        x1 j i hi, x1 k i hi, M.bit_ray n126 (Kr j k hjk) (Kc j k hjk), M.bit_ray n126 (Kr j k hjk) (Kc j k hjk), Bool.true_and, Bool.true_and]
      by_cases hs : sl (x j i) = sl (x k i)
      · have : Nat.beq (sl (x j i)) (sl (x k i)) = true := by rw [Nat.beq_eq]; exact hs
        rw [this, Bool.cond_true, Nat.testBit_two_pow_sub_one, decide_eq_true]; omega
      · have : Nat.beq (sl (x j i)) (sl (x k i)) = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hs
        rw [this, Bool.cond_false]
        refine TZ_complete _ (xc j _ hi) _ (xc k _ hi) _ n126 ?_
        rw [Kr j k hjk _ (xc j _ hi), dgt_rcd _ _ _ (xc k _ hi)]
        intro h0
        exact M.no_ring (a := p i (sl (x j i))) (c := p i (sl (x k i))) (e := g k (co (x k i)))
          (d := g j (co (x j i))) (M.pg_ne _ hi _ (xs j _ hi) k _ (xc k _ hi)) (M.pg_ne _ hi _ (xs k _ hi) j _ (xc j _ hi))
          (M.p_orth' hi (xs j _ hi) (xs k _ hi) hs) (xz k i hi) (by rw [real_inner_comm]; exact ds_zero.1 h0)
          (by rw [real_inner_comm]; exact xz j i hi)
    have cb : ∀ {m m' : ℕ}, m.testBit (K j k) = true → m'.testBit (K j k) = true → (cap m m').testBit (K j k) = true := by
      intro m m' h1 h2
      have : Nat.beq m 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; rintro rfl; simp at h1
      unfold cap
      rw [this, Bool.cond_false, land_eq, Nat.testBit_and, h1, h2]; rfl
    have hA : (optA b ((X j).headD 0) ((X k).headD 0)).testBit (K j k) = true := by
      unfold optA
      refine cb (cb (cb (b1 0 (by omega)) (b1 2 (by omega))) (b1 1 (by omega))) ?_
      rcases hb with rfl | rfl
      · change (2 ^ 128 - 1).testBit _ = true
        rw [Nat.testBit_two_pow_sub_one, decide_eq_true]; omega
      · exact b1 3 (by omega)
    have hB1 : ∀ i < b, ∀ (n m : ℕ), n ≤ b → m.testBit (K j k) = true →
        (optB1 (msk (nbs arr b) i (sl (x j i))) (co (x j i)) ((X k).headD 0) n m).testBit (K j k) = true := by
      intro i hi n
      induction n with
      | zero => intro m _ h; exact h
      | succ l ih =>
        intro m hl hm
        have hlb : l < b := by omega
        unfold optB1
        refine ih _ (by omega) ?_
        rw [Xget k l hlb]
        cases hadj : (msk (nbs arr b) i (sl (x j i))).testBit (2 * l + sl (x k l)) with
        | false => exact hm
        | true =>
          rw [Bool.cond_true, land_eq, Nat.testBit_and, hm, Bool.true_and]
          refine TZ_complete _ (xc j _ hi) _ (xc k _ hlb) _ n126 ?_
          rw [Kr j k hjk _ (xc j _ hi), dgt_rcd _ _ _ (xc k _ hlb)]
          intro h0
          have s2 := xs k l hlb
          have a1 := (M.msk_sound hG hi (xs j _ hi) hadj).2
          rw [show (2 * l + sl (x k l)) / 2 = l by omega, show (2 * l + sl (x k l)) % 2 = sl (x k l) by omega] at a1
          exact M.no_ring (a := p i (sl (x j i))) (c := p l (sl (x k l))) (e := g k (co (x k l)))
            (d := g j (co (x j i))) (M.pg_ne _ hi _ (xs j _ hi) k _ (xc k _ hlb)) (M.pg_ne _ hlb _ s2 j _ (xc j _ hi))
            a1 (xz k l hlb) (by rw [real_inner_comm]; exact ds_zero.1 h0) (by rw [real_inner_comm]; exact xz j i hi)
    have hB : ∀ (n m : ℕ), n ≤ b → m.testBit (K j k) = true →
        (optB (nbs arr b) b ((X j).headD 0) ((X k).headD 0) n m).testBit (K j k) = true := by
      intro n
      induction n with
      | zero => intro m _ h; exact h
      | succ i ih =>
        intro m hi hm
        unfold optB
        refine ih _ (by omega) ?_
        rw [Xget j i (by omega)]
        generalize Nat.beq _ 0 = c
        cases c
        · exact hB1 i (by omega) b m le_rfl hm
        · exact hm
    have hQ : noQuad b ((X j).headD 0) ((X k).headD 0) = true := by
      unfold noQuad
      rw [List.all_eq_true]
      intro i hi
      rw [List.all_eq_true]
      intro i' hi'
      rw [List.mem_range] at hi hi'
      have hb' : i' < b := by omega
      rw [Xget j i hi, Xget k i hi, Xget j i' hb', Xget k i' hb', Bool.not_eq_true', ← Bool.not_eq_true]
      simp only [Bool.and_eq_true, Nat.beq_eq]
      rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have z1 := xz j i hi; have z2 := xz k i hi; have z3 := xz j i' hb'; have z4 := xz k i' hb'
      rw [← h1] at z2; rw [← h2, ← h4] at z4; rw [← h3] at z3
      exact M.no_ring (a := p i (sl (x j i))) (c := g j (co (x j i))) (e := p i' (sl (x j i'))) (d := g k (co (x k i)))
        (fun h => hi'.ne' (M.p_ne i hi _ (xs j i hi) i' hb' _ (xs j i' hb') h).1)
        (fun h => hjk (M.g_ne j _ (xc j i hi) k _ (xc k i hi) h).1) z1 (by rw [real_inner_comm]; exact z3) z4
        (by rw [real_inner_comm]; exact z2)
    unfold opt optC
    have m0 : Nat.beq (optA b ((X j).headD 0) ((X k).headD 0)) 0 = false := by
      rw [← Bool.not_eq_true, Nat.beq_eq]; intro h; rw [h] at hA; simp at hA
    rw [m0, hQ, Bool.cond_false, Bool.cond_true]
    exact hB _ _ le_rfl hA
  -- three full triples
  have H3 : ∀ j k l, j ≠ k → j ≠ l → k ≠ l → tri3 (K j k) (K j l) (K k l) = true := by
    intro j k l hjk hjl hkl
    unfold tri3
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    constructor <;> intro s hs <;> rw [List.mem_range] at hs
    · rw [Kr j k hjk s hs, Kr j l hjl s hs, trm_eq _ (rcd_lt _ _) _ (rcd_lt _ _)]
      exact M.bit_ray (Kn k l hkl) (Kr k l hkl) (Kc k l hkl) _
    · rw [Kc j k hjk s hs, Kr k l hkl s hs, trm_eq _ (rcd_lt _ _) _ (rcd_lt _ _)]
      exact M.bit_ray (Kn j l hjl) (Kr j l hjl) (Kc j l hjl) _
  exact srch_sound (X := X) (K := K) H2 H3 f [] _ Finset.univ List.nodup_nil (by simp) (by simp) (fun j _ => hprof j) h

end SignModel

end EightMargin
