import ElevenThrough28.Enum

/-!
# What the check of one graph proves

`Valid` lists what is true for the centres and bases of a system with eleven bases; `graphOk_sound`: if the check `graphOk` holds, then the
choices of the pairs `(m, q)` and the number of missing contacts are one of the listed outputs.
-/

namespace ElevenThrough28

open Finset

/-! ### Evaluation: the functions in continuation style -/

/-- The number of centre mates. -/
def zc (g : List ℕ) (c : ℕ) : ℕ := (deg g (c / 11) - 1) + (deg g (c % 11) - 1)

/-- The rows of the centre with code `c`. -/
def rowsOf (g : List ℕ) (c : ℕ) : List (ℕ × ℕ × ℕ) :=
  if deg g (c % 11) - 1 ≤ deg g (c / 11) - 1 then rows (deg g (c / 11) - 1) (deg g (c % 11) - 1) else rows (deg g (c % 11) - 1) (deg g (c / 11) - 1)

/-- The packed contribution. -/
def inc (c z m q : ℕ) : ℕ := pack c z m q 56 0 * 2 ^ 64 + mix c m q

def opt (c z : ℕ) (r : ℕ × ℕ × ℕ) : Opt := ⟨r.1, r.2.1, r.2.2, if z + r.1 + r.2.1 ≤ 2 then 1 else 0, inc c z r.1 r.2.1⟩

def levs (g : List ℕ) : List ℕ → List Lev × ℕ × ℕ
  | [] => ([], 0, 0)
  | c :: es => let r := levs g es
    let o := (rowsOf g c).map (opt c (zc g c))
    (⟨o, maxP o 0 + r.2.1, (if zc g c ≤ 2 then 1 else 0) + r.2.2⟩ :: r.1, maxP o 0 + r.2.1, (if zc g c ≤ 2 then 1 else 0) + r.2.2)

theorem ble_ite {α : Type} (a b : ℕ) (x y : α) : (if Nat.ble a b = true then x else y) = if a ≤ b then x else y := by simp [Nat.ble_eq]

theorem mkOpts_eq (c z : ℕ) : ∀ (l : List (ℕ × ℕ × ℕ)) (K : List Opt → Bool), mkOpts c z l K = K (l.map (opt c z))
  | [], K => rfl
  | (m, q, p) :: r, K => by simp only [mkOpts, force_eq, mkOpts_eq c z r, List.map_cons, opt, inc, ble_ite]

theorem mkLevs_eq (g : List ℕ) : ∀ (es : List ℕ) (K : List Lev → ℕ → ℕ → Bool), mkLevs g es K = K (levs g es).1 (levs g es).2.1 (levs g es).2.2
  | [], K => rfl
  | c :: es, K => by simp only [mkLevs, force_eq, mkOpts_eq, mkLevs_eq g es, levs, ble_ite, rowsOf, zc]; rfl

theorem outL_eq : ∀ (l : List ℕ) (K : List ℕ → Bool), outL l K = K l
  | [], K => rfl
  | c :: r, K => by simp only [outL, force_eq, outL_eq r]

theorem outP_eq : ∀ (l : List (ℕ × ℕ)) (K : List (ℕ × ℕ) → Bool), outP l K = K l
  | [], K => rfl
  | (c, z) :: r, K => by simp only [outP, force_eq, outP_eq r]

theorem out_eq : ∀ (l : List (ℕ × ℕ × ℕ)) (K : List (ℕ × ℕ × ℕ) → Bool), out l K = K l
  | [], K => rfl
  | (c, q, k) :: r, K => by simp only [out, force_eq, out_eq r]

theorem mkWs_eq (g : List ℕ) (A : ℕ) : ∀ (l : List (ℕ × ℕ)) (K : List (ℕ × ℕ) → Bool), mkWs g A l K =
    K (l.map fun p => (p.1, if Nat.beq (p.1 &&& p.2) 0 then amount g A p.2 else 0))
  | [], K => rfl
  | (W, S) :: r, K => by simp only [mkWs, force_eq, mkWs_eq g A r, List.map_cons]

/-- The bases of degree at least two below `n`. -/
def bigL (g : List ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, acc => acc
  | i + 1, acc => if 2 ≤ deg g i then bigL g i ((i, deg g i) :: acc) else bigL g i acc

theorem big_eq (g : List ℕ) : ∀ (n : ℕ) (acc : List (ℕ × ℕ)) (K : List (ℕ × ℕ) → Bool), big g n acc K = K (bigL g n acc)
  | 0, acc, K => rfl
  | i + 1, acc, K => by simp only [big, force_eq, big_eq g i, bigL, ble_ite]; split_ifs <;> rfl

theorem withZ_eq (g : List ℕ) : ∀ es, withZ g es = es.map fun c => (c, zc g c)
  | [] => rfl
  | c :: es => by simp [withZ, withZ_eq g es, zc]

/-- The entries with bit in `W`. -/
def sumW (f : ℕ → ℕ → ℕ) (W : ℕ) (V : List (ℕ × ℕ)) : ℕ := (V.map fun v => if W.testBit v.1 then f v.1 v.2 else 0).sum

theorem total_eq (w x W : ℕ) : ∀ (V : List (ℕ × ℕ)) (t p : ℕ) (K : ℕ → ℕ → Bool), total w x W V t p K = true →
    ∃ p', K (t + sumW (least w x) W V) p' = true ∧ ∀ i, p'.testBit i = true ↔ p.testBit i = true ∨ ∃ v ∈ V, v.1 = i ∧ W.testBit i = true ∧ 0 < least w x v.1 v.2
  | [], t, p, K, h => ⟨p, by simpa [sumW, total] using h, by simp⟩
  | (i, d) :: V, t, p, K, h => by
    unfold total at h
    split_ifs at h with hW
    · simp only [force_eq] at h
      obtain ⟨p', h1, h2⟩ := total_eq w x W V _ _ K h
      refine ⟨p', by simpa [sumW, hW, add_assoc] using h1, fun j => ?_⟩
      rw [h2 j]
      by_cases h0 : least w x i d = 0
      · have e : Nat.beq (least w x i d) 0 = true := by simp [Nat.beq_eq, h0]
        rw [if_pos e]
        simp only [List.mem_cons, exists_eq_or_imp, h0, lt_irrefl, and_false, false_or]
      · have e : ¬Nat.beq (least w x i d) 0 = true := by simp [Nat.beq_eq, h0]
        rw [if_neg e]
        simp only [List.mem_cons, exists_eq_or_imp, Nat.testBit_or, testBit_one_shift, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
        refine or_congr_right (or_congr_left ⟨?_, fun h => h.1⟩)
        rintro rfl
        exact ⟨rfl, hW, by omega⟩
    · obtain ⟨p', h1, h2⟩ := total_eq w x W V _ _ K h
      refine ⟨p', by simpa [sumW, hW] using h1, fun j => ?_⟩
      rw [h2 j]
      simp only [List.mem_cons, exists_eq_or_imp]
      refine or_congr_right ⟨Or.inr, fun h => h.resolve_left ?_⟩
      rintro ⟨rfl, h, _⟩
      exact hW h

/-! ### Counting pairs -/

open Classical in
/-- The pairs `j < i` in `s` with `R i j`. -/
noncomputable def prs (s : Finset ℕ) (R : ℕ → ℕ → Prop) : Finset (ℕ × ℕ) := (s ×ˢ s).filter fun p => p.2 < p.1 ∧ R p.1 p.2

open Classical in
theorem sum_split (s : Finset ℕ) (R : ℕ → ℕ → Prop) (hs : ∀ i j, R i j → R j i) (hi : ∀ i, ¬R i i) (W : ℕ → Prop) :
    ∑ i ∈ s.filter W, (s.filter (R i)).card = ((prs s R).filter fun p => W p.1 ∨ W p.2).card + ((prs s R).filter fun p => W p.1 ∧ W p.2).card := by
  rw [← card_union_add_card_inter]
  have e1 : ((prs s R).filter fun p => W p.1 ∨ W p.2) = (prs s R).filter (fun p => W p.1) ∪ (prs s R).filter (fun p => W p.2) := filter_or ..
  have e2 : ((prs s R).filter fun p => W p.1 ∧ W p.2) = (prs s R).filter (fun p => W p.1) ∩ (prs s R).filter (fun p => W p.2) := filter_and ..
  have e3 : ((prs s R).filter fun p => W p.1 ∨ W p.2) ∪ ((prs s R).filter fun p => W p.1 ∧ W p.2) = (prs s R).filter (fun p => W p.1) ∪ (prs s R).filter (fun p => W p.2) := by
    rw [e1, e2]; exact union_eq_left.2 (inter_subset_left.trans subset_union_left)
  have e4 : ((prs s R).filter fun p => W p.1 ∨ W p.2) ∩ ((prs s R).filter fun p => W p.1 ∧ W p.2) = (prs s R).filter (fun p => W p.1) ∩ (prs s R).filter (fun p => W p.2) := by
    rw [e1, e2]; exact inter_eq_right.2 (inter_subset_left.trans subset_union_left)
  rw [e3, e4, card_union_add_card_inter]
  have h1 : ∑ i ∈ s.filter W, (s.filter (R i)).card = ((s ×ˢ s).filter fun p => W p.1 ∧ R p.1 p.2).card := by
    rw [card_filter, sum_product, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [card_filter]; simp [h]
    · simp [h]
  have h2 : ((s ×ˢ s).filter fun p => W p.1 ∧ R p.1 p.2) = (prs s R).filter (fun p => W p.1) ∪ ((s ×ˢ s).filter fun p => p.1 < p.2 ∧ W p.1 ∧ R p.1 p.2) := by
    ext ⟨i, j⟩
    simp only [prs, mem_filter, mem_product, mem_union]
    constructor
    · rintro ⟨h, hW, hR⟩
      rcases lt_trichotomy i j with h' | rfl | h'
      exacts [Or.inr ⟨h, h', hW, hR⟩, absurd hR (hi _), Or.inl ⟨⟨h, h', hR⟩, hW⟩]
    · rintro (⟨⟨h, _, hR⟩, hW⟩ | ⟨h, _, hW, hR⟩) <;> exact ⟨h, hW, hR⟩
  rw [h1, h2, card_union_of_disjoint]
  · congr 1
    refine card_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨i, j⟩ h
      simp only [prs, mem_filter, mem_product] at h ⊢
      exact ⟨⟨h.1.symm, h.2.1, hs _ _ h.2.2.2⟩, h.2.2.1⟩
    · rintro ⟨i, j⟩ h
      simp only [prs, mem_filter, mem_product] at h ⊢
      exact ⟨h.1.1.symm, h.1.2.1, h.2, hs _ _ h.1.2.2⟩
  · refine disjoint_left.2 fun p h1 h2 => ?_
    simp only [prs, mem_filter] at h1 h2
    omega

open Classical in
theorem cntJ_eq (Al W i : ℕ) : ∀ n acc, cntJ Al W i n acc = acc + ((range n).filter fun j => W.testBit j ∧ Al.testBit (11 * i + j)).card
  | 0, acc => by simp [cntJ]
  | j + 1, acc => by
    unfold cntJ
    rw [range_add_one, filter_insert]
    split_ifs with h1 h2 h2
    · rw [force_eq, cntJ_eq Al W i j, card_insert_of_notMem (by simp)]; omega
    · simp at h1 h2; exact absurd h1.2 (by simp [h2 h1.1])
    · simp at h1 h2; exact absurd h2.2 (by simp [h1 h2.1])
    · rw [cntJ_eq Al W i j]

open Classical in
theorem cntI_eq (Al W : ℕ) : ∀ n acc, cntI Al W n acc = acc + ∑ i ∈ (range n).filter (fun i => W.testBit i), ((range i).filter fun j => W.testBit j ∧ Al.testBit (11 * i + j)).card
  | 0, acc => by simp [cntI]
  | i + 1, acc => by
    unfold cntI
    rw [range_add_one, filter_insert]
    split_ifs with h1
    · rw [force_eq, cntI_eq Al W i, cntJ_eq, sum_insert (by simp)]; omega
    · rw [cntI_eq Al W i]

open Classical in
/-- The missing pairs inside `W` are among those that may miss. -/
theorem inside_le_cnt {R : ℕ → ℕ → Prop} {Al : ℕ} (h : ∀ i < 11, ∀ j < 11, R i j → Al.testBit (11 * i + j) = true) (W : ℕ) :
    ((prs (range 11) R).filter fun p => W.testBit p.1 = true ∧ W.testBit p.2 = true).card ≤ cntI Al W 11 0 := by
  rw [cntI_eq, zero_add, ← card_sigma]
  refine card_le_card_of_injOn (fun p => ⟨p.1, p.2⟩) ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [prs, coe_filter, mem_filter, mem_product, Set.mem_setOf_eq, mem_range] at hp
    simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, Set.mem_setOf_eq, mem_range]
    exact ⟨⟨hp.1.1.1, hp.2.1⟩, hp.1.2.1, hp.2.2, h _ hp.1.1.1 _ hp.1.1.2 hp.1.2.2⟩
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
    simpa using h

/-! ### Digits -/

theorem pack_eq (c z m q : ℕ) : ∀ n acc, pack c z m q n acc = acc + ∑ t ∈ range n, place c z m q t * 32 ^ t
  | 0, acc => by simp [pack]
  | t + 1, acc => by rw [pack, force_eq, pack_eq c z m q t, sum_range_succ]; omega

theorem digit_sum {B : ℕ} (hB : 0 < B) (f : ℕ → ℕ) : ∀ n, (∀ t < n, f t < B) → ∑ t ∈ range n, f t * B ^ t < B ^ n
  | 0, _ => by simp
  | n + 1, h => by
    rw [sum_range_succ, pow_succ]
    have := digit_sum hB f n fun t ht => h t (by omega)
    have h2 := h n (by omega)
    calc _ < B ^ n + f n * B ^ n := by omega
      _ = (f n + 1) * B ^ n := by ring
      _ ≤ B * B ^ n := Nat.mul_le_mul_right _ h2
      _ = _ := by ring

theorem digit_get {B : ℕ} (hB : 0 < B) (f : ℕ → ℕ) (n : ℕ) (h : ∀ t < n, f t < B) (s : ℕ) (hs : s < n) : (∑ t ∈ range n, f t * B ^ t) / B ^ s % B = f s := by
  obtain ⟨r, rfl⟩ : ∃ r, n = s + 1 + r := ⟨n - (s + 1), by omega⟩
  rw [sum_range_add, sum_range_succ]
  have e : ∑ x ∈ range r, f (s + 1 + x) * B ^ (s + 1 + x) = B ^ s * (B * ∑ x ∈ range r, f (s + 1 + x) * B ^ x) := by
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun x _ => by ring
  have h1 := digit_sum hB f s fun t ht => h t (by omega)
  rw [e, show ∑ t ∈ range s, f t * B ^ t + f s * B ^ s + B ^ s * (B * ∑ x ∈ range r, f (s + 1 + x) * B ^ x) =
    ∑ t ∈ range s, f t * B ^ t + B ^ s * (f s + B * ∑ x ∈ range r, f (s + 1 + x) * B ^ x) by ring, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h1, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h s hs)]

theorem mix_lt (c m q : ℕ) : mix c m q < 2 ^ 59 := Nat.mod_lt _ (by norm_num)

/-- The sum over the codes. -/
def su (es : List ℕ) (f : ℕ → ℕ) : ℕ := (es.map f).sum

theorem su_cons (c : ℕ) (es : List ℕ) (f : ℕ → ℕ) : su (c :: es) f = f c + su es f := by simp [su]

theorem sum_inc (z m q : ℕ → ℕ) : ∀ es : List ℕ, su es (fun c => inc c (z c) (m c) (q c)) =
    (∑ t ∈ range 56, su es (fun c => place c (z c) (m c) (q c) t) * 32 ^ t) * 2 ^ 64 + su es (fun c => mix c (m c) (q c))
  | [] => by simp [su]
  | c :: es => by
    rw [su_cons, su_cons, sum_inc z m q es, inc, pack_eq]
    simp only [su_cons, add_mul, sum_add_distrib]; ring

theorem su_mono {es : List ℕ} {f g : ℕ → ℕ} (h : ∀ c ∈ es, f c ≤ g c) : su es f ≤ su es g := by
  induction es with
  | nil => simp [su]
  | cons c es ih => rw [su_cons, su_cons]; exact add_le_add (h c (by simp)) (ih fun c hc => h c (by simp [hc]))

theorem su_const (es : List ℕ) (a : ℕ) : su es (fun _ => a) = es.length * a := by
  induction es with
  | nil => simp [su]
  | cons c es ih => rw [su_cons, ih, List.length_cons]; ring

/-- The digits of the packed sum. -/
theorem dg_eq {es : List ℕ} (z m q : ℕ → ℕ) (hl : es.length ≤ 16) (h : ∀ t < 56, su es (fun c => place c (z c) (m c) (q c) t) < 32) (i f : ℕ) (hi : 5 * i + f < 56) :
    dg (su es fun c => inc c (z c) (m c) (q c)) i f = su es fun c => place c (z c) (m c) (q c) (5 * i + f) := by
  have h1 : su es (fun c => mix c (m c) (q c)) < 2 ^ 64 := by
    have := su_mono (es := es) (f := fun c => mix c (m c) (q c)) (g := fun _ => 2 ^ 59) fun c _ => (mix_lt _ _ _).le
    rw [su_const] at this
    calc _ ≤ _ := this
      _ ≤ 16 * 2 ^ 59 := Nat.mul_le_mul_right _ hl
      _ < _ := by norm_num
  rw [dg, sum_inc, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul, mul_comm _ (2 ^ 64), Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h1,
    add_zero, show (2 : ℕ) ^ (5 * (5 * i + f)) = 32 ^ (5 * i + f) by rw [pow_mul]; norm_num]
  exact digit_get (by norm_num) _ 56 h _ hi

end ElevenThrough28
