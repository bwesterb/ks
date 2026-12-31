import RingsOfTransfers.Statement

/-! # The ring of a closed walk (combinatorial; any graph without a four-cycle) -/

open Classical TriangleRules OneMistake TouchingIslands

namespace RingsOfTransfers
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {m : ℕ} {S : ZMod m → Set V} {F : ZMod m → Finset V}

/-- The ring in the order of time: `b k` is the vertex added at time `k`; `m = 2h + 1`. -/
structure Core (G : SimpleGraph V) (T : Finset (Finset V)) (m h : ℕ) (S : ZMod m → Set V) (F : ZMod m → Finset V) (b : ZMod m → V) : Prop where
  hm : m = 2 * h + 1
  two : 2 ≤ h
  inj : Function.Injective b
  adj : ∀ k, G.Adj (b k) (b (k + h))
  mult : ∀ k, mult T (b k) = 2
  mem : ∀ k, b k ∈ F k ∧ b (k + h) ∈ F k ∧ ∀ l, b l ∈ F k → l = k ∨ l = k + h
  bases : ∀ k, ∀ t ∈ T, b k ∈ t → ∃ l, t = F l
  window : ∀ k i, b k ∈ S i ↔ ∃ s : ℕ, s < h ∧ i = k + 1 + s
  fixed : ∀ k v, v ∈ S k → (∀ i, v ≠ b i) → ∀ k', v ∈ S k'

lemma SingleFailure.F_unique {S : Set V} {F F' : Finset V} (h : SingleFailure G T S F) (h' : SingleFailure G T S F') : F = F' :=
  Finset.singleton_injective (h.one.fails.symm.trans h'.one.fails)

/-- Two steps of time: a cast fact. -/
lemma cast_ne {m : ℕ} (n : ℕ) (h0 : 0 < n) (h : n < m) : (n : ZMod m) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun k => absurd (Nat.le_of_dvd h0 k) (by omega)

/-- **The ring of a closed walk, in the order of time.** -/
theorem exists_core (hG : Sys G T) (W : ClosedWalk G T m S F) : ∃ b, Core G T m ((m - 1) / 2) S F b := by
  have m3 := W.three
  have : NeZero m := ⟨by omega⟩
  have n1 : ∀ k : ZMod m, k ≠ k + 1 := fun k e => cast_ne (m := m) 1 one_pos (by omega) (by
    push_cast; linear_combination -e)
  choose a ha b hb hs using W.step
  have ba : ∀ k, b k ≠ a k := fun k e => hb k (e ▸ ha k)
  have aS : ∀ k, a k ∉ S (k + 1) := fun k => by
    rw [hs]; rintro (e | e)
    · exact ba k e.symm
    · exact e.2 rfl
  have bS : ∀ k, b k ∈ S (k + 1) := fun k => by rw [hs]; exact Set.mem_insert _ _
  have stay : ∀ k v, v ∈ S k → v ≠ a k → v ∈ S (k + 1) := fun k v hv hne => by rw [hs]; exact Set.mem_insert_of_mem _ ⟨hv, hne⟩
  have new : ∀ k v, v ∈ S (k + 1) → v ∉ S k → v = b k := fun k v hv hn => by
    rw [hs] at hv; rcases hv with e | e
    · exact e
    · exact absurd e.1 hn
  -- every step is a transfer
  have tr : ∀ k, Transfer G T (F k) (F (k + 1)) (a k) (b k) := by
    intro k
    have d1 : ∀ v ∈ S k \ S (k + 1), v = a k := fun v hv => by by_contra c; exact hv.2 (stay k v hv.1 c)
    have d2 : ∀ v ∈ S (k + 1) \ S k, v = b k := fun v hv => new k v hv.1 hv.2
    have M : Matched G (symmDiff (S k) (S (k + 1))) := by
      have two : ∀ v ∈ symmDiff (S k) (S (k + 1)), v = a k ∨ v = b k := by
        rintro v (hv | hv)
        · exact .inl (d1 v hv)
        · exact .inr (d2 v hv)
      intro v hv y hy y' hy' h1 h2
      rcases two v hv with rfl | rfl <;> rcases two y hy with rfl | rfl <;> rcases two y' hy' with rfl | rfl <;>
        first | rfl | exact absurd h1 G.irrefl | exact absurd h2 G.irrefl
    obtain ⟨u, hu, y, hy, t, -⟩ := (exchange hG (W.single k) (W.single (k + 1)) M).2.2 (fun e => n1 k (W.inj e))
    rwa [d1 u hu, d2 y hy] at t
  -- an exchange is not undone at once
  have nb : ∀ k, b (k + 1) ≠ a k := by
    intro k e
    have h1 : b k = a (k + 1) := by
      by_contra c
      have h2 := stay (k + 1) (b k) (bS k) c
      exact (W.single (k + 1 + 1)).one.indep (b (k + 1)) (bS (k + 1)) (b k) h2 (e ▸ (tr k).adj)
    have h2 : S (k + 1 + 1) = S k := by
      rw [hs (k + 1), ← h1, e, hs k]
      ext v
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨rfl | ⟨h3, -⟩, h4⟩)
        exacts [ha k, absurd rfl h4, h3]
      · intro h3
        by_cases c : v = a k
        · exact .inl c
        · exact .inr ⟨.inr ⟨h3, c⟩, by rintro rfl; exact hb k h3⟩
    have h3 : F (k + 1 + 1) = F k := SingleFailure.F_unique (h2 ▸ W.single (k + 1 + 1)) (W.single k)
    exact cast_ne (m := m) 2 two_pos (by omega) (by push_cast; linear_combination W.inj h3)
  -- what is removed was added
  have rem : ∀ k, ∃ j, a k = b j := by
    intro k
    by_contra hn
    push Not at hn
    have : ∀ n : ℕ, a k ∉ S (k + 1 + n) := by
      intro n
      induction n with
      | zero => simpa using aS k
      | succ n ih =>
        intro h
        rw [show k + 1 + ((n + 1 : ℕ) : ZMod m) = (k + 1 + n) + 1 by push_cast; ring] at h
        exact hn _ (new _ _ h ih)
    refine this (m - 1) ?_
    rw [show k + 1 + ((m - 1 : ℕ) : ZMod m) = k by rw [Nat.cast_sub (by omega), ZMod.natCast_self]; push_cast; ring]
    exact ha k
  have mle : ∀ k, mult T (b k) ≤ 2 := fun k => by rcases (tr k).kind with h | h <;> omega
  -- double counting
  let Y : Finset V := Finset.univ.image b
  have bY : ∀ k, b k ∈ Y := fun k => Finset.mem_image_of_mem b (Finset.mem_univ k)
  have aY : ∀ k, a k ∈ Y := fun k => by obtain ⟨j, e⟩ := rem k; rw [e]; exact bY j
  have FT : ∀ k, F k ∈ T := fun k => (W.single k).miss.1
  have pr : ∀ k, ({b (k + 1), a k} : Finset V) ⊆ F (k + 1) ∩ Y := by
    intro k
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_inter]
    exact ⟨⟨(tr (k + 1)).mem.1, bY _⟩, (tr k).mem.2, aY k⟩
  have c2 : ∀ k, 2 ≤ (F (k + 1) ∩ Y).card := fun k => by rw [← Finset.card_pair (nb k)]; exact Finset.card_le_card (pr k)
  have cm : ∀ v, ({k | v ∈ F k} : Finset (ZMod m)).card ≤ mult T v := fun v => by
    rw [← Finset.card_image_of_injective _ W.inj]
    refine Finset.card_le_card fun t ht => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
    exact OneMistake.mem_through.2 ⟨FT k, (Finset.mem_filter.1 hk).2⟩
  have cY : Y.card ≤ m := by rw [← ZMod.card m]; exact Finset.card_image_le
  have dc : ∑ k, (F k ∩ Y).card = ∑ v ∈ Y, ({k | v ∈ F k} : Finset (ZMod m)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext v; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
  have c2' : ∀ k, 2 ≤ (F k ∩ Y).card := fun k => by have := c2 (k - 1); rwa [sub_add_cancel] at this
  have lo : 2 * m ≤ ∑ k, (F k ∩ Y).card := by
    calc 2 * m = ∑ _k : ZMod m, 2 := by simp [ZMod.card, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun k _ => c2' k
  have m2 : ∀ v ∈ Y, mult T v ≤ 2 := fun v hv => by obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv; exact mle k
  have hi1 : ∀ v ∈ Y, ({k | v ∈ F k} : Finset (ZMod m)).card ≤ 2 := fun v hv => (cm v).trans (m2 v hv)
  have hi : ∑ v ∈ Y, ({k | v ∈ F k} : Finset (ZMod m)).card ≤ 2 * Y.card := by
    calc _ ≤ ∑ _v ∈ Y, 2 := Finset.sum_le_sum hi1
      _ = _ := by simp [mul_comm]
  have cYm : Y.card = m := by omega
  have binj : Function.Injective b := by
    have : (Finset.univ.image b).card = (Finset.univ : Finset (ZMod m)).card := by rw [Finset.card_univ, ZMod.card]; exact cYm
    exact fun i j e => Finset.card_image_iff.1 this (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ j)) e
  have ev : ∀ v ∈ Y, ({k | v ∈ F k} : Finset (ZMod m)).card = 2 :=
    (Finset.sum_eq_sum_iff_of_le hi1).1 (by rw [Finset.sum_const, smul_eq_mul]; omega)
  have eF : ∀ k, (F k ∩ Y).card = 2 := fun k => ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun _ : ZMod m => 2) fun k _ => c2' k).1 (by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]; omega) k (Finset.mem_univ k)).symm
  have mu : ∀ k, mult T (b k) = 2 := fun k => le_antisymm (mle k) (by rw [← ev _ (bY k)]; exact cm _)
  have thr : ∀ k, ∀ t ∈ T, b k ∈ t → ∃ l, t = F l := by
    intro k t ht hk
    have : Finset.image F ({l | b k ∈ F l} : Finset (ZMod m)) = through T (b k) := by
      refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 ht
        exact OneMistake.mem_through.2 ⟨FT l, (Finset.mem_filter.1 hl).2⟩
      · rw [Finset.card_image_of_injective _ W.inj, ev _ (bY k)]; exact mle k
    have h2 := OneMistake.mem_through.2 ⟨ht, hk⟩
    rw [← this] at h2
    obtain ⟨l, -, e⟩ := Finset.mem_image.1 h2
    exact ⟨l, e.symm⟩
  have FY : ∀ k, F (k + 1) ∩ Y = {b (k + 1), a k} := fun k =>
    (Finset.eq_of_subset_of_card_le (pr k) (by rw [eF, Finset.card_pair (nb k)])).symm
  -- the joint base of an exchanged pair
  have sig : ∀ k, ∃ s, a k = b (s + 1) ∧ b k = a s := by
    intro k
    have h1 : common T {a k, b k} = 1 := by have := mu k; rcases (tr k).kind with h | h <;> omega
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (by unfold common at h1; omega : 0 < ({t ∈ T | {a k, b k} ⊆ t} : Finset _).card)
    simp only [Finset.mem_filter, Finset.insert_subset_iff, Finset.singleton_subset_iff] at ht
    obtain ⟨l, rfl⟩ := thr k t ht.1 ht.2.2
    have e := FY (l - 1)
    rw [sub_add_cancel] at e
    have p1 : a k ∈ F l ∩ Y := Finset.mem_inter.2 ⟨ht.2.1, aY k⟩
    have p2 : b k ∈ F l ∩ Y := Finset.mem_inter.2 ⟨ht.2.2, bY k⟩
    rw [e] at p1 p2
    simp only [Finset.mem_insert, Finset.mem_singleton] at p1 p2
    have kl : k ≠ l := by rintro rfl; exact (W.single k).miss.2 _ ht.2.1 (ha k)
    have p2' : b k = a (l - 1) := p2.resolve_left fun e => kl (binj e)
    refine ⟨l - 1, ?_, p2'⟩
    rw [sub_add_cancel]
    exact p1.resolve_right fun e => ba k (p2'.trans e.symm)
  choose σ s1 s2 using sig
  have ss : ∀ k, σ (σ k) = k - 1 := fun k => by
    have : b (σ (σ k) + 1) = b k := (s1 (σ k)).symm.trans (s2 k).symm
    linear_combination binj this
  have sp : ∀ k, σ (k + 1) = σ k + 1 := fun k => by
    have h1 := ss (σ (k + 1))
    rw [ss (k + 1), add_sub_cancel_right] at h1
    linear_combination -h1
  have sn : ∀ n : ℕ, σ n = σ 0 + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [sp, ih]; ring
  have sk : ∀ k, σ k = σ 0 + k := fun k => by have := sn k.val; rwa [ZMod.natCast_zmod_val] at this
  have cc : 2 * σ 0 = -1 := by have := ss 0; rw [sk (σ 0)] at this; linear_combination this
  have odd : m % 2 = 1 := by
    by_contra c
    have d : 2 ∣ m := by omega
    have := congrArg (ZMod.castHom d (ZMod 2)) cc
    rw [map_mul, map_neg, map_one, map_ofNat] at this
    revert this
    generalize (ZMod.castHom d (ZMod 2)) (σ 0) = z
    revert z; decide
  set h := (m - 1) / 2 with hh
  have hm : m = 2 * h + 1 := by omega
  have hc : 2 * (h : ZMod m) = -1 := by
    have : ((2 * h + 1 : ℕ) : ZMod m) = 0 := by rw [← hm]; exact ZMod.natCast_self m
    push_cast at this; linear_combination this
  have c0 : σ 0 = h := by linear_combination σ 0 * hc - (h : ZMod m) * cc
  have ab : ∀ k, a k = b (k + h + 1) := fun k => by rw [s1, sk, c0]; congr 1; ring
  have ab' : ∀ k, a (k + h) = b k := fun k => by rw [ab]; congr 1; linear_combination hc
  -- two is impossible
  have h2 : 2 ≤ h := by
    by_contra c
    have h1 : h = 1 := by omega
    have d := Finset.disjoint_left.1 (tr 1).disjoint
    have e1 : a 0 ∈ F (0 + 1) := (tr 0).mem.2
    have e2 : b (0 + h + 1) ∈ F (0 + h + 1) := (tr _).mem.1
    rw [← ab, h1] at e2
    rw [zero_add] at e1
    exact d e1 (by simpa using e2)
  refine ⟨b, hm, h2, binj, fun k => ?_, mu, fun k => ⟨(tr k).mem.1, ?_, fun l hl => ?_⟩, thr, ?_, ?_⟩
  · have := (tr (k + h)).adj; rwa [ab'] at this
  · have := (tr (k - 1)).mem.2
    rw [sub_add_cancel, ab] at this
    rwa [show k + h = k - 1 + h + 1 by ring]
  · have e := FY (k - 1)
    rw [sub_add_cancel] at e
    have : b l ∈ F k ∩ Y := Finset.mem_inter.2 ⟨hl, bY l⟩
    rw [e, ab] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e
    · exact .inl (binj e)
    · exact .inr ((binj e).trans (by ring))
  · -- the windows
    intro k i
    have inn : ∀ s : ℕ, s < h → b k ∈ S (k + 1 + s) := by
      intro s
      induction s with
      | zero => intro _; simpa using bS k
      | succ s ih =>
        intro hs'
        have := stay _ _ (ih (by omega)) (fun e => by
          rw [ab] at e
          have e := binj e
          refine cast_ne (m := m) (s + 1 + h + 1) (by omega) (by omega) ?_
          push_cast; linear_combination -e)
        rwa [show k + 1 + ((s + 1 : ℕ) : ZMod m) = k + 1 + s + 1 by push_cast; ring]
    have outt : ∀ s : ℕ, s ≤ h → b k ∉ S (k + 1 + h + s) := by
      intro s
      induction s with
      | zero =>
        intro _ hc'
        refine aS (k + h) ?_
        rw [ab', show k + (h : ZMod m) + 1 = k + 1 + h + ((0 : ℕ) : ZMod m) by push_cast; ring]
        exact hc'
      | succ s ih =>
        intro hs' hc'
        rw [show k + 1 + (h : ZMod m) + ((s + 1 : ℕ) : ZMod m) = k + 1 + h + s + 1 by push_cast; ring] at hc'
        have e := binj (new _ _ hc' (ih (by omega)))
        refine cast_ne (m := m) (1 + h + s) (by omega) (by omega) ?_
        push_cast; linear_combination -e
    constructor
    · intro hi'
      have e : i = k + 1 + ((i - k - 1).val : ZMod m) := by rw [ZMod.natCast_zmod_val]; ring
      refine ⟨(i - k - 1).val, ?_, e⟩
      by_contra c
      have lt := ZMod.val_lt (i - k - 1)
      refine outt ((i - k - 1).val - h) (by omega) ?_
      rw [Nat.cast_sub (by omega), show k + 1 + (h : ZMod m) + (((i - k - 1).val : ZMod m) - h) = k + 1 + ((i - k - 1).val : ZMod m) by ring, ← e]
      exact hi'
    · rintro ⟨s, hs', rfl⟩; exact inn s hs'
  · intro k v hv hne k'
    have : ∀ n : ℕ, v ∈ S (k + n) := by
      intro n
      induction n with
      | zero => simpa using hv
      | succ n ih =>
        have := stay _ _ ih (by rw [ab]; exact hne _)
        rwa [show k + ((n + 1 : ℕ) : ZMod m) = k + n + 1 by push_cast; ring]
    have := this (k' - k).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

section
variable {h : ℕ} {b : ZMod m → V}

lemma Core.half (C : Core G T m h S F b) : 2 * (h : ZMod m) = -1 := by
  have : ((2 * h + 1 : ℕ) : ZMod m) = 0 := by rw [← C.hm]; exact ZMod.natCast_self m
  push_cast at this; linear_combination this

/-- Vertices added at times that differ by less than `h` are selected together. -/
lemma Core.together (C : Core G T m h S F b) (k : ZMod m) {d : ℕ} (hd : d < h) : b k ∈ S (k + d + 1) ∧ b (k + d) ∈ S (k + d + 1) :=
  ⟨(C.window _ _).2 ⟨d, hd, by ring⟩, (C.window _ _).2 ⟨0, by have := C.two; omega, by push_cast; ring⟩⟩

lemma Core.adj_iff (C : Core G T m h S F b) (W : ClosedWalk G T m S F) (k l : ZMod m) : G.Adj (b k) (b l) ↔ l = k + h ∨ k = l + h := by
  have : NeZero m := ⟨by have := C.hm; omega⟩
  constructor
  · intro a
    have e : l = k + ((l - k).val : ZMod m) := by rw [ZMod.natCast_zmod_val]; ring
    have lt := ZMod.val_lt (l - k)
    have hm := C.hm
    set d := (l - k).val with hd
    rcases lt_or_ge d h with c | c
    · obtain ⟨h1, h2⟩ := C.together k c
      rw [← e] at h1 h2
      exact absurd a ((W.single _).one.indep _ h1 _ h2)
    rcases c.eq_or_lt with c | c
    · left; rw [e, ← c]
    rcases (show h + 1 ≤ d by omega).eq_or_lt with c' | c'
    · right; rw [e, ← c']; push_cast; linear_combination -C.half
    · obtain ⟨h1, h2⟩ := C.together l (d := m - d) (by omega)
      have e2 : l + ((m - d : ℕ) : ZMod m) = k := by
        rw [Nat.cast_sub lt.le, ZMod.natCast_self]; linear_combination e
      rw [e2] at h1 h2
      exact absurd a.symm ((W.single _).one.indep _ h1 _ h2)
  · rintro (rfl | rfl)
    · exact C.adj k
    · exact (C.adj l).symm

/-- **The ring in its own order.** -/
theorem Core.ring (hG : Sys G T) (C : Core G T m h S F b) (W : ClosedWalk G T m S F) :
    ∃ w, IsRingOf G T m S F (fun i => b (h * i)) w := by
  have hc := C.half
  have hm := C.hm
  have : NeZero m := ⟨by omega⟩
  have FT : ∀ k, F k ∈ T := fun k => (W.single k).miss.1
  -- the third member
  have ex : ∀ k : ZMod m, ∃ w, F k = {b k, b (k + h), w} ∧ w ≠ b k ∧ w ≠ b (k + h) := by
    intro k
    have ne := (C.adj k).ne
    obtain ⟨w, hw, hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {b k, b (k + h)}) (t := F k) (Finset.card_le_two.trans_lt (by
      rw [(hG.tri _ (FT k)).card_eq]; norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    refine ⟨w, (Finset.eq_of_subset_of_card_le ?_ ?_).symm, hw'.1, hw'.2⟩
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨(C.mem k).1, (C.mem k).2.1, hw⟩
    · rw [(hG.tri _ (FT k)).card_eq, Finset.card_eq_three.2 ⟨_, _, _, ne, Ne.symm hw'.1, Ne.symm hw'.2, rfl⟩]
  choose w hw w1 w2 using ex
  have e2 : ∀ k : ZMod m, (h : ZMod m) * (-2 * k) = k := fun k => by linear_combination -k * hc
  have wm : ∀ k, w k ∈ F k := fun k => by rw [hw k]; simp
  have off : ∀ k l, w k ≠ b l := fun k l e => by
    rcases (C.mem k).2.2 l (e ▸ wm k) with rfl | rfl
    · exact w1 _ e
    · exact w2 _ e
  refine ⟨fun i => w (h * i), ⟨⟨h, hm⟩, by have := C.two; omega, fun i j e => ?_, fun i j => ?_, fun i => C.mult _, fun k => ?_, fun k i => ?_,
    fun i k hk => ?_, fun i j => off _ _, fun k v hv hne => C.fixed k v hv fun l e => hne (-2 * l) (by simp only [e2]; exact e)⟩⟩
  · have := C.inj e; linear_combination -2 * this + (i - j) * hc
  · rw [C.adj_iff W]
    constructor
    · rintro (e | e)
      · left; linear_combination -2 * e + (j - i - 1) * hc
      · right; linear_combination -2 * e + (i - j - 1) * hc
    · rintro (rfl | rfl)
      · left; ring
      · right; ring
  · have e3 : (h : ZMod m) * (-2 * k + 1) = k + h := by linear_combination -k * hc
    simp only [e2, e3]; exact hw k
  · rw [C.window, show (m - 1) / 2 = h by omega]
    refine exists_congr fun s => and_congr_right fun _ => ⟨fun e => ?_, fun e => ?_⟩
    · linear_combination 2 * e + i * hc
    · linear_combination -(h : ZMod m) * e + (k - 1 - s) * hc
  · exact (W.single (h * i)).miss.2 _ (wm _) (C.fixed k _ hk (fun l => off _ l) _)

end
end RingsOfTransfers
