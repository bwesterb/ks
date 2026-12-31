import SixResidual.Certs
import SixResidual.Octants
import TwelveInterior.Arrange

/-!
# From a family of bases without a choice to a `World`

`c`: five bases; ray number `3 k + j` is `c k j`.  In the pattern with a side base the ray `c 4 2` lies in the plane 0.
-/

set_option linter.unusedSimpArgs false

open TwelveInterior SixResidual

namespace SixSearch

/-! ### Factors -/

lemma opp_smul2 {i : Fin 3} {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) {u v : Vec} (h : Opp i (s • u) (t • v)) : Opp i u v := by
  unfold Opp dot at *
  simp only [Pi.smul_apply, smul_eq_mul] at h
  have : (s * t) * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u i * v i) = 0 := by linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero hs ht))

lemma opp_symm {i : Fin 3} {u v : Vec} (h : Opp i u v) : Opp i v u := by
  unfold Opp at *; rw [dot_comm, h, mul_comm]

lemma self_ok {u : Vec} {a : Fin 3} (h : u a ≠ 0) : dot u u ≠ 0 ∧ ∀ i, i ≠ a → ¬Opp i u u := by
  have := mul_self_pos.2 h
  have p : ∀ i, 0 ≤ u i * u i := fun i => mul_self_nonneg _
  have p0 := p 0; have p1 := p 1; have p2 := p 2
  constructor
  · unfold dot; intro h; fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at this <;> linarith
  · intro i hi h
    unfold Opp dot at h
    fin_cases a <;> fin_cases i <;> first
      | exact absurd rfl hi
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at this h; linarith)

/-- The octants of the two libraries agree. -/
lemma oct_norm2 {q : Fin 4} {u : Vec} (h : InOct q u) : Nz (norm2 u) ∧ oct (norm2 u) = q := by
  have h0 := h.ne 0; have h1 := h.ne 1; have h2 := h.ne 2
  refine ⟨⟨div_ne_zero h1 h0, div_ne_zero h2 h0⟩, ?_⟩
  have e := octV_eq h.ne
  unfold octV at e
  rw [e]
  obtain ⟨s, hs⟩ := h
  have a := hs 0; have b := hs 1; have c := hs 2
  have k1 := mul_pos b a
  have k2 := mul_pos c a
  have s2 : 0 < s * s := mul_self_pos.2 (by rintro rfl; simp at a)
  have r : ∀ x y z w : ℝ, 0 < s * (x * y) * (s * (z * w)) → 0 < x * z * (y * w) := fun x y z w h => by
    have : s * (x * y) * (s * (z * w)) = s * s * (x * z * (y * w)) := by ring
    rw [this] at h; exact (mul_pos_iff_of_pos_left s2).1 h
  have k1 := r _ _ _ _ k1
  have k2 := r _ _ _ _ k2
  fin_cases q <;> simp [sg] at k1 k2 <;> simp [k1, k2, not_lt_of_gt]

/-! ### Lists -/

lemma chk_iff {n m : ℕ} {xs : List ℕ} {k : ℕ} (h : chk n m xs k = true) :
    k + xs.length = m ∧ ∀ i (hi : i < xs.length), xs[i] / 3 = k + i ∧ xs[i] < n := by
  induction xs generalizing k with
  | nil => rw [chk, Nat.beq_eq] at h; exact ⟨by simpa using h, fun i hi => by simp at hi⟩
  | cons x xs ih =>
    rw [chk, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, blt_iff] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨h4, h5⟩ := ih h3
    refine ⟨by rw [List.length_cons]; omega, fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨h1, h2⟩
    | succ i =>
      have := h5 i (by simpa using hi)
      rw [List.getElem_cons_succ]
      exact ⟨by omega, this.2⟩

lemma mem_blks {C a x l y : ℕ} {ys : List ℕ} (hy : y ∈ ys) (h : l ∈ blk C a x y) : l ∈ blks C a x ys := by
  induction ys with
  | nil => simp at hy
  | cons z ys ih =>
    rw [blks, mem_app]
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [Or.inl h, Or.inr (ih hy)]

lemma mem_rowPairs {C a l : ℕ} {xs : List ℕ} {i j : ℕ} (hij : i < j) (hj : j < xs.length)
    (h : l ∈ blk C a xs[i] xs[j]) : l ∈ rowPairs C a xs := by
  induction xs generalizing i j with
  | nil => simp at hj
  | cons z xs ih =>
    rw [rowPairs, mem_app]
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    cases i with
    | zero => exact Or.inl (mem_blks (List.getElem_mem (by simpa using hj)) h)
    | succ i => exact Or.inr (ih (by omega) (by simpa using hj) h)

lemma mem_blkH {C l x : ℕ} {xs : List ℕ} (hx : x ∈ xs) (h : l ∈ (bif sy C 1 x 12 then [aQ 1 x 12] else [])) :
    l ∈ blkH C xs := by
  induction xs with
  | nil => simp at hx
  | cons z xs ih =>
    rw [blkH, mem_app]
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [Or.inl h, Or.inr (ih hx)]

/-! ### The world -/

/-- Ray number `k`. -/
def rayOf (c : Fin 5 → Fin 3 → Vec) (k : ℕ) : Vec := c (Fin.ofNat 5 (k / 3)) (Fin.ofNat 3 (k % 3))

/-- The rays below `n` as pairs; above `n` something harmless. -/
noncomputable def ptOf (n : ℕ) (c : Fin 5 → Fin 3 → Vec) (k : ℕ) : ℝ × ℝ := if k < n then norm2 (rayOf c k) else (1, 1)

lemma ray_ne {k l : ℕ} (hkl : k ≠ l) (h : k / 3 = l / 3) : Fin.ofNat 3 (k % 3) ≠ Fin.ofNat 3 (l % 3) := by
  intro e
  have := congrArg Fin.val e
  simp only [Fin.val_ofNat] at this
  omega

/-- What can be read off from a pair of interior rays. -/
lemma blocked {n C : ℕ} {c : Fin 5 → Fin 3 → Vec}
    (hI : ∀ k < n, ∃ q : Fin 4, (q : ℕ) = oc C k ∧ InOct q (rayOf c k)) {x y : ℕ} (hx : x < n) (hy : y < n) (hn : n ≤ 15)
    {a : ℕ} {a' : Fin 3} (ha : (a' : ℕ) + 1 = a)
    (h : ∀ l ∈ blk C a x y, ¬Lit N (Hold (ptOf n c)) l) :
    dot (rayOf c x) (rayOf c y) ≠ 0 ∧ ∀ i, i ≠ a' → ¬Opp i (rayOf c x) (rayOf c y) := by
  obtain ⟨q, hq, hqx⟩ := hI x hx
  obtain ⟨r, hr, hry⟩ := hI y hy
  obtain ⟨nx, ox⟩ := oct_norm2 hqx
  obtain ⟨ny, oy⟩ := oct_norm2 hry
  rw [hq] at ox; rw [hr] at oy
  have px : ptOf n c x = norm2 (rayOf c x) := ite_eq_left hx
  have py : ptOf n c y = norm2 (rayOf c y) := ite_eq_left hy
  have ex := vec_norm2 hqx.ne
  have ey := vec_norm2 hry.ne
  have lit : ∀ {v : ℕ} {A : Prop}, (v < N ∧ (Hold (ptOf n c) v ↔ A)) → A → Lit N (Hold (ptOf n c)) v :=
    fun hv hA => Or.inl ⟨hv.1, hv.2.2 hA⟩
  constructor
  · intro h0
    rw [ex, ey] at h0
    have h0 := dot_smul2 (hqx.ne 0) (hry.ne 0) h0
    have hne := (perp_facts nx ny h0).1
    rw [ox, oy] at hne
    refine h (aP x y) ?_ (lit (hP (by omega) (by omega)) (by unfold Perp; rw [px, py]; exact h0))
    unfold blk
    rw [ne'_iff.2 hne]
    simp
  · intro i hi h0
    rw [ex, ey] at h0
    obtain ⟨h1, h2⟩ := (opp_iff_val nx ny i).1 (opp_smul2 (hqx.ne 0) (hry.ne 0) h0)
    rw [ox, oy] at h1
    have hs : sy C (i + 1) x y = false := by rw [← Bool.not_eq_true, sy_iff]; exact h1
    have hia : ne' ((i : ℕ) + 1) a = true := ne'_iff.2 (fun e => hi (Fin.ext (by omega)))
    refine h (aQ (i + 1) x y) ?_ (lit (hQ (by omega) (by omega) (by omega)) (by unfold Eqv; rw [px, py]; exact h2))
    unfold blk
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.reduceAdd, zero_add] at hs hia ⊢ <;> rw [hs, hia] <;> simp

/-- **A family without a choice gives a world.** -/
theorem world_of_family (P : Pat) (hn : P.n = if P.sd then 14 else 15) (hC : ∀ k, P.n ≤ k → oc P.C k = 0)
    (c : Fin 5 → Fin 3 → Vec) (hO : ∀ k, Orth (c k))
    (hI : ∀ k < P.n, ∃ q : Fin 4, (q : ℕ) = oc P.C k ∧ InOct q (rayOf c k))
    (hS : P.sd = true → c 4 2 0 = 0 ∧ (∀ i, i ≠ 0 → c 4 2 i ≠ 0) ∧ TwelveInterior.pos (oc P.C 12) 1 = TwelveInterior.pos (oc P.C 13) 1)
    (hc : ¬Selectable c) : World P (ptOf P.n c) := by
  have n15 : P.n ≤ 15 := by rw [hn]; split_ifs <;> omega
  have n14 : 14 ≤ P.n := by rw [hn]; split_ifs <;> omega
  have pt : ∀ k < P.n, ptOf P.n c k = norm2 (rayOf c k) := fun k hk => ite_eq_left hk
  have fact : ∀ k, Nz (ptOf P.n c k) ∧ oct (ptOf P.n c k) = oc P.C k := by
    intro k
    by_cases hk : k < P.n
    · obtain ⟨q, hq, h⟩ := hI k hk
      rw [pt k hk, ← hq]; exact oct_norm2 h
    · rw [hC k (not_lt.1 hk), ptOf, ite_eq_right hk]
      exact ⟨⟨one_ne_zero, one_ne_zero⟩, by simp [oct]⟩
  -- the plane ray of the side base and an interior ray
  have same : P.sd = true → ∀ x < P.n, dot (rayOf c x) (c 4 2) = 0 → ∀ y < P.n, dot (rayOf c y) (c 4 2) = 0 →
      Same 0 (rayOf c x) (rayOf c y) := by
    intro hs x _ h y _ h'
    obtain ⟨w0, wi, -⟩ := hS hs
    rw [same_iff (j := 1) (k := 2) (by decide) (by decide) (by decide)]
    unfold dot at h h'
    rw [w0, mul_zero, zero_add] at h h'
    have : c 4 2 1 * (rayOf c x 1 * rayOf c y 2 - rayOf c x 2 * rayOf c y 1) = 0 := by
      linear_combination rayOf c y 2 * h - rayOf c x 2 * h'
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (wi 1 (by decide)))
  have sameV : ∀ x < P.n, ∀ y < P.n, Same 0 (rayOf c x) (rayOf c y) →
      TwelveInterior.pos (oc P.C x) 1 = TwelveInterior.pos (oc P.C y) 1 ∧ Eqv (ptOf P.n c) 1 x y := by
    intro x hx y hy h
    obtain ⟨q, hq, hqx⟩ := hI x hx
    obtain ⟨r, hr, hry⟩ := hI y hy
    rw [vec_norm2 hqx.ne, vec_norm2 hry.ne] at h
    have h := (same_iff_val (oct_norm2 hqx).1 (oct_norm2 hry).1 0).1 (h.smul (hqx.ne 0) (hry.ne 0))
    rw [(oct_norm2 hqx).2, (oct_norm2 hry).2, hq, hr] at h
    unfold Eqv
    rw [pt x hx, pt y hy]
    exact h
  have r12 : dot (rayOf c 12) (c 4 2) = 0 := hO 4 0 2 (by decide)
  have r13 : dot (rayOf c 13) (c 4 2) = 0 := hO 4 1 2 (by decide)
  refine ⟨fun k => (fact k).1, fun k => (fact k).2, ?_, ?_, ?_⟩
  · intro x y h
    unfold Pat.un at h
    simp only [Bool.and_eq_true, ne'_iff, Nat.beq_eq, blt_iff] at h
    obtain ⟨⟨⟨h1, h2⟩, hx⟩, hy⟩ := h
    have h2 : x / 3 = y / 3 := h2
    obtain ⟨q, -, hqx⟩ := hI x hx
    obtain ⟨r, -, hry⟩ := hI y hy
    have h0 : dot (rayOf c x) (rayOf c y) = 0 := by
      unfold rayOf; rw [h2]; exact hO _ _ _ (ray_ne h1 h2)
    rw [vec_norm2 hqx.ne, vec_norm2 hry.ne] at h0
    unfold Perp
    rw [pt x hx, pt y hy]
    exact dot_smul2 (hqx.ne 0) (hry.ne 0) h0
  · intro hs
    exact (sameV 12 (by omega) 13 (by omega) (same hs 12 (by omega) r12 13 (by omega) r13)).2
  · intro a xs h hok
    by_contra hno
    push Not at hno
    unfold Pat.ok at hok
    rw [Bool.and_eq_true, is3_iff] at hok
    obtain ⟨ha, hok⟩ := hok
    obtain ⟨a', ha'⟩ := fin_label ha
    apply hc
    have pairs : ∀ i j (hj : j < xs.length) (hij : i < j), (∀ i (hi : i < xs.length), xs[i] < P.n) →
        dot (rayOf c xs[i]) (rayOf c xs[j]) ≠ 0 ∧ ∀ l, l ≠ a' → ¬Opp l (rayOf c xs[i]) (rayOf c xs[j]) := by
      intro i j hj hij hlt
      exact blocked hI (hlt i _) (hlt j _) n15 ha' fun l hl =>
        hno l (by unfold rowLits; rw [mem_app]; exact Or.inl (mem_rowPairs hij hj hl))
    have both : ∀ {u v : Vec}, (dot u v ≠ 0 ∧ ∀ l, l ≠ a' → ¬Opp l u v) → dot v u ≠ 0 ∧ ∀ l, l ≠ a' → ¬Opp l v u :=
      fun h => ⟨by rw [dot_comm]; exact h.1, fun l hl ho => h.2 l hl (opp_symm ho)⟩
    cases h with
    | false =>
      obtain ⟨hlen, hx⟩ := chk_iff (show chk P.n 5 xs 0 = true from hok)
      rw [zero_add] at hlen
      have rk : ∀ k : Fin 5, rayOf c (xs[(k : ℕ)]'(by omega)) = c k (Fin.ofNat 3 ((xs[(k : ℕ)]'(by omega)) % 3)) := by
        intro k
        unfold rayOf
        have := (hx k (by omega)).1
        rw [show Fin.ofNat 5 ((xs[(k : ℕ)]'(by omega)) / 3) = k from Fin.ext (by rw [Fin.val_ofNat]; omega)]
      have ne0 : ∀ k : Fin 5, rayOf c (xs[(k : ℕ)]'(by omega)) a' ≠ 0 := fun k => by
        obtain ⟨q, -, h⟩ := hI _ (hx k (by omega)).2
        exact h.ne a'
      refine ⟨a', fun k => Fin.ofNat 3 ((xs[(k : ℕ)]'(by omega)) % 3), fun k => by rw [← rk k]; exact ne0 k, fun k l => ?_⟩
      show dot (c k _) (c l _) ≠ 0 ∧ _
      rw [← rk k, ← rk l]
      rcases lt_trichotomy (k : ℕ) l with hkl | hkl | hkl
      · exact pairs k l (by omega) hkl fun i hi => (hx i hi).2
      · rw [Fin.ext hkl]; exact self_ok (ne0 l)
      · exact both (pairs l k (by omega) hkl fun i hi => (hx i hi).2)
    | true =>
      have hok : (P.sd && ne' a 1 && chk P.n 4 xs 0) = true := hok
      rw [Bool.and_eq_true, Bool.and_eq_true, ne'_iff] at hok
      obtain ⟨⟨hsd, ha1⟩, hok⟩ := hok
      obtain ⟨hlen, hx⟩ := chk_iff hok
      rw [zero_add] at hlen
      obtain ⟨w0, wi, hpos⟩ := hS hsd
      have a0 : a' ≠ 0 := by rintro rfl; exact ha1 (by rw [← ha']; rfl)
      let f : Fin 5 → Fin 3 := fun k => if h : (k : ℕ) < 4 then Fin.ofNat 3 ((xs[(k : ℕ)]'(by omega)) % 3) else 2
      have rk : ∀ (k : Fin 5) (hk : (k : ℕ) < 4), c k (f k) = rayOf c (xs[(k : ℕ)]'(by omega)) := by
        intro k hk
        unfold rayOf
        have := (hx k (by omega)).1
        rw [show Fin.ofNat 5 ((xs[(k : ℕ)]'(by omega)) / 3) = k from Fin.ext (by rw [Fin.val_ofNat]; omega)]
        simp only [f, hk, dite_true]
      have r4 : ∀ (k : Fin 5), ¬(k : ℕ) < 4 → c k (f k) = c 4 2 := by
        intro k hk
        have : k = 4 := Fin.ext (by have := k.2; show (k : ℕ) = 4; omega)
        subst this; rfl
      have ne0 : ∀ k : Fin 5, c k (f k) a' ≠ 0 := fun k => by
        by_cases hk : (k : ℕ) < 4
        · rw [rk k hk]
          obtain ⟨q, -, h⟩ := hI _ (hx k (by omega)).2
          exact h.ne a'
        · rw [r4 k hk]; exact wi a' a0
      have plane : ∀ k (hk : k < 4), dot (rayOf c (xs[k]'(by omega))) (c 4 2) ≠ 0 ∧
          ∀ l, l ≠ a' → ¬Opp l (rayOf c (xs[k]'(by omega))) (c 4 2) := by
        intro k hk
        have hlt := (hx k (by omega)).2
        obtain ⟨q, -, hq⟩ := hI _ hlt
        have d0 : dot (rayOf c (xs[k]'(by omega))) (c 4 2) ≠ 0 := by
          intro h0
          obtain ⟨s1, s2⟩ := sameV _ hlt 12 (by omega) (same hsd _ hlt h0 12 (by omega) r12)
          have hv := hQ (p := ptOf P.n c) (i := 1) (x := xs[k]'(by omega)) (y := 12) (by omega) (by omega) (by omega)
          refine hno (aQ 1 (xs[k]'(by omega)) 12) ?_ (Or.inl ⟨hv.1, hv.2.2 s2⟩)
          unfold rowLits
          rw [mem_app]
          refine Or.inr (mem_blkH (List.getElem_mem (show k < xs.length by omega)) ?_)
          rw [sy_iff.2 s1]; simp
        refine ⟨d0, fun l hl ho => ?_⟩
        by_cases l0 : l = 0
        · subst l0
          unfold Opp at ho
          rw [w0, mul_zero] at ho
          exact d0 ho
        · have e : rayOf c (xs[k]'(by omega)) a' * c 4 2 a' = 0 := by
            unfold Opp dot at ho
            rw [w0, mul_zero, zero_add] at ho
            have := hl
            generalize rayOf c (xs[k]'(by omega)) = u at *
            fin_cases l <;> fin_cases a' <;> first
              | exact absurd rfl l0
              | exact absurd rfl a0
              | exact absurd rfl hl
              | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at ho ⊢; linarith)
          exact mul_ne_zero (hq.ne a') (wi a' a0) e
      refine ⟨a', f, ne0, fun k l => ?_⟩
      by_cases hk : (k : ℕ) < 4 <;> by_cases hl : (l : ℕ) < 4
      · rcases lt_trichotomy (k : ℕ) l with hkl | hkl | hkl
        · rw [rk k hk, rk l hl]; exact pairs k l (by omega) hkl fun i hi => (hx i hi).2
        · rw [Fin.ext hkl]; exact self_ok (ne0 l)
        · rw [rk k hk, rk l hl]; exact both (pairs l k (by omega) hkl fun i hi => (hx i hi).2)
      · rw [rk k hk, r4 l hl]; exact plane k hk
      · rw [r4 k hk, rk l hl]; exact both (plane l hl)
      · rw [show k = l from Fin.ext (by omega)]; exact self_ok (ne0 l)

end SixSearch
