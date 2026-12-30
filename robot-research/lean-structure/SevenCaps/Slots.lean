import SevenCaps.Chart

/-!
# One base, two circles

`HasPieces`: the gap `G` of a base on the old circle and its gap `G'` on the new one, cut into pieces for the transport
lemma; `S` is an upper bound for the score.  `Slot`: what a plan for one interval has to satisfy (all conditions are linear,
so plans may be averaged: `Slot.comb`).  `chain`: plans for the intervals between consecutive centres give `HasPieces`.
-/

open MeasureTheory Metric Set

namespace SevenCaps

variable {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T]

/-- The old gap `G` and the new gap `G'` of one base can be cut into pieces with scores of sum at most `S`. -/
def HasPieces (μ : Measure T) (δ lam : ℝ) (G G' : Set T) (S : ℝ) : Prop :=
  ∃ (n : ℕ) (H K N E : ℕ → Set T) (s : ℕ → ℝ), (∀ k < n, IsPiece μ δ lam (H k) (K k) (N k) (E k) (s k)) ∧
    (∀ y ∈ G, ∃ k < n, y ∈ H k) ∧ (∀ y ∈ G', ∃ k < n, y ∈ K k) ∧
    (∀ k < n, ∀ y ∈ E k, ∀ y' ∈ closedBall y δ, ∃ j < n, y' ∈ N j) ∧ ∑ k ∈ Finset.range n, s k ≤ S

/-- **Transport lemma for bases.** -/
theorem transport_bases {μ : Measure T} [IsFiniteMeasure μ] {δ lam : ℝ} (hlam : 1 ≤ lam) {ι : Type*}
    (F : Finset ι) {G G' : ι → Set T} {S : ι → ℝ} (h : ∀ t ∈ F, HasPieces μ δ lam (G t) (G' t) (S t))
    (hG : ∀ y, ∃ t ∈ F, y ∈ G t) (hG' : ∀ y, ∃ t ∈ F, y ∈ G' t) : μ.real univ ≤ ∑ t ∈ F, S t := by
  choose! n H K N E s h1 h2 h3 h4 h5 using h
  have := transport (μ := μ) (δ := δ) hlam (F.sigma fun t => Finset.range (n t)) (H := fun i => H i.1 i.2)
    (K := fun i => K i.1 i.2) (N := fun i => N i.1 i.2) (E := fun i => E i.1 i.2) (S := fun i => s i.1 i.2)
    (fun i hi => by
      rw [Finset.mem_sigma, Finset.mem_range] at hi
      exact h1 i.1 hi.1 i.2 hi.2)
    (fun y => by
      obtain ⟨t, ht, hy⟩ := hG y
      obtain ⟨k, hk, hy⟩ := h2 t ht y hy
      exact ⟨⟨t, k⟩, by simp [ht, hk], hy⟩)
    (fun y => by
      obtain ⟨t, ht, hy⟩ := hG' y
      obtain ⟨k, hk, hy⟩ := h3 t ht y hy
      exact ⟨⟨t, k⟩, by simp [ht, hk], hy⟩)
    (fun i hi y hy y' hy' => by
      rw [Finset.mem_sigma, Finset.mem_range] at hi
      obtain ⟨j, hj, h⟩ := h4 i.1 hi.1 i.2 hi.2 y hy y' hy'
      exact ⟨⟨i.1, j⟩, by simp [hi.1, hj], h⟩)
  rw [Finset.sum_sigma] at this
  exact this.trans (Finset.sum_le_sum h5)

theorem HasPieces.mono {μ : Measure T} {δ lam : ℝ} {G G' : Set T} {S S' : ℝ} (h : HasPieces μ δ lam G G' S)
    (hS : S ≤ S') : HasPieces μ δ lam G G' S' := by
  obtain ⟨n, H, K, N, E, s, h1, h2, h3, h4, h5⟩ := h
  exact ⟨n, H, K, N, E, s, h1, h2, h3, h4, h5.trans hS⟩

/-- A base whose gap misses both circles. -/
theorem hasPieces_empty {μ : Measure T} {δ lam S : ℝ} (hS : 0 ≤ S) : HasPieces μ δ lam ∅ ∅ S :=
  ⟨0, fun _ => ∅, fun _ => ∅, fun _ => ∅, fun _ => ∅, fun _ => 0, by simp, by simp, by simp, by simp, by simpa⟩

/-- The trim condition at one end: `t = 0` no unused part, `t = 1` trimmed by `δ` at both sides, `t = 2` (cut of width
zero) trimmed by `δ` at the inner side only. -/
def Trim (δ : ℝ) (t : ℕ) (o m g : ℝ) : Prop :=
  (t = 0 ∧ g = 0) ∨ (t = 1 ∧ 0 ≤ g ∧ g = m - 2 * δ) ∨ (t = 2 ∧ o = 0 ∧ 0 ≤ g ∧ g = m - δ)

/-- A plan for one interval between two centres at distance (at least) `L`; places are measured from the first
centre.  Old interval `[oi, L - oj]`, new one `[hi, L - hj]`; `[s, e]` goes onto `[p, q]`, or (`free`) nothing is
mapped.  `c`: new length not mapped minus trimmed unused length. -/
structure Slot (δ lam : ℝ) (free : Prop) (bl br : ℕ) (oi oj hi hj L s e p q g g' c : ℝ) : Prop where
  old : oi + oj ≤ L
  new : hi + hj ≤ L
  s_ge : hi ≤ s
  s_le : s ≤ e
  e_le : e ≤ L - hj
  p_ge : oi ≤ p
  p_le : p ≤ q
  q_le : q ≤ L - oj
  sp : ¬free → s - p ≤ δ
  ps : ¬free → p - s ≤ δ
  eq : ¬free → e - q ≤ δ
  qe : ¬free → q - e ≤ δ
  dens : ¬free → e - s ≤ lam * (q - p)
  free_s : free → s = e
  free_p : free → p = q
  trimL : Trim δ bl oi (p - oi) g
  trimR : Trim δ br oj (L - oj - q) g'
  cost : (L - hj - hi) - (e - s) - g - g' ≤ c

/-- Weighted average over three vertices. -/
def avg (l f : Fin 3 → ℝ) : ℝ := l 0 * f 0 + l 1 * f 1 + l 2 * f 2

/-- Weights: nonnegative with sum 1. -/
structure IsWeight (l : Fin 3 → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ l v
  sum : l 0 + l 1 + l 2 = 1

section Avg
variable {l : Fin 3 → ℝ} (hl : IsWeight l)
include hl

theorem avg_mono {f g : Fin 3 → ℝ} (h : ∀ v, f v ≤ g v) : avg l f ≤ avg l g := by
  unfold avg
  have h0 := mul_le_mul_of_nonneg_left (h 0) (hl.nonneg 0)
  have h1 := mul_le_mul_of_nonneg_left (h 1) (hl.nonneg 1)
  have h2 := mul_le_mul_of_nonneg_left (h 2) (hl.nonneg 2)
  linarith

theorem avg_const (c : ℝ) : avg l (fun _ => c) = c := by
  unfold avg; rw [← add_mul, ← add_mul, hl.sum, one_mul]

omit hl in
theorem avg_add (f g : Fin 3 → ℝ) : avg l (fun v => f v + g v) = avg l f + avg l g := by unfold avg; ring
omit hl in
theorem avg_sub (f g : Fin 3 → ℝ) : avg l (fun v => f v - g v) = avg l f - avg l g := by unfold avg; ring
omit hl in
theorem avg_mul (c : ℝ) (f : Fin 3 → ℝ) : avg l (fun v => c * f v) = c * avg l f := by unfold avg; ring

theorem avg_nonneg {f : Fin 3 → ℝ} (h : ∀ v, 0 ≤ f v) : 0 ≤ avg l f := by
  have := avg_mono hl (f := fun _ => 0) h
  rwa [avg_const hl] at this

theorem avg_lt {f : Fin 3 → ℝ} {c : ℝ} (h : ∀ v, f v < c) : avg l f < c := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ v, 0 ≤ l v * (c - f v) := fun v => mul_nonneg (hl.nonneg v) (sub_nonneg.2 (h v).le)
  have e : l 0 * (c - f 0) + l 1 * (c - f 1) + l 2 * (c - f 2) = c - avg l f := by
    unfold avg; linear_combination c * hl.sum
  have hz : ∀ v, l v = 0 := by
    intro v
    have h2 : l v * (c - f v) = 0 := by
      have a0 := h1 0; have a1 := h1 1; have a2 := h1 2
      fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    rcases mul_eq_zero.1 h2 with h2 | h2
    · exact h2
    · linarith [h v]
  have := hl.sum
  rw [hz 0, hz 1, hz 2] at this
  norm_num at this

theorem Trim.comb {δ : ℝ} {t : ℕ} {o m g : Fin 3 → ℝ} (h : ∀ v, Trim δ t (o v) (m v) (g v)) :
    Trim δ t (avg l o) (avg l m) (avg l g) := by
  rcases h 0 with h0 | h0 | h0
  · obtain rfl := h0.1
    refine Or.inl ⟨rfl, ?_⟩
    have : g = fun _ => 0 := funext fun v => by
      rcases h v with h | h | h
      · exact h.2
      · exact absurd h.1 (by norm_num)
      · exact absurd h.1 (by norm_num)
    rw [this, avg_const hl]
  · obtain rfl := h0.1
    have : ∀ v, 0 ≤ g v ∧ g v = m v - 2 * δ := fun v => by
      rcases h v with h | h | h
      · exact absurd h.1 (by norm_num)
      · exact h.2
      · exact absurd h.1 (by norm_num)
    refine Or.inr (Or.inl ⟨rfl, avg_nonneg hl fun v => (this v).1, ?_⟩)
    rw [show g = fun v => m v - (fun _ => 2 * δ) v from funext fun v => (this v).2, avg_sub, avg_const hl]
  · obtain rfl := h0.1
    have : ∀ v, o v = 0 ∧ 0 ≤ g v ∧ g v = m v - δ := fun v => by
      rcases h v with h | h | h
      · exact absurd h.1 (by norm_num)
      · exact absurd h.1 (by norm_num)
      · exact h.2
    refine Or.inr (Or.inr ⟨rfl, ?_, avg_nonneg hl fun v => (this v).2.1, ?_⟩)
    · rw [show o = fun _ => 0 from funext fun v => (this v).1, avg_const hl]
    · rw [show g = fun v => m v - (fun _ => δ) v from funext fun v => (this v).2.2, avg_sub, avg_const hl]

/-- **Plans may be averaged.** -/
theorem Slot.comb {δ lam : ℝ} {free : Prop} {bl br : ℕ} {oi oj hi hj L s e p q g g' c : Fin 3 → ℝ}
    (h : ∀ v, Slot δ lam free bl br (oi v) (oj v) (hi v) (hj v) (L v) (s v) (e v) (p v) (q v) (g v) (g' v) (c v)) :
    Slot δ lam free bl br (avg l oi) (avg l oj) (avg l hi) (avg l hj) (avg l L) (avg l s) (avg l e) (avg l p)
      (avg l q) (avg l g) (avg l g') (avg l c) where
  old := by rw [← avg_add]; exact avg_mono hl fun v => (h v).old
  new := by rw [← avg_add]; exact avg_mono hl fun v => (h v).new
  s_ge := avg_mono hl fun v => (h v).s_ge
  s_le := avg_mono hl fun v => (h v).s_le
  e_le := by rw [← avg_sub]; exact avg_mono hl fun v => (h v).e_le
  p_ge := avg_mono hl fun v => (h v).p_ge
  p_le := avg_mono hl fun v => (h v).p_le
  q_le := by rw [← avg_sub]; exact avg_mono hl fun v => (h v).q_le
  sp hf := by rw [← avg_sub, ← avg_const hl δ]; exact avg_mono hl fun v => (h v).sp hf
  ps hf := by rw [← avg_sub, ← avg_const hl δ]; exact avg_mono hl fun v => (h v).ps hf
  eq hf := by rw [← avg_sub, ← avg_const hl δ]; exact avg_mono hl fun v => (h v).eq hf
  qe hf := by rw [← avg_sub, ← avg_const hl δ]; exact avg_mono hl fun v => (h v).qe hf
  dens hf := by rw [← avg_sub, ← avg_sub, ← avg_mul]; exact avg_mono hl fun v => (h v).dens hf
  free_s hf := congrArg (avg l) (funext fun v => (h v).free_s hf)
  free_p hf := congrArg (avg l) (funext fun v => (h v).free_p hf)
  trimL := by rw [← avg_sub]; exact Trim.comb hl fun v => (h v).trimL
  trimR := by rw [← avg_sub, ← avg_sub]; exact Trim.comb hl fun v => (h v).trimR
  cost := by simp only [← avg_sub]; exact avg_mono hl fun v => (h v).cost

end Avg

/-! ### From plans to pieces -/

variable {P : ℝ} [hP : Fact (0 < P)] {u : ℝ → AddCircle P} {loc : AddCircle P → ℝ}

open Classical in
/-- One interval; `z`, `z'` are the true centres, their distance may be larger than `L`. -/
theorem slot_piece (h : Chart P u loc) {δ lam : ℝ} (hδ : 0 ≤ δ) (hlam : 1 ≤ lam) {free : Prop} {bl br : ℕ}
    {oi oj hi hj L s e p q g g' c z z' : ℝ}
    (hs : Slot δ lam free bl br oi oj hi hj L s e p q g g' c) (hz : 0 ≤ z) (hz' : z' ≤ P) (hL : L ≤ z' - z)
    (hoi : 0 ≤ oi) (hoj : 0 ≤ oj) :
    ∃ m m' : ℝ, z ≤ m ∧ m ≤ m' ∧ m' ≤ z' ∧
      (bl ≠ 0 → δ ≤ m - (z + oi)) ∧ (br ≠ 0 → δ ≤ z' - oj - m') ∧
      IsPiece volume δ lam (loc ⁻¹' Icc (z + oi) (z' - oj)) (loc ⁻¹' Icc (z + hi) (z' - hj))
        (Chart.freeEnd loc bl (z + oi) m ∪ Chart.freeEnd loc br m' (z' - oj))
        (Chart.trimEnd loc bl (z + oi + if bl = 1 then δ else 0) (m - δ) ∪
          Chart.trimEnd loc br (m' + δ) (z' - oj - if br = 1 then δ else 0))
        ((z' - z - oi - oj) + (c + if free then z' - z - L else 0) / lam) := by
  have hl0 : 0 < lam := by linarith
  set t := z' - z - L with ht
  have ht0 : 0 ≤ t := by linarith
  have a1 := hs.p_ge; have a2 := hs.p_le; have a3 := hs.q_le; have a4 := hs.s_ge; have a5 := hs.s_le
  have a6 := hs.e_le; have a7 := hs.cost
  -- the two ends
  have hL1 : (if bl = 0 then g = 0 else 0 ≤ g ∧ g = z + p - δ - (z + oi + if bl = 1 then δ else 0)) ∧
      (bl ≠ 0 → δ ≤ z + p - (z + oi)) := by
    rcases hs.trimL with ⟨rfl, h⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, _, h, h'⟩
    · simp [h]
    · norm_num; exact ⟨⟨h, by linarith⟩, by linarith⟩
    · norm_num; exact ⟨⟨h, by linarith⟩, by linarith⟩
  by_cases hf : free
  · have b1 := hs.free_s hf; have b2 := hs.free_p hf
    have hR : (if br = 0 then (if br = 0 then g' else g' + t) = 0 else 0 ≤ (if br = 0 then g' else g' + t) ∧
        (if br = 0 then g' else g' + t) = z' - oj - (if br = 1 then δ else 0) - (z + p + δ)) ∧
        (br ≠ 0 → δ ≤ z' - oj - (z + p)) := by
      rcases hs.trimR with ⟨rfl, h⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, _, h, h'⟩
      · simp [h]
      · norm_num; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · norm_num; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    refine ⟨z + p, z + p, by linarith, le_rfl, by linarith, hL1.2, hR.2, ?_⟩
    have := h.isPiece_interval (a := z + oi) (b := z' - oj) (c := z + hi) (e := z' - hj) (s := z + hi)
      (s' := z + hi) (m := z + p) (m' := z + p) (x := if bl = 1 then δ else 0) (x' := if br = 1 then δ else 0)
      (δ := δ) (lam := lam) (g := g) (g' := if br = 0 then g' else g' + t) (t := bl) (t' := br) hl0 hδ
      (by linarith) (by linarith) (by linarith) le_rfl (by linarith) le_rfl le_rfl (by linarith)
      (fun h => absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _))
      (by split_ifs <;> linarith) (by split_ifs <;> linarith) hL1.1 hR.1
    obtain ⟨m1, m2, m3, m4, m5, D, m6, m7⟩ := this
    refine ⟨m1, m2, m3, m4, m5, D, m6.trans ?_, m7⟩
    rw [ite_eq_left hf]
    have : (z' - hj - (z + hi) - (z + hi - (z + hi)) - (g + if br = 0 then g' else g' + t)) / lam ≤ (c + t) / lam := by
      gcongr
      split_ifs <;> linarith
    linarith
  · have b1 := hs.sp hf; have b2 := hs.ps hf; have b3 := hs.eq hf; have b4 := hs.qe hf; have b5 := hs.dens hf
    have hR : (if br = 0 then g' = 0 else 0 ≤ g' ∧
        g' = z' - oj - (if br = 1 then δ else 0) - (z + q + t + δ)) ∧ (br ≠ 0 → δ ≤ z' - oj - (z + q + t)) := by
      rcases hs.trimR with ⟨rfl, h⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, _, h, h'⟩
      · simp [h]
      · norm_num; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · norm_num; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    refine ⟨z + p, z + q + t, by linarith, by linarith, by linarith, hL1.2, hR.2, ?_⟩
    have := h.isPiece_interval (a := z + oi) (b := z' - oj) (c := z + hi) (e := z' - hj) (s := z + s)
      (s' := z + e + t) (m := z + p) (m' := z + q + t) (x := if bl = 1 then δ else 0)
      (x' := if br = 1 then δ else 0)
      (δ := δ) (lam := lam) (g := g) (g' := g') (t := bl) (t' := br) hl0 hδ
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
      (fun _ => abs_le.2 ⟨by linarith, by linarith⟩) (fun _ => abs_le.2 ⟨by linarith, by linarith⟩)
      (fun _ => by nlinarith)
      (by split_ifs <;> linarith) (by split_ifs <;> linarith) hL1.1 hR.1
    obtain ⟨m1, m2, m3, m4, m5, D, m6, m7⟩ := this
    refine ⟨m1, m2, m3, m4, m5, D, m6.trans ?_, m7⟩
    rw [ite_eq_right hf]
    have : (z' - hj - (z + hi) - (z + e + t - (z + s)) - (g + g')) / lam ≤ (c + 0) / lam := by
      gcongr
      linarith
    linarith

open Classical in
/-- **A chain of plans.**  Centres `z 0 = 0 ≤ z 1 ≤ … ≤ z n = P`. -/
theorem chain (h : Chart P u loc) {δ lam : ℝ} (hδ : 0 ≤ δ) (hlam : 1 ≤ lam) (n : ℕ) {z : ℕ → ℝ}
    (hz0 : z 0 = 0) (hzn : z n = P) (hmono : ∀ k < n, z k ≤ z (k + 1)) {free : ℕ → Prop} {bl br : ℕ → ℕ}
    {oi oj hi hj L c : ℕ → ℝ}
    (hs : ∀ k < n, ∃ s e p q g g', Slot δ lam (free k) (bl k) (br k) (oi k) (oj k) (hi k) (hj k) (L k) s e p q g g' (c k))
    (hL : ∀ k < n, L k ≤ z (k + 1) - z k) (hoi : ∀ k < n, 0 ≤ oi k) (hoj : ∀ k < n, 0 ≤ oj k)
    (hzero : ∀ k < n, (bl k = 2 → oi k = 0) ∧ (br k = 2 → oj k = 0))
    (hjoin : ∀ k, k + 1 < n → (br k = 2 ↔ bl (k + 1) = 2)) (hfirst : bl 0 ≠ 2) (hlast : br (n - 1) ≠ 2)
    {G G' : Set (AddCircle P)}
    (hG : ∀ y ∈ G, ∀ k < n, loc y ∈ Icc (z k) (z (k + 1)) → loc y ∈ Icc (z k + oi k) (z (k + 1) - oj k))
    (hG' : ∀ y ∈ G', ∀ k < n, loc y ∈ Icc (z k) (z (k + 1)) → loc y ∈ Icc (z k + hi k) (z (k + 1) - hj k)) :
    HasPieces volume δ lam G G' (∑ k ∈ Finset.range n,
      ((z (k + 1) - z k - oi k - oj k) + (c k + if free k then z (k + 1) - z k - L k else 0) / lam)) := by
  have hle : ∀ m, m ≤ n → 0 ≤ z m := by
    intro m
    induction m with
    | zero => intro _; rw [hz0]
    | succ m ih => intro hm; exact (ih (by omega)).trans (hmono m (by omega))
  have hle' : ∀ j, j ≤ n → z (n - j) ≤ P := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.sub_zero, hzn]
    | succ j ih =>
      intro hj
      have := hmono (n - (j + 1)) (by omega)
      rw [show n - (j + 1) + 1 = n - j by omega] at this
      exact this.trans (ih (by omega))
  have hle2 : ∀ m, m ≤ n → z m ≤ P := fun m hm => by
    have := hle' (n - m) (by omega)
    rwa [show n - (n - m) = m by omega] at this
  have hfind : ∀ r, 0 ≤ r → r ≤ P → ∃ k < n, r ∈ Icc (z k) (z (k + 1)) := by
    intro r hr hr'
    have : ∀ m, m ≤ n → r ≤ z m → ∃ k < n, r ∈ Icc (z k) (z (k + 1)) := by
      intro m
      induction m with
      | zero =>
        intro _ hr2
        have hn : 0 < n := by
          by_contra hcon
          have : n = 0 := by omega
          rw [this, hz0] at hzn
          linarith [hP.out]
        have : r = 0 := le_antisymm (hz0 ▸ hr2) hr
        exact ⟨0, hn, by rw [hz0, this], by rw [this, ← hz0]; exact hmono 0 hn⟩
      | succ m ih =>
        intro hm hr2
        by_cases h' : r ≤ z m
        · exact ih (by omega) h'
        · exact ⟨m, by omega, (not_le.1 h').le, hr2⟩
    exact this n le_rfl (by rw [hzn]; exact hr')
  choose! s e p q g g' hs using hs
  have hpiece := fun k hk => slot_piece h hδ hlam (hs k hk) (hle k (by omega)) (hle2 (k + 1) (by omega)) (hL k hk)
    (hoi k hk) (hoj k hk)
  choose! m m' b1 b2 b3 b4 b5 b6 using hpiece
  refine ⟨n, _, _, _, _, _, b6, ?_, ?_, ?_, le_rfl⟩
  · intro y hy
    obtain ⟨k, hk, hyk⟩ := hfind _ (h.mem y).1.le (h.mem y).2
    exact ⟨k, hk, hG y hy k hk hyk⟩
  · intro y hy
    obtain ⟨k, hk, hyk⟩ := hfind _ (h.mem y).1.le (h.mem y).2
    exact ⟨k, hk, hG' y hy k hk hyk⟩
  · intro k hk y hy y' hy'
    have hd : dist y y' ≤ δ := by rw [dist_comm]; exact hy'
    have z0 := hle k (by omega); have z1 := hle2 (k + 1) (by omega)
    have c1 := b1 k hk; have c2 := b2 k hk; have c3 := b3 k hk
    have o1 := hoi k hk; have o2 := hoj k hk
    rcases hy with hy | hy
    · unfold Chart.trimEnd at hy
      split_ifs at hy with h0 h1
      · exact hy.elim
      · obtain ⟨y1, y2⟩ : z k + oi k + δ < loc y ∧ loc y ≤ m k - δ := hy
        have := abs_le.1 (h.loc_near hd (by linarith) (by linarith))
        refine ⟨k, hk, Or.inl ?_⟩
        unfold Chart.freeEnd
        rw [ite_eq_right h0]
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨y1, y2⟩ : z k + oi k + 0 < loc y ∧ loc y ≤ m k - δ := hy
        have h2 : bl k = 2 := by
          rcases (hs k hk).trimL with h | h | h
          · exact absurd h.1 h0
          · exact absurd h.1 h1
          · exact h.1
        have hoz := (hzero k hk).1 h2
        have hk0 : k ≠ 0 := fun h => hfirst (h ▸ h2)
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hj2 : br j = 2 := (hjoin j hk).2 h2
        have hj := b5 j (by omega) (by omega)
        have hjz := (hzero j (by omega)).2 hj2
        have hj1 := b1 j (by omega); have hj3 := b2 j (by omega); have hj4 := hle j (by omega)
        have := abs_le.1 (h.loc_near hd (by simp only [Nat.succ_eq_add_one] at *; linarith) (by linarith))
        rcases le_total (z (j + 1)) (loc y') with h' | h'
        · refine ⟨j + 1, hk, Or.inl ?_⟩
          unfold Chart.freeEnd
          rw [ite_eq_right (by omega)]
          exact ⟨by simp only [Nat.succ_eq_add_one] at *; linarith, by simp only [Nat.succ_eq_add_one] at *; linarith⟩
        · refine ⟨j, by omega, Or.inr ?_⟩
          unfold Chart.freeEnd
          rw [ite_eq_right (by omega)]
          exact ⟨by simp only [Nat.succ_eq_add_one] at *; linarith, by simp only [Nat.succ_eq_add_one] at *; linarith⟩
    · unfold Chart.trimEnd at hy
      split_ifs at hy with h0 h1
      · exact hy.elim
      · obtain ⟨y1, y2⟩ : m' k + δ < loc y ∧ loc y ≤ z (k + 1) - oj k - δ := hy
        have := abs_le.1 (h.loc_near hd (by linarith) (by linarith))
        refine ⟨k, hk, Or.inr ?_⟩
        unfold Chart.freeEnd
        rw [ite_eq_right h0]
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨y1, y2⟩ : m' k + δ < loc y ∧ loc y ≤ z (k + 1) - oj k - 0 := hy
        have h2 : br k = 2 := by
          rcases (hs k hk).trimR with h | h | h
          · exact absurd h.1 h0
          · exact absurd h.1 h1
          · exact h.1
        have hoz := (hzero k hk).2 h2
        have hkn : k + 1 < n := by
          by_contra hcon
          exact hlast (by rwa [show n - 1 = k by omega])
        have hj2 : bl (k + 1) = 2 := (hjoin k hkn).1 h2
        have hj := b4 (k + 1) hkn (by omega)
        have hjz := (hzero (k + 1) hkn).1 hj2
        have hj1 := b2 (k + 1) hkn; have hj3 := b3 (k + 1) hkn; have hj4 := hle2 (k + 1 + 1) (by omega)
        have := abs_le.1 (h.loc_near hd (by linarith) (by linarith))
        rcases le_total (loc y') (z (k + 1)) with h' | h'
        · refine ⟨k, hk, Or.inr ?_⟩
          unfold Chart.freeEnd
          rw [ite_eq_right (by omega)]
          exact ⟨by linarith, by linarith⟩
        · refine ⟨k + 1, hkn, Or.inl ?_⟩
          unfold Chart.freeEnd
          rw [ite_eq_right (by omega)]
          exact ⟨by linarith, by linarith⟩

end SevenCaps
