import Partial.Splitting

/-!
# The splitting theorem on a graph, and the field propagation (math-model 018)

`x : V → E` places the vertices of a graph `G`; adjacent vertices are orthogonal (further right angles are
allowed).  `p` is an axis.
-/

open scoped InnerProductSpace

namespace Partial

open TriangleRules Interval

variable {V : Type*}

/-! ### Proofs: the graph test -/

/-- a walk `w` from `v` to `u`, closed by the edge `u v`, as a row -/
theorem row_of_walk {G : SimpleGraph V} {K : Subfield ℝ} {p : E} {x : V → E} (h : IsPlaced G K p x) {u v : V}
    (huv : G.Adj u v) (w : G.Walk v u) :
    IsRow K p (fun i : Fin (w.length + 1) => x (w.getVert i)) ∧
    (∀ i : Fin (w.length + 1), i.1 < w.length → ((i + 1 : Fin (w.length + 1)) : ℕ) = i.1 + 1) ∧
    ((Fin.last w.length + 1 : Fin (w.length + 1)) : ℕ) = 0 := by
  have s1 : ∀ i : Fin (w.length + 1), i.1 < w.length → ((i + 1 : Fin (w.length + 1)) : ℕ) = i.1 + 1 :=
    fun i hi => Fin.val_add_one_of_lt (Fin.lt_def.2 (by simpa using hi))
  have s2 : ((Fin.last w.length + 1 : Fin (w.length + 1)) : ℕ) = 0 := by simp
  refine ⟨⟨h.axis, fun _ => h.ne_zero _, fun i => h.orth _ _ ?_, fun _ => h.no_pole _, fun _ => h.mem _⟩, s1, s2⟩
  rcases Nat.lt_or_ge i.1 w.length with hi | hi
  · rw [s1 i hi]; exact w.adj_getVert_succ hi
  · have : i = Fin.last _ := Fin.ext (le_antisymm (Nat.lt_succ_iff.1 i.2) hi)
    rw [this, s2]; simpa using huv

theorem graphTest : GraphTest := by
  intro V G K p x h d H
  have hle : H ≤ G := fun _ _ i => i.1
  constructor
  · intro u v huv hd hr
    obtain ⟨w⟩ := hr.symm
    obtain ⟨row, s1, s2⟩ := row_of_walk h huv (w.mapLe hle)
    have gv : ∀ i, (w.mapLe hle).getVert i = w.getVert i := fun i => by simp [SimpleGraph.Walk.mapLe]
    have len : (w.mapLe hle).length = w.length := by simp [SimpleGraph.Walk.mapLe]
    have e : StepLabelled p (fun i : Fin ((w.mapLe hle).length + 1) => x ((w.mapLe hle).getVert i))
        (Fin.last _) := by
      unfold StepLabelled; simp only [s2]; simpa using hd.1
    obtain ⟨i, hi, hl, hc⟩ := (rowTest K p _ row _ e).1
    have hi' : i.1 < (w.mapLe hle).length := by
      have := i.2; have : i.1 ≠ (w.mapLe hle).length := fun j => hi (Fin.ext j)
      omega
    unfold StepLabelled stepLab at *
    simp only [s1 i hi', s2] at hl hc
    simp only [gv] at hl hc
    have adj := w.adj_getVert_succ (i := i.1) (by omega)
    refine adj.2 ⟨hl, hc.trans ?_⟩
    have : w.getVert (w.mapLe hle).length = u := by rw [len]; simp
    simp only [Fin.val_last, this, SimpleGraph.Walk.getVert_zero]
    exact hd.2
  · intro u v u' v' huv hd huv' hd' ⟨a⟩ ⟨b⟩
    -- `v ⇝ v' - u' ⇝ u`, closed by `u v`
    set w : G.Walk v u := (b.mapLe hle).append (SimpleGraph.Walk.cons huv'.symm (a.reverse.mapLe hle)) with hw
    obtain ⟨row, s1, s2⟩ := row_of_walk h huv w
    have len : w.length = b.length + (a.length + 1) := by simp [hw, SimpleGraph.Walk.mapLe]
    have g1 : ∀ i, i ≤ b.length → w.getVert i = b.getVert i := fun i hi => by
      rw [hw, SimpleGraph.Walk.getVert_append]
      split_ifs with j
      · simp [SimpleGraph.Walk.mapLe]
      · have : i = b.length := by simp [SimpleGraph.Walk.mapLe] at j; omega
        subst this; simp [SimpleGraph.Walk.mapLe]
    have g2 : ∀ i, w.getVert (b.length + (i + 1)) = a.reverse.getVert i := fun i => by
      rw [hw, SimpleGraph.Walk.getVert_append]
      simp [SimpleGraph.Walk.mapLe]
    have e : StepLabelled p (fun i : Fin (w.length + 1) => x (w.getVert i)) (Fin.last _) := by
      unfold StepLabelled; simp only [s2]; simpa using hd.1
    let c : Fin (w.length + 1) := ⟨b.length, by omega⟩
    have hc1 : ((c + 1 : Fin (w.length + 1)) : ℕ) = b.length + (0 + 1) := s1 c (by change b.length < _; omega)
    have vc : w.getVert c = v' := by rw [show (c : ℕ) = b.length from rfl, g1 _ le_rfl]; simp
    have vc1 : w.getVert (c + 1 : Fin (w.length + 1)) = u' := by rw [hc1, g2]; simp
    have vl : w.getVert (Fin.last w.length) = u := by simp
    have vl1 : w.getVert (Fin.last w.length + 1 : Fin (w.length + 1)) = v := by rw [s2]; simp
    have R := (rowTest K p _ row _ e).2 c (by
      intro j; have := congrArg Fin.val j; change b.length = w.length at this; omega) ?_ ?_ ?_
    · unfold stepLab at R; simp only [vc, vc1, vl, vl1] at R
      change edgeLab p x u v = edgeLab p x v' u' ∨ edgeLab p x u v * edgeLab p x v' u' = 1 at R
      rwa [edgeLab_comm p x v' u'] at R
    · unfold StepLabelled; simp only [vc, vc1]; exact (inClass_comm hd').1
    · unfold stepLab; simp only [vc, vc1, vl, vl1]
      exact (inClass_comm hd').2.trans hd.2.symm
    · intro i hl hc
      by_contra hn
      push Not at hn
      have i1 : i.1 ≠ w.length := fun j => hn.1 (Fin.ext j)
      have i2 : i.1 ≠ b.length := fun j => hn.2 (Fin.ext j)
      have i3 := i.2
      have hi' : i.1 < w.length := by omega
      unfold StepLabelled at hl
      unfold stepLab at hc
      simp only [s1 i hi', vl, vl1] at hl hc
      have hc := hc.trans hd.2
      rcases Nat.lt_or_ge i.1 b.length with j | j
      · rw [g1 _ j.le, g1 _ j] at hl hc
        exact (b.adj_getVert_succ j).2 ⟨hl, hc⟩
      · obtain ⟨m, hm⟩ : ∃ m, i.1 = b.length + (m + 1) := ⟨i.1 - b.length - 1, by omega⟩
        rw [hm, g2, show b.length + (m + 1) + 1 = b.length + ((m + 1) + 1) by ring, g2] at hl hc
        exact (a.reverse.adj_getVert_succ (i := m) (by simp; omega)).2 ⟨hl, hc⟩

/-! ### Proofs: the field propagation -/

theorem InSpan.conj {K : Subfield ℝ} {t : ℝ} {z : ℂ} : InSpan K t z → InSpan K t ((starRingEnd ℂ) z) := by
  rintro ⟨A, hA, B, hB, rfl⟩
  exact ⟨A, hA, -B, K.neg_mem hB, by simp⟩

theorem InSpan.div {K : Subfield ℝ} {t c : ℝ} (hc : c ∈ K) {z : ℂ} : InSpan K t z → InSpan K t (z / c) := by
  rintro ⟨A, hA, B, hB, rfl⟩
  exact ⟨A / c, K.div_mem hA hc, B / c, K.div_mem hB hc, by push_cast; ring⟩

theorem InSpan.re {K : Subfield ℝ} {t : ℝ} {z : ℂ} : InSpan K t z → z.re ∈ K := by
  rintro ⟨A, hA, B, hB, rfl⟩; simpa using hA

theorem csq_self {v : E} (hv : v ≠ 0) : csq v v = 1 := by
  have := norm_ne_zero_iff.2 hv
  unfold csq; rw [real_inner_self_eq_norm_sq]; field_simp

theorem fieldPropagation : FieldPropagation := by
  intro V G K p x hG hp hx ho hX h1 h2
  obtain ⟨e₁, e₂, n1, n2, h12, o1, o2⟩ := exists_pair p hp
  have hnp := norm_ne_zero_iff.2 hp
  set h : V → ℝ := fun v => ⟪p, x v⟫_ℝ / ‖p‖ with hh
  have hh0 : ∀ v, h v ≠ 0 := fun v i => (hX v).2 (by
    rw [csq_height]; change (h v) ^ 2 / _ = 0; rw [i]; simp)
  have hXh : ∀ v, csq p (x v) * ‖x v‖ ^ 2 = h v ^ 2 := fun v => by
    have := norm_ne_zero_iff.2 (hx v)
    rw [csq_height]; change _ = (⟪p, x v⟫_ℝ / ‖p‖) ^ 2; field_simp
  -- 018's `a`: the point where the ray meets the plane at height one
  let a : V → ℂ := fun v => seen e₁ e₂ (x v) / h v
  let W : V → V → ℂ := fun u v => (starRingEnd ℂ) (a u) * a v
  have aRe : ∀ u v, (W u v).re = (⟪e₁, x u⟫_ℝ * ⟪e₁, x v⟫_ℝ + ⟪e₂, x u⟫_ℝ * ⟪e₂, x v⟫_ℝ) / (h u * h v) := fun u v => by
    have : W u v = (((starRingEnd ℂ) (seen e₁ e₂ (x u)) * seen e₁ e₂ (x v))) / ((h u * h v : ℝ) : ℂ) := by
      simp only [W, a, map_div₀, Complex.conj_ofReal]; push_cast; rw [div_mul_div_comm]
    rw [this, Complex.div_ofReal_re]; simp [seen]
  have inn : ∀ u v, ⟪x u, x v⟫_ℝ = h u * h v * (1 + (W u v).re) := fun u v => by
    have := hh0 u; have := hh0 v
    rw [frame_sum hp n1 n2 h12 o1 o2 (x u) (x v), aRe]
    change _ + h u * h v = _
    field_simp; ring
  have cs : ∀ u v, csq (x u) (x v) = csq p (x u) * csq p (x v) * (1 + (W u v).re) ^ 2 := fun u v => by
    have := norm_ne_zero_iff.2 (hx u); have := norm_ne_zero_iff.2 (hx v)
    have a1 := hXh u; have a2 := hXh v
    unfold csq at a1 a2 ⊢
    rw [inn u v, mul_pow, mul_pow, ← a1, ← a2]; field_simp
  let L : V → ℝ := fun v => (1 - csq p (x v)) / csq p (x v)
  have LK : ∀ v, L v ∈ K := fun v => K.div_mem (K.sub_mem K.one_mem (hX v).1) (hX v).1
  have Wself : ∀ v, W v v = L v := fun v => by
    have r := cs v v
    rw [csq_self (hx v)] at r
    have im : (W v v).im = 0 := by simp only [W]; rw [mul_comm, Complex.mul_conj]; simp
    have re0 : 0 ≤ (W v v).re := by
      simp only [W]; rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
    have X0 : 0 < csq p (x v) := lt_of_le_of_ne (by unfold csq; positivity) (hX v).2.symm
    have : csq p (x v) * (1 + (W v v).re) = 1 := by
      have : (csq p (x v) * (1 + (W v v).re)) ^ 2 = 1 := by linear_combination -r
      rcases sq1.1 this with i | i
      · exact i
      · have : 0 < csq p (x v) * (1 + (W v v).re) := by positivity
        linarith
    apply Complex.ext
    · rw [Complex.ofReal_re]; simp only [L]; rw [eq_div_iff X0.ne']; linarith
    · rw [im, Complex.ofReal_im]
  have adjRe : ∀ u v, G.Adj u v → (W u v).re = -1 := fun u v hu => by
    have := inn u v
    rw [ho u v hu] at this
    have := (mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero (hh0 u) (hh0 v))
    linarith
  have L0 : ∀ u v, G.Adj u v → L u ≠ 0 := fun u v hu i => by
    have : a u = 0 := by
      have k := Wself u
      rw [i] at k; simp only [W] at k; rw [mul_comm, Complex.mul_conj] at k
      exact Complex.normSq_eq_zero.1 (by exact_mod_cast k)
    have k := adjRe u v hu
    simp only [W, this] at k; norm_num at k
  have trans : ∀ u v w, L v ≠ 0 → W u w = W u v * W v w / (L v : ℂ) := fun u v w hv => by
    have : (L v : ℂ) ≠ 0 := by exact_mod_cast hv
    rw [eq_div_iff this, ← Wself]; simp only [W]; ring
  have Wconj : ∀ u v, W v u = (starRingEnd ℂ) (W u v) := fun u v => by simp only [W]; simp [mul_comm]
  -- the determinant of an edge
  have det : ∀ u v, G.Adj u v → (W u v).im ^ 2 = edgeLab p x u v ∧ (W u v).im ≠ 0 := fun u v hu => by
    have k : Complex.normSq (W u v) = L u * L v := by
      have k1 := Wself u; have k2 := Wself v
      simp only [W] at k1 k2 ⊢
      rw [mul_comm, Complex.mul_conj] at k1 k2
      rw [Complex.normSq_mul, Complex.normSq_conj]
      rw [show Complex.normSq (a u) = L u by exact_mod_cast k1, show Complex.normSq (a v) = L v by exact_mod_cast k2]
    rw [Complex.normSq_apply, adjRe u v hu] at k
    have x1 := (hX u).2; have x2 := (hX v).2
    have e : (W u v).im ^ 2 = edgeLab p x u v := by
      have : (W u v).im ^ 2 = L u * L v - 1 := by linarith
      rw [this]; simp only [L, edgeLab, lab]; field_simp; ring
    refine ⟨e, fun i => h1 u v hu ?_⟩
    rw [i, zero_pow two_ne_zero] at e
    unfold edgeLab lab at e
    have := (div_eq_zero_iff.1 e.symm).resolve_right (mul_ne_zero x1 x2)
    linarith
  have dK : ∀ u v, edgeLab p x u v ∈ K := fun u v => lab_mem (hX u).1 (hX v).1
  -- consecutive edges have the same class
  have cons : ∀ i j k, G.Adj i j → G.Adj j k → (W i j).im * (W j k).im ∈ K := fun i j k hij hjk => by
    have ck : csq (x i) (x k) ∈ K := by
      by_cases ik : i = k
      · rw [ik, csq_self (hx k)]; exact K.one_mem
      by_cases ak : G.Adj i k
      · unfold csq; rw [ho i k ak]; simp
      refine h2 i k ?_
      have le : G.dist i k ≤ 2 := by
        simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hij (SimpleGraph.Walk.cons hjk .nil))
      have n0 : G.dist i k ≠ 0 := fun h => ik ((hG.dist_eq_zero_iff).1 h)
      have n1 : G.dist i k ≠ 1 := fun h => ak (SimpleGraph.dist_eq_one_iff_adj.1 h)
      omega
    have lj := L0 j k hjk
    have re : (W i k).re = (1 - (W i j).im * (W j k).im) / L j := by
      rw [trans i j k lj, Complex.div_ofReal_re, Complex.mul_re, adjRe i j hij, adjRe j k hjk]; ring
    rw [cs, re] at ck
    set q := (W i j).im * (W j k).im with hq
    have q2 : q ^ 2 ∈ K := by
      rw [hq, mul_pow, (det i j hij).1, (det j k hjk).1]; exact K.mul_mem (dK _ _) (dK _ _)
    have X1 : L j + 1 ≠ 0 := by
      have := (hX j).2
      simp only [L]; field_simp; simpa using this
    have two : (2 : ℝ) ∈ K := by exact_mod_cast natCast_mem K 2
    have sqK : (1 + (1 - q) / L j) ^ 2 ∈ K := by
      have := K.div_mem ck (K.mul_mem (hX i).1 (hX k).1)
      rwa [mul_div_cancel_left₀ _ (mul_ne_zero (hX i).2 (hX k).2)] at this
    have e : q = ((L j + 1) ^ 2 + q ^ 2 - (1 + (1 - q) / L j) ^ 2 * L j ^ 2) / (2 * (L j + 1)) := by
      field_simp; ring
    rw [e]
    exact K.div_mem (K.sub_mem (K.add_mem (K.pow_mem (K.add_mem (LK j) K.one_mem) 2) q2)
      (K.mul_mem sqK (K.pow_mem (LK j) 2))) (K.mul_mem two (K.add_mem (LK j) K.one_mem))
  -- everything from one vertex with a neighbour
  intro i k
  by_cases ik : i = k
  · rw [ik, csq_self (hx k)]; exact K.one_mem
  obtain ⟨j, hij⟩ : ∃ j, G.Adj i j := by
    obtain ⟨w⟩ := hG.preconnected i k
    cases w with
    | nil => exact absurd rfl ik
    | cons h _ => exact ⟨_, h⟩
  set t := (W i j).im with ht
  have t2 : t ^ 2 ∈ K := by rw [(det i j hij).1]; exact dK _ _
  have t0 : t ≠ 0 := (det i j hij).2
  have imsymm : ∀ u v, (W v u).im = -(W u v).im := fun u v => by rw [Wconj u v]; simp
  have edgeSpan : ∀ u v, G.Adj u v → (∃ κ ∈ K, (W u v).im = κ * t) → InSpan K t (W u v) := by
    rintro u v huv ⟨κ, hκ, e⟩
    refine ⟨-1, K.neg_mem K.one_mem, κ, hκ, ?_⟩
    apply Complex.ext
    · simp [adjRe u v huv]
    · simp [e]
  have all : ∀ m, Relation.ReflTransGen G.Adj i m →
      (∀ v, G.Adj m v → ∃ κ ∈ K, (W m v).im = κ * t) ∧ InSpan K t (W i m) := by
    intro m hm
    induction hm with
    | refl =>
      refine ⟨fun v hv => ?_, ?_⟩
      · have q := cons j i v hij.symm hv
        rw [imsymm i j] at q
        refine ⟨-(-(W i j).im * (W i v).im) / t ^ 2, K.div_mem (K.neg_mem q) t2, ?_⟩
        rw [← ht]; field_simp
      · rw [Wself]; exact ⟨L i, LK i, 0, K.zero_mem, by simp⟩
    | @tail m m' _ hmm ih =>
      obtain ⟨κ, hκ, e⟩ := ih.1 m' hmm
      have κ0 : κ ≠ 0 := by rintro rfl; exact (det m m' hmm).2 (by rw [e, zero_mul])
      refine ⟨fun v hv => ?_, ?_⟩
      · have q := cons m m' v hmm hv
        rw [e] at q
        refine ⟨κ * t * (W m' v).im / (κ * t ^ 2), K.div_mem q (K.mul_mem hκ t2), ?_⟩
        field_simp
      · rw [trans i m m' (L0 m m' hmm)]
        exact (ih.2.mul t2 (edgeSpan m m' hmm ⟨κ, hκ, e⟩)).div (LK m)
  have R : (W i k).re ∈ K :=
    (all k ((SimpleGraph.reachable_iff_reflTransGen i k).1 (hG.preconnected i k))).2.re
  rw [cs]
  exact K.mul_mem (K.mul_mem (hX i).1 (hX k).1) (K.pow_mem (K.add_mem K.one_mem R) 2)

end Partial
