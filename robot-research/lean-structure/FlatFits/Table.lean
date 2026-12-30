import FlatFits.Placed
import FlatFits.Prune
import Mathlib.Algebra.Order.Chebyshev

/-!
# The table of math-model 022: how many bases are not loose, and that it is sharp
-/

open scoped InnerProductSpace
open TriangleRules SimpleGraph Finset

namespace FlatFits

/-- **Edges against vertices** without rings of three or four: `(2e)² ≤ s²(s-1)`, written without
subtraction.  (No bound on the degrees is needed.) -/
theorem edges_sq_le {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (h : NoShortRing G) :
    (2 * G.edgeFinset.card) ^ 2 + Fintype.card W ^ 2 ≤ Fintype.card W ^ 3 := by
  have h1 : ∑ v, (1 + ∑ u ∈ G.neighborFinset v, G.degree u) ≤ ∑ _v : W, Fintype.card W :=
    sum_le_sum fun v _ => ball_card G h v
  have h2 : ∑ v, ∑ u ∈ G.neighborFinset v, G.degree u = ∑ u, G.degree u ^ 2 := by
    have : ∀ v, ∑ u ∈ G.neighborFinset v, G.degree u = ∑ u, if G.Adj v u then G.degree u else 0 := by
      intro v
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext u; simp
    rw [sum_congr rfl fun v _ => this v, sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, sq, ← card_neighborFinset_eq_degree]
    congr 2
    ext v; simp [G.adj_comm]
  rw [sum_add_distrib, h2] at h1
  simp only [sum_const, smul_eq_mul, card_univ, mul_one] at h1
  have h3 : (∑ v, G.degree v) ^ 2 ≤ Fintype.card W * ∑ v, G.degree v ^ 2 := by
    simpa using _root_.sq_sum_le_card_mul_sum_sq (s := (univ : Finset W)) (f := fun v => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges] at h3
  nlinarith [Nat.mul_le_mul_left (Fintype.card W) h1]

variable {V : Type*}

open Classical in
/-- **The table, lower bound** (math-model 022, "Consequences for loose bases").  A flat system on
`n` rays with `T` bases and `3T - n ≥ w`, `w ≤ 13`, that has a placement in space has at least
`minTouched w` bases that are not loose. -/
theorem table_bound [Fintype V] {x : V → E} {T : Finset (Finset V)} (h : Places x T) (hT : Flat T)
    {w : ℕ} (hw : w ≤ 13) (hn : Fintype.card V + w ≤ 3 * T.card) :
    (loose T).card + minTouched w ≤ T.card := by
  have h1 := card_support T
  have h2 := h.count hT
  have h3 := (baseGraph T).card_edgeFinset_induce_support
  have h4 := edges_sq_le ((baseGraph T).induce (baseGraph T).support) ((h.noShortRing hT).induce _)
  have he : w ≤ ((baseGraph T).induce (baseGraph T).support).edgeFinset.card := by omega
  have h5 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 he) 2
  by_contra hc
  have h6 : Fintype.card (baseGraph T).support < minTouched w := by omega
  have h7 := h5.trans (Nat.le_of_add_right_le h4)
  have h8 := (Nat.add_le_add_right h5 _).trans h4
  by_cases w12 : 12 ≤ w
  · have := loose_le_of_twelve h hT (by omega)
    interval_cases w <;> simp [minTouched] at hc <;> omega
  by_cases w10 : 10 ≤ w
  · have := loose_le_of_ten h hT (by omega)
    interval_cases w <;> simp [minTouched] at hc <;> omega
  clear h7 h5 h4 h3 h2 h1 hc he hn
  generalize Fintype.card (baseGraph T).support = s at h6 h8
  interval_cases w <;> simp only [minTouched, List.getD_cons_zero, List.getD_cons_succ] at h6 <;>
    first
      | omega
      | (interval_cases s <;> omega)

/-! ### Sharpness -/

theorem mem_loose {T : Finset (Finset V)} {t : Finset V} :
    t ∈ loose T ↔ t ∈ T ∧ ∀ s ∈ T, s ≠ t → Disjoint s t := by
  simp only [loose, mem_filter]

/-- The placement moved along an injection of the rays. -/
theorem FaithfulOn.map {W : Type*} {x : W → E} {T : Finset (Finset W)} (h : FaithfulOn x T)
    (e : W ↪ V) : ∃ y, FaithfulOn y (T.map (mapEmbedding e).toEmbedding) := by
  classical
  let y : V → E := Function.extend e x 0
  have ye : ∀ w, y (e w) = x w := fun w => e.injective.extend_apply _ _ _
  have cov : ∀ v, Covered (T.map (mapEmbedding e).toEmbedding) v → ∃ w, Covered T w ∧ e w = v := by
    rintro v ⟨t, ht, hv⟩
    obtain ⟨s, hs, rfl⟩ := mem_map.1 ht
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hv
    exact ⟨w, ⟨s, hs, hw⟩, rfl⟩
  refine ⟨y, fun v hv => ?_, fun v w hv hw hvw r => ?_, fun v w hv hw hvw => ?_⟩
  · obtain ⟨v, kv, rfl⟩ := cov v hv; rw [ye]; exact h.ne_zero v kv
  · obtain ⟨v, kv, rfl⟩ := cov v hv
    obtain ⟨w, kw, rfl⟩ := cov w hw
    rw [ye, ye]; exact h.not_parallel v w kv kw (fun q => hvw (by rw [q])) r
  · obtain ⟨v, kv, rfl⟩ := cov v hv
    obtain ⟨w, kw, rfl⟩ := cov w hw
    rw [ye, ye, h.orth_iff v w kv kw fun q => hvw (by rw [q])]
    constructor
    · rintro ⟨t, ht, a, b⟩
      exact ⟨_, mem_map_of_mem _ ht, mem_map_of_mem e a, mem_map_of_mem e b⟩
    · rintro ⟨t, ht, a, b⟩
      obtain ⟨s, hs, rfl⟩ := mem_map.1 ht
      exact ⟨s, hs, (mem_map' e).1 a, (mem_map' e).1 b⟩

/-- Pairwise different triples. -/
def distinct : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | t :: ts => ts.all (fun s => differ t s) && distinct ts

theorem card_triples {n : ℕ} [NeZero n] {ts : List (ℕ × ℕ × ℕ)} (ht : checkTriples n ts = true)
    (h : distinct ts = true) : (triples n ts).card = ts.length := by
  have hp : (ts.map (tri n)).Nodup := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [distinct, Bool.and_eq_true, List.all_eq_true] at h
      have ht' : checkTriples n ts = true := by
        rw [checkTriples, List.all_cons, Bool.and_eq_true] at ht; exact ht.2
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih ht' h.2⟩
      obtain ⟨s, hs, e⟩ := List.mem_map.1 hm
      have hd := h.1 s hs
      obtain ⟨⟨a1, a2, a3⟩, -⟩ := checkTriples_spec ht t (by simp)
      obtain ⟨⟨b1, b2, b3⟩, -⟩ := checkTriples_spec ht' s hs
      have key : ∀ i, i < n → Fin.ofNat n i ∈ tri n t → inTri i s = true := by
        intro i hi hm
        rw [← e, mem_tri b1 b2 b3] at hm
        simpa [inTri, Nat.mod_eq_of_lt hi] using hm
      simp only [differ, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true] at hd
      exact hd ⟨key _ a1 (by simp [tri]), key _ a2 (by simp [tri]), key _ a3 (by simp [tri])⟩
  have := List.toFinset_card_of_nodup hp
  rw [List.length_map] at this
  exact this

/-- Column `w`: `w` shared rays, `minTouched w` bases, every ray in a base. -/
def columnOK (w : ℕ) (c : ℕ × List (ℕ × ℕ × ℕ) × List ℕ) : Bool :=
  (1).ble c.1 && (distinct c.2.1 && ((List.range c.1).all (fun i => c.2.1.any (inTri i)) &&
    (c.2.1.length == minTouched w && c.1 + w == 3 * c.2.1.length)))

theorem runColumnsOK : ((List.range 13).all fun i =>
    columnOK (i + 1) (columns.getD i (0, [], []))) = true := by decide +kernel

/-- What is needed for the induction over the number of loose bases. -/
def Example (w L : ℕ) (V : Type) [Fintype V] (T : Finset (Finset V)) : Prop :=
  Flat T ∧ T.card = minTouched w + L ∧ Fintype.card V + w = 3 * T.card ∧ L ≤ (loose T).card ∧
    (∀ t ∈ T, t.card = 3) ∧ (∀ v, Covered T v) ∧ ∃ x, FaithfulOn x T

theorem example_zero {w : ℕ} (hw : w ≤ 13) : ∃ n, ∃ T : Finset (Finset (Fin n)), Example w 0 (Fin n) T := by
  rcases Nat.eq_zero_or_pos w with rfl | h1
  · exact ⟨0, ∅, fun v => v.elim0, rfl, rfl, Nat.zero_le _, by simp, fun v => v.elim0, fun v => v.elim0, fun v => v.elim0,
      fun v => v.elim0, fun v => v.elim0⟩
  · have h := List.all_eq_true.1 runColumnsOK (w - 1) (List.mem_range.2 (by omega))
    rw [show w - 1 + 1 = w by omega] at h
    have hl : w - 1 < columns.length := by
      rw [show columns.length = 13 by decide +kernel]; omega
    have hm : columns.getD (w - 1) (0, [], []) ∈ columns := by
      have e : columns.getD (w - 1) (0, [], []) = columns[w - 1] := by simp [List.getD, hl]
      rw [e]; exact List.getElem_mem hl
    have run := List.all_eq_true.1 runColumns _ hm
    generalize columns.getD (w - 1) (0, [], []) = c at h hm run
    simp only [columnOK, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h run
    obtain ⟨n0, hd, hcov, h3, h4⟩ := h
    have : NeZero c.1 := ⟨by omega⟩
    obtain ⟨hf, x, hx⟩ := checkOne_sound run.2
    have ht : checkTriples c.1 c.2.1 = true := by
      have := run.2
      simp only [checkOne, check, Bool.and_eq_true, beq_iff_eq] at this
      have k := this.2.2.1.2
      rwa [this.1] at k
    have hcard := card_triples ht hd
    refine ⟨c.1, triples c.1 c.2.1, hf, by rw [hcard, h3]; rfl, by rw [hcard, Fintype.card_fin, h4],
      Nat.zero_le _, fun t k => (hx.bases t k).1, fun v => ?_, x, hx.faithfulOn⟩
    obtain ⟨t, k1, k2⟩ := List.any_eq_true.1 (List.all_eq_true.1 hcov v.val (List.mem_range.2 v.2))
    obtain ⟨⟨a1, a2, a3⟩, -⟩ := checkTriples_spec ht t k1
    exact ⟨tri c.1 t, mem_triples.2 ⟨t, k1, rfl⟩, (mem_tri a1 a2 a3 v).2 (by simpa [inTri] using k2)⟩

/-- One more loose base. -/
theorem example_succ {w L : ℕ} {V : Type} [Fintype V] {T : Finset (Finset V)} (h : Example w L V T) :
    ∃ T' : Finset (Finset (V ⊕ Fin 3)), Example w (L + 1) (V ⊕ Fin 3) T' := by
  classical
  obtain ⟨hf, hc, hn, hl, h3, hv, x, hx⟩ := h
  let i : V ↪ V ⊕ Fin 3 := Function.Embedding.inl
  let T0 : Finset (Finset (V ⊕ Fin 3)) := T.map (mapEmbedding i).toEmbedding
  let t : Finset (V ⊕ Fin 3) := {Sum.inr 0, Sum.inr 1, Sum.inr 2}
  have left : ∀ s ∈ T0, ∀ v ∈ s, ∃ u, v = Sum.inl u := by
    intro s hs v hv
    obtain ⟨s, -, rfl⟩ := mem_map.1 hs
    obtain ⟨u, -, rfl⟩ := mem_map.1 hv
    exact ⟨u, rfl⟩
  have right : ∀ v ∈ t, ∃ j, v = Sum.inr j := by
    intro v hv; simp only [t, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have dis : ∀ s ∈ T0, Disjoint s t := by
    intro s hs
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨u, rfl⟩ := left s hs v h1
    obtain ⟨j, e⟩ := right _ h2
    exact absurd e (by simp)
  have tn : t.Nonempty := ⟨Sum.inr 0, by simp [t]⟩
  have ht : t ∉ T0 := fun k => by
    have := dis t k; rw [disjoint_self] at this; exact tn.ne_empty this
  have nc : ∀ j, ¬Covered T0 (Sum.inr j : V ⊕ Fin 3) := by
    rintro j ⟨s, hs, hv⟩
    obtain ⟨u, e⟩ := left s hs _ hv
    exact absurd e (by simp)
  obtain ⟨y, hy⟩ := hx.map i
  have fl : Flat (insert t T0) := by
    intro v a ha b hb c hc ha' hb' hc'
    rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb <;>
      rcases mem_insert.1 hc with rfl | hc
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd ha' (Finset.disjoint_left.1 (dis b hb) hb')
    · exact Or.inr (Or.inr rfl)
    · exact absurd hb' (Finset.disjoint_left.1 (dis a ha) ha')
    · exact absurd hc' (Finset.disjoint_left.1 (dis a ha) ha')
    · obtain ⟨a, ka, rfl⟩ := mem_map.1 ha
      obtain ⟨b, kb, rfl⟩ := mem_map.1 hb
      obtain ⟨c, kc, rfl⟩ := mem_map.1 hc
      obtain ⟨u, hu, rfl⟩ := mem_map.1 ha'
      have := hf u a ka b kb c kc hu ((mem_map' i).1 hb') ((mem_map' i).1 hc')
      rcases this with rfl | rfl | rfl <;> simp
  have cd : (insert t T0).card = T.card + 1 := by
    rw [card_insert_of_notMem ht, card_map]
  refine ⟨insert t T0, fl, by rw [cd, hc]; ring, by
    rw [cd, Fintype.card_sum, Fintype.card_fin]; omega, ?_, ?_, ?_, ?_⟩
  · have sub : insert t ((loose T).map (mapEmbedding i).toEmbedding) ⊆ loose (insert t T0) := by
      intro s hs
      rcases mem_insert.1 hs with rfl | hs
      · refine mem_loose.2 ⟨mem_insert_self _ _, fun u hu hne => ?_⟩
        exact dis u ((mem_insert.1 hu).resolve_left hne)
      · obtain ⟨s, ks, rfl⟩ := mem_map.1 hs
        obtain ⟨ks, hd⟩ := mem_loose.1 ks
        refine mem_loose.2 ⟨mem_insert_of_mem (mem_map_of_mem _ ks), fun u hu hne => ?_⟩
        rcases mem_insert.1 hu with rfl | hu
        · exact (dis _ (mem_map_of_mem _ ks)).symm
        · obtain ⟨u, ku, rfl⟩ := mem_map.1 hu
          exact (disjoint_map i).2 (hd u ku fun e => hne (by rw [e]))
    have := card_le_card sub
    have nt : t ∉ (loose T).map (mapEmbedding i).toEmbedding := fun k => by
      obtain ⟨s, hs, e⟩ := mem_map.1 k
      exact ht (e ▸ mem_map_of_mem _ (mem_loose.1 hs).1)
    rw [card_insert_of_notMem nt, card_map] at this
    omega
  · intro s hs
    rcases mem_insert.1 hs with rfl | hs
    · exact card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩
    · obtain ⟨s, ks, rfl⟩ := mem_map.1 hs
      exact (card_map _).trans (h3 s ks)
  · rintro (v | j)
    · obtain ⟨s, hs, k⟩ := hv v
      exact ⟨_, mem_insert_of_mem (mem_map_of_mem _ hs), mem_map_of_mem i k⟩
    · exact ⟨t, mem_insert_self _ _, by fin_cases j <;> simp [t]⟩
  · have := attach (s := Sum.inr 0) (p := Sum.inr 1) (q := Sum.inr 2) hy (by simp) (by simp)
      (by simp) (nc 1) (nc 2)
    obtain ⟨z, hz⟩ := this
    refine ⟨z, ?_⟩
    convert hz

theorem example_exists {w : ℕ} (hw : w ≤ 13) (L : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (T : Finset (Finset V)), Example w L V T := by
  induction L with
  | zero => obtain ⟨n, T, h⟩ := example_zero hw; exact ⟨Fin n, inferInstance, T, h⟩
  | succ L ih =>
    obtain ⟨V, _, T, h⟩ := ih
    obtain ⟨T', h'⟩ := example_succ h
    exact ⟨V ⊕ Fin 3, inferInstance, T', h'⟩

end FlatFits
