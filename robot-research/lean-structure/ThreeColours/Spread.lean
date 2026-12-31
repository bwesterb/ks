import ThreeColours.Bits
import ThreeColours.Search

/-! Distributions on colourings: from lists and from proper three-colourings, transport, weights, cuts. -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace ThreeColours

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- A distribution on the sets with the property `P`, each element with probability at most `q`. -/
def SpreadP (P : Finset V → Prop) (q : ℝ) : Prop := ∃ μ : Finset V → ℝ, (∀ c, 0 ≤ μ c) ∧ (∀ c, μ c ≠ 0 → P c) ∧ ∑ c, μ c = 1 ∧ ∀ v, ∑ c, (if v ∈ c then μ c else 0) ≤ q

theorem spread_def {G : SimpleGraph V} {q : ℝ} : Spread G q ↔ SpreadP (IsColouring G) q := Iff.rfl

theorem SpreadP.mono {P : Finset V → Prop} {q r : ℝ} (h : SpreadP P q) (hq : q ≤ r) : SpreadP P r := by
  obtain ⟨μ, h1, h2, h3, h4⟩ := h
  exact ⟨μ, h1, h2, h3, fun v => (h4 v).trans hq⟩

/-- Image of a distribution. -/
theorem SpreadP.push {P : Finset V → Prop} {Q : Finset W → Prop} {q : ℝ} (h : SpreadP P q) (q0 : 0 ≤ q) (F : Finset V → Finset W) (hF : ∀ c, P c → Q (F c))
    (hv : ∀ w, (∃ v, ∀ c, w ∈ F c → v ∈ c) ∨ ∀ c, w ∉ F c) : SpreadP Q q := by
  obtain ⟨μ, h1, h2, h3, h4⟩ := h
  refine ⟨fun d => ∑ c, if F c = d then μ c else 0, fun d => Finset.sum_nonneg fun c _ => by split_ifs <;> simp [h1], fun d hd => ?_, ?_, fun w => ?_⟩
  · obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    split_ifs at hc with e
    · exact e ▸ hF c (h2 c hc)
    · exact absurd rfl hc
  · rw [Finset.sum_comm, ← h3]
    exact Finset.sum_congr rfl fun c _ => by simp
  · have e : ∑ d, (if w ∈ d then ∑ c, (if F c = d then μ c else 0) else 0) = ∑ c, if w ∈ F c then μ c else 0 := by
      have : ∀ d, (if w ∈ d then ∑ c, (if F c = d then μ c else 0) else 0) = ∑ c, if F c = d then (if w ∈ F c then μ c else 0) else 0 := fun d => by
        split_ifs with hw
        · exact Finset.sum_congr rfl fun c _ => by
            split_ifs with a b
            · rfl
            · exact absurd (a ▸ hw) b
            · rfl
        · exact (Finset.sum_eq_zero fun c _ => by
            split_ifs with a b
            · exact absurd (a ▸ b) hw
            · rfl
            · rfl).symm
      simp only [this]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => by simp
    rw [e]
    rcases hv w with ⟨v, hv⟩ | hv
    · refine (Finset.sum_le_sum fun c _ => ?_).trans (h4 v)
      by_cases hw : w ∈ F c
      · simp [hw, hv c hw]
      · simp only [hw, if_false]; split_ifs <;> simp [h1]
    · simpa [hv] using q0

/-- The uniform distribution on a list with repetitions. -/
theorem spread_family {P : Finset V → Prop} {N : ℕ} (hN : 0 < N) (C : Fin N → Finset V) (hC : ∀ i, P (C i)) {q : ℝ} (hq : ∀ v, ((Finset.univ.filter fun i => v ∈ C i).card : ℝ) ≤ q * N) : SpreadP P q := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine ⟨fun c => ∑ i, if C i = c then (N : ℝ)⁻¹ else 0, fun c => Finset.sum_nonneg fun i _ => by split_ifs <;> positivity, fun c hc => ?_, ?_, fun v => ?_⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    split_ifs at hi with e
    · exact e ▸ hC i
    · exact absurd rfl hi
  · rw [Finset.sum_comm]
    simp [hN'.ne']
  · have e : ∑ c, (if v ∈ c then ∑ i, (if C i = c then (N : ℝ)⁻¹ else 0) else 0) = ∑ i, if v ∈ C i then (N : ℝ)⁻¹ else 0 := by
      have : ∀ c, (if v ∈ c then ∑ i, (if C i = c then (N : ℝ)⁻¹ else 0) else 0) = ∑ i, if C i = c then (if v ∈ C i then (N : ℝ)⁻¹ else 0) else 0 := fun c => by
        split_ifs with hv
        · exact Finset.sum_congr rfl fun i _ => by
            split_ifs with a b
            · rfl
            · exact absurd (a ▸ hv) b
            · rfl
        · exact (Finset.sum_eq_zero fun i _ => by
            split_ifs with a b
            · exact absurd (a ▸ b) hv
            · rfl
            · rfl).symm
      simp only [this]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by simp
    rw [e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ hN']
    exact hq v

/-- The expected weight. -/
theorem SpreadP.weight {P : Finset V → Prop} {q : ℝ} (h : SpreadP P q) {w : V → ℝ} (w0 : ∀ v, 0 ≤ w v) : ∃ c, P c ∧ ∑ v ∈ c, w v ≤ q * ∑ v, w v := by
  obtain ⟨μ, h1, h2, h3, h4⟩ := h
  by_contra hn
  push Not at hn
  have k : ∑ c, μ c * ∑ v ∈ c, w v ≤ q * ∑ v, w v := by
    have : ∀ c, μ c * ∑ v ∈ c, w v = ∑ v, w v * if v ∈ c then μ c else 0 := fun c => by
      simp only [mul_ite, mul_zero]
      rw [Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
      exact Finset.sum_congr rfl fun v _ => mul_comm _ _
    simp only [this]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← Finset.mul_sum, mul_comm q]
    exact mul_le_mul_of_nonneg_left (h4 v) (w0 v)
  obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h3]; exact one_ne_zero : ∑ c, μ c ≠ 0)
  have : q * ∑ v, w v < ∑ c, μ c * ∑ v ∈ c, w v := by
    calc q * ∑ v, w v = ∑ c, μ c * (q * ∑ v, w v) := by rw [← Finset.sum_mul, h3, one_mul]
      _ < _ := Finset.sum_lt_sum (fun c _ => by
          by_cases e : μ c = 0
          · simp [e]
          · exact mul_le_mul_of_nonneg_left (hn c (h2 c e)).le (h1 c)) ⟨c, Finset.mem_univ _, mul_lt_mul_of_pos_left (hn c (h2 c hc)) (lt_of_le_of_ne (h1 c) hc.symm)⟩
  linarith

/-- Marks with repetitions. -/
theorem SpreadP.marks {P : Finset V → Prop} {q : ℝ} (h : SpreadP P q) (m : Multiset V) (hm : m.card = 5) (hq : q < 2 / 5) : ∃ c, P c ∧ m.countP (· ∈ c) ≤ 1 := by
  obtain ⟨c, hc, h⟩ := h.weight (w := fun v => (m.count v : ℝ)) fun v => Nat.cast_nonneg _
  refine ⟨c, hc, ?_⟩
  have e : ∀ s : Finset V, ∑ v ∈ s, m.count v = m.countP (· ∈ s) := fun s => by
    rw [Multiset.countP_eq_card_filter, ← Multiset.sum_count_eq_card (s := s) (fun a ha => (Multiset.mem_filter.1 ha).2)]
    exact Finset.sum_congr rfl fun a ha => by rw [Multiset.count_filter_of_pos ha]
  have e' : m.countP (· ∈ (Finset.univ : Finset V)) = 5 := by rw [← hm]; simp [Multiset.countP_eq_card]
  rw [← Nat.cast_sum, ← Nat.cast_sum, e, e, e'] at h
  have : (m.countP (· ∈ c) : ℝ) < 2 := by push_cast at h; linarith
  have : m.countP (· ∈ c) < 2 := by exact_mod_cast this
  omega

/-! ### Proper three-colourings -/

omit [Fintype W] [DecidableEq W] in
theorem oneLabel : OneLabel := by
  intro V _ _ G χ k
  refine ⟨fun v hv w hw h => ?_, fun t ht => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hw
    exact χ.valid h (hv.trans hw.symm)
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    have k3 : ∀ x y z k : Fin 3, x ≠ y → x ≠ z → y ≠ z → x = k ∨ y = k ∨ z = k := by decide
    have := k3 (χ a) (χ b) (χ c) k (χ.valid hab) (χ.valid hac) (χ.valid hbc)
    simpa using this

theorem spread_third {G : SimpleGraph V} (h : G.Colorable 3) : Spread G (1 / 3) := by
  obtain ⟨χ⟩ := h
  refine spread_family (by norm_num : 0 < 3) (fun k => Finset.univ.filter fun v => χ v = k) (fun k => oneLabel V G χ k) fun v => ?_
  have : (Finset.univ.filter fun k => v ∈ Finset.univ.filter fun v => χ v = k).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact ha.symm.trans hb
  have : ((Finset.univ.filter fun k => v ∈ Finset.univ.filter fun v => χ v = k).card : ℝ) ≤ 1 := by exact_mod_cast this
  norm_num at this ⊢
  exact this

/-! ### Parts of a family -/

/-- A set that colours the triangles inside `S`. -/
structure Partial (G : SimpleGraph V) (S : Finset V) (c : Finset V) : Prop where
  sub : c ⊆ S
  apart : ∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w
  meets : ∀ t, G.IsNClique 3 t → (∀ v ∈ t, v ∈ S) → ∃ v ∈ t, v ∈ c

omit [Fintype V] [Fintype W] [DecidableEq W] in
theorem partial_of {x : V → E} {S : Finset V} {c : Finset S} (h : IsColouring (orthGraph (part x S)) c) : Partial (orthGraph x) S (c.map (Function.Embedding.subtype _)) := by
  have k : ∀ {a b : V} (ha : a ∈ S) (hb : b ∈ S), (orthGraph x).Adj a b → (orthGraph (part x S)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := fun ha hb h => ⟨fun e => h.1 (Subtype.ext_iff.1 e), h.2⟩
  refine ⟨fun v hv => ?_, fun v hv w hw hvw => ?_, fun t ht hS => ?_⟩
  · simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hv
    obtain ⟨v, _, rfl⟩ := hv; exact v.2
  · simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hv hw
    obtain ⟨v, hv, rfl⟩ := hv
    obtain ⟨w, hw, rfl⟩ := hw
    exact h.apart v hv w hw (k v.2 w.2 hvw)
  · obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    have ha := hS a (by simp)
    have hb := hS b (by simp)
    have hd := hS d (by simp)
    obtain ⟨v, hv, hc⟩ := h.meets _ (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, k ha hb hab, k ha hd had, k hb hd hbd, rfl⟩)
    refine ⟨v, ?_, by simp [hc]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl <;> simp

omit [Fintype W] [DecidableEq W] in
theorem spread_part {x : V → E} {S : Finset V} {q : ℝ} (h : Spread (orthGraph (part x S)) q) (q0 : 0 ≤ q) : SpreadP (Partial (orthGraph x) S) q := by
  refine SpreadP.push h q0 (fun c => c.map (Function.Embedding.subtype _)) (fun c hc => partial_of hc) fun w => ?_
  by_cases hw : w ∈ S
  · exact .inl ⟨⟨w, hw⟩, fun c hc => by simpa [hw] using hc⟩
  · exact .inr fun c hc => hw (by simp at hc; exact hc.1)

/-- The rays in bases. -/
def inBase (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V := Finset.univ.filter fun v => ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b

omit [Fintype W] [DecidableEq W] in
theorem inBase_of {G : SimpleGraph V} [DecidableRel G.Adj] {t : Finset V} (ht : G.IsNClique 3 t) : ∀ v ∈ t, v ∈ inBase G := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  simp only [inBase, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hv with rfl | rfl | rfl
  · exact ⟨b, c, hab, hac, hbc⟩
  · exact ⟨a, c, hab.symm, hbc, hac⟩
  · exact ⟨a, b, hac.symm, hbc.symm, hab⟩

omit [Fintype W] [DecidableEq W] in
theorem covered_inBase (x : V → E) [DecidableRel (orthGraph x).Adj] : Covered (orthGraph (part x (inBase (orthGraph x)))) := by
  rintro ⟨v, hv⟩
  obtain ⟨a, b, h1, h2, h3⟩ := (Finset.mem_filter.1 hv).2
  have ht := inBase_of (SimpleGraph.is3Clique_iff.2 ⟨v, a, b, h1, h2, h3, rfl⟩)
  have k : ∀ {a b : V} (ha : a ∈ inBase (orthGraph x)) (hb : b ∈ inBase (orthGraph x)), (orthGraph x).Adj a b → (orthGraph (part x (inBase (orthGraph x)))).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
    fun ha hb h => ⟨fun e => h.1 (Subtype.ext_iff.1 e), h.2⟩
  have ha := ht a (by simp)
  have hb := ht b (by simp)
  exact ⟨{⟨v, hv⟩, ⟨a, ha⟩, ⟨b, hb⟩}, SimpleGraph.is3Clique_iff.2 ⟨_, _, _, k hv ha h1, k hv hb h2, k ha hb h3, rfl⟩, by simp⟩

omit [Fintype W] [DecidableEq W] in
/-- Rays outside the bases get 0. -/
theorem spread_inBase {x : V → E} [DecidableRel (orthGraph x).Adj] {q : ℝ} (h : Spread (orthGraph (part x (inBase (orthGraph x)))) q) (q0 : 0 ≤ q) : Spread (orthGraph x) q := by
  obtain ⟨μ, h1, h2, h3, h4⟩ := spread_part h q0
  exact ⟨μ, h1, fun c hc => ⟨(h2 c hc).apart, fun t ht => (h2 c hc).meets t ht (inBase_of ht)⟩, h3, h4⟩

/-! ### Cuts -/

omit [Fintype W] [DecidableEq W] in
theorem cut_bound {x : V → E} {S : Finset V} (hn : ¬∃ c, IsColouring (orthGraph x) c) (hS : BasesInside (orthGraph x) S) {p q : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q)
    (hp : Spread (orthGraph (part x S)) p) (hq : Spread (orthGraph (part x Sᶜ)) q) : 1 ≤ (crossings (orthGraph x) S).card * (p * q) := by
  obtain ⟨μ, h1, h2, h3, h4⟩ := spread_part hp p0
  obtain ⟨ν, k1, k2, k3, k4⟩ := spread_part hq q0
  set K := crossings (orthGraph x) S
  have clash : ∀ c d, μ c ≠ 0 → ν d ≠ 0 → ∃ e ∈ K, e.1 ∈ c ∧ e.2 ∈ d := by
    intro c d hc hd
    have C := h2 c hc
    have D := k2 d hd
    by_contra hno
    push Not at hno
    have mk : ∀ v ∈ c, ∀ w ∈ d, ¬(orthGraph x).Adj v w := fun v hv w hw h => hno (v, w) (by simp only [K, crossings, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨C.sub hv, Finset.mem_compl.1 (D.sub hw), h⟩) hv hw
    refine hn ⟨c ∪ d, fun v hv w hw h => ?_, fun t ht => ?_⟩
    · rcases Finset.mem_union.1 hv with hv | hv <;> rcases Finset.mem_union.1 hw with hw | hw
      · exact C.apart v hv w hw h
      · exact mk v hv w hw h
      · exact mk w hw v hv h.symm
      · exact D.apart v hv w hw h
    · rcases hS t ht with h | h
      · obtain ⟨v, hv, hc⟩ := C.meets t ht h
        exact ⟨v, hv, Finset.mem_union_left _ hc⟩
      · obtain ⟨v, hv, hc⟩ := D.meets t ht fun v hv => Finset.mem_compl.2 (h v hv)
        exact ⟨v, hv, Finset.mem_union_right _ hc⟩
  calc (1 : ℝ) = ∑ c, ∑ d, μ c * ν d := by simp only [← Finset.mul_sum, k3, mul_one, h3]
    _ ≤ ∑ c, ∑ d, ∑ e ∈ K, (if e.1 ∈ c then μ c else 0) * (if e.2 ∈ d then ν d else 0) := by
        refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
        have pos : ∀ e ∈ K, 0 ≤ (if e.1 ∈ c then μ c else 0) * (if e.2 ∈ d then ν d else 0) := fun e _ => mul_nonneg (by split_ifs <;> simp [h1]) (by split_ifs <;> simp [k1])
        by_cases hc : μ c = 0
        · rw [hc, zero_mul]; exact Finset.sum_nonneg (by simpa [hc] using pos)
        by_cases hd : ν d = 0
        · rw [hd, mul_zero]; exact Finset.sum_nonneg (by simpa [hd] using pos)
        obtain ⟨e, he, e1, e2⟩ := clash c d hc hd
        refine le_trans ?_ (Finset.single_le_sum pos he)
        simp [e1, e2]
    _ = ∑ e ∈ K, (∑ c, if e.1 ∈ c then μ c else 0) * ∑ d, if e.2 ∈ d then ν d else 0 := by
        simp only [Finset.sum_mul_sum]
        rw [Finset.sum_comm' (s := K) (t' := Finset.univ) (s' := fun _ => K) (by simp)]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ e ∈ K, p * q := Finset.sum_le_sum fun e _ => mul_le_mul (h4 _) (k4 _) (Finset.sum_nonneg fun d _ => by split_ifs <;> simp [k1]) p0
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end ThreeColours
