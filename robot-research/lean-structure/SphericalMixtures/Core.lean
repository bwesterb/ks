import SphericalMixtures.Statement

/-! # Mixtures: averages, full support, and independent choices in the pieces -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares Finset

namespace SphericalMixtures

theorem ind_nonneg {V : Type} (c : Finset V) (v : V) : 0 ≤ ind c v := by unfold ind; split_ifs <;> norm_num
theorem ind_le {V : Type} (c : Finset V) (v : V) : ind c v ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_of_mem {V : Type} {c : Finset V} {v : V} (h : v ∈ c) : ind c v = 1 := by unfold ind; rw [if_pos h]
theorem ind_of_not {V : Type} {c : Finset V} {v : V} (h : v ∉ c) : ind c v = 0 := by unfold ind; rw [if_neg h]

section
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- A weighted average of distributions. -/
theorem Mix.average {α : Type} [Fintype α] {w : α → ℝ} {μ : α → Finset V → ℝ} {p : α → V → ℝ} (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) (h : ∀ a, Mix G (μ a) (p a)) :
    Mix G (fun c => ∑ a, w a * μ a c) (fun v => ∑ a, w a * p a v) where
  nonneg c := sum_nonneg fun a _ => mul_nonneg (hw a) ((h a).nonneg c)
  support c hc := by
    obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero hc
    exact (h a).support c (right_ne_zero_of_mul ha)
  total := by rw [sum_comm]; simp only [← mul_sum, (h _).total, mul_one, h1]
  marginal v := by
    simp only [sum_mul]; rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [(h a).marginal v, mul_sum]; exact sum_congr rfl fun c _ => by ring

theorem Mix.mix {μ ν : Finset V → ℝ} {p q : V → ℝ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hp : Mix G μ p) (hq : Mix G ν q) :
    Mix G (fun c => t * μ c + (1 - t) * ν c) (fun v => t * p v + (1 - t) * q v) := by
  have := Mix.average (G := G) (α := Fin 2) (w := ![t, 1 - t]) (μ := ![μ, ν]) (p := ![p, q]) (by intro a; fin_cases a <;> simp [h0, h1]) (by simp)
    (by intro a; fin_cases a <;> simpa)
  simpa [Fin.sum_univ_two] using this

theorem Mixture.mix {p q : V → ℝ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hp : Mixture G p) (hq : Mixture G q) : Mixture G (fun v => t * p v + (1 - t) * q v) :=
  hp.elim fun _ a => hq.elim fun _ b => ⟨_, a.mix h0 h1 b⟩

open Classical in
theorem mix_single {c : Finset V} (hc : IsColouring G c) : Mix G (fun d => if d = c then 1 else 0) (ind c) where
  nonneg d := by split_ifs <;> norm_num
  support d hd := by by_cases h : d = c; · rwa [h]
                     · simp [h] at hd
  total := by simp
  marginal v := by simp

open Classical in
/-- One distribution that uses every usable colouring. -/
theorem full {p : V → ℝ} (h : Mixture G p) : ∃ μ, Mix G μ p ∧ ∀ c, c ∈ usable G p ↔ 0 < μ c := by
  obtain ⟨μ₀, h₀⟩ := h
  choose ν hν using fun c : usable G p => c.2
  let μ : Option (usable G p) → Finset V → ℝ := fun o => o.elim μ₀ ν
  have hμ : ∀ o, Mix G (μ o) p := by rintro (_ | c); exacts [h₀, (hν c).1]
  set N : ℝ := (Fintype.card (Option (usable G p)) : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have key := Mix.average (w := fun _ => N⁻¹) (fun _ => by positivity) (by rw [sum_const, card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ hN.ne') hμ
  have e : (fun v => ∑ _o : Option (usable G p), N⁻¹ * p v) = p := by
    ext v; rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]; rw [mul_inv_cancel₀ hN.ne', one_mul]
  rw [e] at key
  refine ⟨_, key, fun c => ⟨fun hc => ?_, fun hc => ⟨_, key, hc⟩⟩⟩
  refine sum_pos' (fun o _ => mul_nonneg (by positivity) ((hμ o).nonneg c)) ⟨some ⟨c, hc⟩, mem_univ _, mul_pos (by positivity) (hν ⟨c, hc⟩).2⟩

theorem usable_colouring {p : V → ℝ} {c : Finset V} (h : c ∈ usable G p) : IsColouring G c := h.elim fun _ k => k.1.support c k.2.ne'

theorem usable_of_ne {p : V → ℝ} {μ : Finset V → ℝ} (h : Mix G μ p) {c : Finset V} (hc : μ c ≠ 0) : c ∈ usable G p := ⟨μ, h, lt_of_le_of_ne (h.nonneg c) hc.symm⟩

end

/-! ### Independent choices -/

section
variable {V ι : Type} [Fintype V] [Fintype ι] {piece : V → ι}

open Classical in
/-- Selected or not, for a choice of one set in each piece. -/
noncomputable def sel (ω : ∀ i, Finset {v // piece v = i}) (v : V) : ℝ := ind (ω (piece v)) ⟨v, rfl⟩

open Classical in
/-- The two ends of a crossing are independent. -/
theorem expect {μ : ∀ i, Finset {v // piece v = i} → ℝ} (h1 : ∀ i, ∑ c, μ i c = 1) {v w : V} (ne : piece v ≠ piece w) :
    ∑ ω : ∀ i, Finset {v // piece v = i}, (∏ i, μ i (ω i)) * (sel ω v * sel ω w) =
      (∑ c, μ (piece v) c * ind c ⟨v, rfl⟩) * ∑ c, μ (piece w) c * ind c ⟨w, rfl⟩ := by
  let f : ∀ i, Finset {v // piece v = i} → ℝ := fun i c => if h : piece v = i then ind c ⟨v, h⟩ else 1
  let g : ∀ i, Finset {v // piece v = i} → ℝ := fun i c => if h : piece w = i then ind c ⟨w, h⟩ else 1
  have hf : ∀ ω : ∀ i, Finset {v // piece v = i}, ∏ i, f i (ω i) = sel ω v := fun ω => by
    rw [prod_eq_single (piece v)]; · simp [f, sel]
    · intro i _ hi; simp [f, hi.symm]
    · simp
  have hg : ∀ ω : ∀ i, Finset {v // piece v = i}, ∏ i, g i (ω i) = sel ω w := fun ω => by
    rw [prod_eq_single (piece w)]; · simp [g, sel]
    · intro i _ hi; simp [g, hi.symm]
    · simp
  have := (prod_univ_sum (fun i => (univ : Finset (Finset {v // piece v = i}))) fun i c => μ i c * (f i c * g i c)).symm
  rw [Fintype.piFinset_univ] at this
  calc _ = ∑ ω : ∀ i, Finset {v // piece v = i}, ∏ i, μ i (ω i) * (f i (ω i) * g i (ω i)) :=
        sum_congr rfl fun ω _ => by rw [prod_mul_distrib, prod_mul_distrib, hf, hg]
    _ = ∏ i, ∑ c, μ i c * (f i c * g i c) := this
    _ = _ := by
      rw [prod_eq_mul (piece v) (piece w) ne]
      · congr 1
        · exact sum_congr rfl fun c _ => by simp [f, g, ne.symm]
        · exact sum_congr rfl fun c _ => by simp [f, g, ne]
      · rintro i - ⟨a, b⟩; simp [f, g, a.symm, b.symm, h1]
      · simp
      · simp

open Classical in
theorem expect_one {μ : ∀ i, Finset {v // piece v = i} → ℝ} (h1 : ∀ i, ∑ c, μ i c = 1) : ∑ ω : ∀ i, Finset {v // piece v = i}, ∏ i, μ i (ω i) = 1 := by
  have := (prod_univ_sum (fun i => (univ : Finset (Finset {v // piece v = i}))) fun i c => μ i c).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]; exact prod_eq_one fun i _ => h1 i

variable {x : V → E}

omit [Fintype V] [Fintype ι] in
theorem part_adj {i : ι} (v w : {v // piece v = i}) : (orthGraph (part x piece i)).Adj v w ↔ (orthGraph x).Adj v.1 w.1 := by
  simp only [orthGraph_adj, part, ne_eq, Subtype.ext_iff]

theorem mem_move (ω : ∀ i, Finset {v // piece v = i}) {w : V} {i : ι} (q : piece w = i) (h : (⟨w, rfl⟩ : {u // piece u = piece w}) ∈ ω (piece w)) :
    (⟨w, q⟩ : {u // piece u = i}) ∈ ω i := by subst q; exact h

/-- A list `κ` of the crossings, each with an orientation. -/
structure Lists (x : V → E) (piece : V → ι) {κ : Type} (a b : κ → V) : Prop where
  adj : ∀ k, (orthGraph x).Adj (a k) (b k)
  ne : ∀ k, piece (a k) ≠ piece (b k)
  all : ∀ v w, (orthGraph x).Adj v w → piece v ≠ piece w → ∃ k, a k = v ∧ b k = w ∨ a k = w ∧ b k = v

variable {κ : Type} [Fintype κ] {a b : κ → V}

theorem sel_cases (ω : ∀ i, Finset {v // piece v = i}) (v : V) : sel ω v = 0 ∨ sel ω v = 1 := by unfold sel ind; split_ifs <;> simp

open Classical in
/-- **Every choice of colourings in the pieces has a conflict.** -/
theorem one_le_conflicts (L : Lists x piece a b) (hb : BasesInside x piece) (hu : Uncolourable x) {ω : ∀ i, Finset {v // piece v = i}}
    (hω : ∀ i, IsColouring (orthGraph (part x piece i)) (ω i)) : 1 ≤ ∑ k, sel ω (a k) * sel ω (b k) := by
  by_contra hlt
  have hk : ∀ k, ¬(sel ω (a k) = 1 ∧ sel ω (b k) = 1) := fun k ⟨h1, h2⟩ => hlt (by
    have := single_le_sum (f := fun k => sel ω (a k) * sel ω (b k)) (fun k _ => mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)) (mem_univ k)
    simpa [h1, h2] using this)
  refine hu ⟨univ.filter fun v => ⟨v, rfl⟩ ∈ ω (piece v), fun v hv w hw hvw => ?_, fun t ht => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hv hw
    by_cases e : piece v = piece w
    · have hw' : (⟨w, e.symm⟩ : {u // piece u = piece v}) ∈ ω (piece v) := mem_move ω e.symm hw
      exact (hω _).apart _ hv _ hw' ((part_adj _ _).2 hvw)
    · obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := L.all v w hvw e
      · exact hk k ⟨ind_of_mem hv, ind_of_mem hw⟩
      · exact hk k ⟨ind_of_mem hw, ind_of_mem hv⟩
  · obtain ⟨i, hi⟩ := hb t ht
    obtain ⟨u, v, w, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    have hu' := hi u (by simp); have hv := hi v (by simp); have hw := hi w (by simp)
    obtain ⟨⟨r, hr⟩, m, n⟩ := (hω i).meets {⟨u, hu'⟩, ⟨v, hv⟩, ⟨w, hw⟩} (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, (part_adj _ _).2 h1, (part_adj _ _).2 h2, (part_adj _ _).2 h3, rfl⟩)
    refine ⟨r, ?_, ?_⟩
    · simpa [Subtype.ext_iff] using m
    · subst hr; simpa using n

/-- The marginal of `v` in its own piece. -/
def at' (m : ∀ i, {v // piece v = i} → ℝ) (v : V) : ℝ := m (piece v) ⟨v, rfl⟩

open Classical in
/-- **The test (2) for any marginals**: independent choices have at least one conflict on average. -/
theorem one_le_mean (L : Lists x piece a b) (hb : BasesInside x piece) (hu : Uncolourable x) {m : ∀ i, {v // piece v = i} → ℝ}
    (hm : ∀ i, Mixture (orthGraph (part x piece i)) (m i)) : 1 ≤ ∑ k, at' m (a k) * at' m (b k) := by
  choose μ hμ using hm
  have h1 : ∀ i, ∑ c, μ i c = 1 := fun i => (hμ i).total
  have e : ∑ k, at' m (a k) * at' m (b k) = ∑ ω : ∀ i, Finset {v // piece v = i}, (∏ i, μ i (ω i)) * ∑ k, sel ω (a k) * sel ω (b k) := by
    simp only [mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [expect h1 (L.ne k)]; simp only [at', (hμ _).marginal]
  rw [e, ← expect_one h1]
  refine sum_le_sum fun ω _ => ?_
  by_cases h0 : ∏ i, μ i (ω i) = 0
  · rw [h0, zero_mul]
  · have hω : ∀ i, μ i (ω i) ≠ 0 := fun i => prod_ne_zero_iff.1 h0 i (mem_univ i)
    exact le_mul_of_one_le_right (prod_nonneg fun i _ => (hμ i).nonneg _) (one_le_conflicts L hb hu fun i => (hμ i).support _ (hω i))

open Classical in
/-- **If the average is exactly one** for marginals `m`, then every choice of colourings usable for `m` has exactly one conflict. -/
theorem conflicts_eq_one (L : Lists x piece a b) (hb : BasesInside x piece) (hu : Uncolourable x) {m : ∀ i, {v // piece v = i} → ℝ}
    (hm : ∀ i, Mixture (orthGraph (part x piece i)) (m i)) (h : ∑ k, at' m (a k) * at' m (b k) = 1) {ω : ∀ i, Finset {v // piece v = i}}
    (hω : ∀ i, ω i ∈ usable (orthGraph (part x piece i)) (m i)) : ∑ k, sel ω (a k) * sel ω (b k) = 1 := by
  choose μ hμ hfull using fun i => full (hm i)
  have h1 : ∀ i, ∑ c, μ i c = 1 := fun i => (hμ i).total
  have e : ∑ k, at' m (a k) * at' m (b k) = ∑ ω : ∀ i, Finset {v // piece v = i}, (∏ i, μ i (ω i)) * ∑ k, sel ω (a k) * sel ω (b k) := by
    simp only [mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [expect h1 (L.ne k)]; simp only [at', (hμ _).marginal]
  rw [h] at e
  have z : ∑ ω : ∀ i, Finset {v // piece v = i}, (∏ i, μ i (ω i)) * (∑ k, sel ω (a k) * sel ω (b k) - 1) = 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib]; rw [← e, expect_one h1, sub_self]
  have nn : ∀ ω ∈ (univ : Finset (∀ i, Finset {v // piece v = i})), 0 ≤ (∏ i, μ i (ω i)) * (∑ k, sel ω (a k) * sel ω (b k) - 1) := fun ω _ => by
    by_cases h0 : ∏ i, μ i (ω i) = 0
    · rw [h0, zero_mul]
    · have hω : ∀ i, μ i (ω i) ≠ 0 := fun i => prod_ne_zero_iff.1 h0 i (mem_univ i)
      exact mul_nonneg (prod_nonneg fun i _ => (hμ i).nonneg _) (sub_nonneg.2 (one_le_conflicts L hb hu fun i => (hμ i).support _ (hω i)))
  have := (sum_eq_zero_iff_of_nonneg nn).1 z ω (mem_univ _)
  have pos : 0 < ∏ i, μ i (ω i) := prod_pos fun i _ => (hfull i _).1 (hω i)
  linarith [(mul_eq_zero.1 this).resolve_left pos.ne']

open Classical in
/-- Then all other marginals made of the same colourings also give exactly one conflict on average. -/
theorem mean_eq_one (L : Lists x piece a b) (hb : BasesInside x piece) (hu : Uncolourable x) {m m' : ∀ i, {v // piece v = i} → ℝ}
    (hm : ∀ i, Mixture (orthGraph (part x piece i)) (m i)) (h : ∑ k, at' m (a k) * at' m (b k) = 1)
    (hm' : ∀ i, ∃ μ, Mix (orthGraph (part x piece i)) μ (m' i) ∧ ∀ c, μ c ≠ 0 → c ∈ usable (orthGraph (part x piece i)) (m i)) :
    ∑ k, at' m' (a k) * at' m' (b k) = 1 := by
  choose μ hμ hs using hm'
  have h1 : ∀ i, ∑ c, μ i c = 1 := fun i => (hμ i).total
  have e : ∑ k, at' m' (a k) * at' m' (b k) = ∑ ω : ∀ i, Finset {v // piece v = i}, (∏ i, μ i (ω i)) * ∑ k, sel ω (a k) * sel ω (b k) := by
    simp only [mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [expect h1 (L.ne k)]; simp only [at', (hμ _).marginal]
  rw [e, ← expect_one h1]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h0 : ∏ i, μ i (ω i) = 0
  · rw [h0, zero_mul]
  · rw [conflicts_eq_one L hb hu hm h fun i => hs i _ (prod_ne_zero_iff.1 h0 i (mem_univ i)), mul_one]

end

end SphericalMixtures
