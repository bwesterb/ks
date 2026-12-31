import CoincidentFailures.Main
import CoincidentFailures.Systems

/-!
# 085d, section 1, by the kernel; and a control

* `two_systems`: the 33 and the 44 rays: everything 085d says of them.  So the hypotheses of `two_poles`, `three_same` can be met.
* `colouring_needed`: with "no colouring" left out, `ThreeSame` is false: one base and three orthogonal poles near none of its rays.
-/

open scoped InnerProductSpace
open TriangleRules OneMistake Finset

namespace CoincidentFailures

/-! ### Whole numbers -/

def d5 (p q : ℤ × ℤ × ℤ) : ℤ := p.1 * q.1 + 5 * (p.2.1 * q.2.1) + p.2.2 * q.2.2
def d1 (p q : ℤ × ℤ × ℤ) : ℤ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

theorem sq5 : √(5 : ℝ) * √5 = 5 := Real.mul_self_sqrt (by norm_num)

theorem inner5 (p q : ℤ × ℤ × ℤ) : ⟪vec5 p, vec5 q⟫_ℝ = (d5 p q : ℝ) := by
  simp [vec5, d5, PiLp.inner_apply, Fin.sum_univ_three]; linear_combination (q.2.1 * p.2.1 : ℝ) * sq5
theorem inner1 (p q : ℤ × ℤ × ℤ) : ⟪vec1 p, vec1 q⟫_ℝ = (d1 p q : ℝ) := by
  simp [vec1, d1, PiLp.inner_apply, Fin.sum_univ_three]; ring
theorem inner15 (p q : ℤ × ℤ × ℤ) : ⟪vec1 p, vec5 q⟫_ℝ = ((p.1 * q.1 + p.2.2 * q.2.2 : ℤ) : ℝ) + ((p.2.1 * q.2.1 : ℤ) : ℝ) * √5 := by
  simp [vec1, vec5, PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- `A + B √5 > 0`. -/
def posi (A B : ℤ) : Bool := (decide (0 < A) && decide (0 ≤ B)) || (decide (0 < A) && decide (5 * B * B < A * A)) || (decide (0 < B) && decide (A * A < 5 * B * B))

theorem posi_sound {A B : ℤ} (h : posi A B = true) : 0 < (A : ℝ) + B * √5 := by
  have s := sq5; have s0 : 0 < √(5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  simp only [posi, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩
  · have a : (0 : ℝ) < A := by exact_mod_cast a
    have b : (0 : ℝ) ≤ B := by exact_mod_cast b
    positivity
  · have a : (0 : ℝ) < A := by exact_mod_cast a
    have b : (5 : ℝ) * B * B < A * A := by exact_mod_cast b
    by_contra n
    have : A ≤ -(B * √5) := by linarith
    have := mul_self_le_mul_self a.le this
    nlinarith
  · have a : (0 : ℝ) < B := by exact_mod_cast a
    have b : (A : ℝ) * A < 5 * B * B := by exact_mod_cast b
    by_contra n
    have : B * √5 ≤ -A := by linarith
    have := mul_self_le_mul_self (mul_pos a s0).le this
    nlinarith

/-- `2 ⟨p, v⟩² - |p|² |v|² = A + B √5`. -/
def exA (p v : ℤ × ℤ × ℤ) : ℤ := 2 * ((p.1 * v.1 + p.2.2 * v.2.2) ^ 2 + 5 * (p.2.1 * v.2.1) ^ 2) - d1 p p * d5 v v
def exB (p v : ℤ × ℤ × ℤ) : ℤ := 4 * (p.1 * v.1 + p.2.2 * v.2.2) * (p.2.1 * v.2.1)
/-- `v` is in the cap of `p`; `v` is outside. -/
def inn (p v : ℤ × ℤ × ℤ) : Bool := posi (exA p v) (exB p v)
def out (p v : ℤ × ℤ × ℤ) : Bool := posi (-exA p v) (-exB p v)

theorem excess (p v : ℤ × ℤ × ℤ) : 2 * ⟪vec1 p, vec5 v⟫_ℝ ^ 2 - ‖vec1 p‖ ^ 2 * ‖vec5 v‖ ^ 2 = (exA p v : ℝ) + exB p v * √5 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner1, inner5, inner15]
  simp only [exA, exB, d1, d5]; push_cast
  linear_combination 2 * (p.2.1 * v.2.1 : ℝ) ^ 2 * sq5

variable {R : List (ℤ × ℤ × ℤ)} {n : ℕ}

theorem inn_cap {p : ℤ × ℤ × ℤ} {v : Fin n} (h : inn p (R.getD v (0, 0, 0)) = true) : v ∈ cap (ray R) (vec1 p) := by
  rw [mem_cap]; have := posi_sound h; rw [← excess] at this; exact sub_pos.1 this
theorem out_cap {p : ℤ × ℤ × ℤ} {v : Fin n} (h : out p (R.getD v (0, 0, 0)) = true) : v ∉ cap (ray R) (vec1 p) := by
  rw [mem_cap, not_lt]; have := posi_sound h; push_cast at this
  have e := excess p (R.getD v (0, 0, 0)); unfold ray; linarith

/-! ### Colourings as binary numbers -/

/-- The search: no set of ones hits the list, contains `ch` and avoids `dead`. -/
def fails (nb : List ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => false
  | t :: L, ch, dead => cond (ch.testBit t.1 || ch.testBit t.2.1 || ch.testBit t.2.2) (fails nb L ch dead)
      ((dead.testBit t.1 || fails nb L (ch ||| 1 <<< t.1) (dead ||| nb.getD t.1 0)) && ((dead.testBit t.2.1 || fails nb L (ch ||| 1 <<< t.2.1) (dead ||| nb.getD t.2.1 0)) &&
        (dead.testBit t.2.2 || fails nb L (ch ||| 1 <<< t.2.2) (dead ||| nb.getD t.2.2 0))))

theorem fails_sound {nb : List ℕ} {G : SimpleGraph (Fin n)} (hG : ∀ i j : Fin n, (nb.getD i 0).testBit j = true ↔ G.Adj i j) {c : Set (Fin n)} (hc : ∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (ch dead : ℕ), (∀ v : Fin n, dead.testBit v = true → v ∉ c) → (∀ t ∈ L, ∃ v ∈ base n t, v ∈ c) → fails nb L ch dead = true → False := by
  intro L
  induction L with
  | nil => intro _ _ _ _ h; simp [fails] at h
  | cons t L ih =>
    intro ch dead hd hL h
    have hL' : ∀ t ∈ L, ∃ v ∈ base n t, v ∈ c := fun s hs => hL s (List.mem_cons_of_mem _ hs)
    unfold fails at h
    cases hh : (ch.testBit t.1 || ch.testBit t.2.1 || ch.testBit t.2.2) with
    | true => rw [hh] at h; exact ih _ _ hd hL' h
    | false =>
      rw [hh] at h
      simp only [cond_false, Bool.and_eq_true] at h
      obtain ⟨v, hv, vc⟩ := hL t List.mem_cons_self
      have go : ∀ a : ℕ, v.1 = a → (dead.testBit a || fails nb L (ch ||| 1 <<< a) (dead ||| nb.getD a 0)) = true → False := by
        rintro a rfl k
        rcases Bool.or_eq_true _ _ ▸ k with k | k
        · exact hd v k vc
        · refine ih _ _ (fun w hw wc => ?_) hL' k
          rw [Nat.testBit_or, Bool.or_eq_true] at hw
          rcases hw with hw | hw
          · exact hd w hw wc
          · exact hc v vc w wc ((hG v w).1 hw)
      rcases (by simpa [base] using hv : v.1 = t.1 ∨ v.1 = t.2.1 ∨ v.1 = t.2.2) with q | q | q
      exacts [go _ q h.1, go _ q h.2.1, go _ q h.2.2]

def hitB (c : ℕ) (t : ℕ × ℕ × ℕ) : Bool := c.testBit t.1 || c.testBit t.2.1 || c.testBit t.2.2
/-- `c` contains no two orthogonal rays. -/
def indB (n : ℕ) (nb : List ℕ) (c : ℕ) : Bool := (List.range n).all fun i => !c.testBit i || (nb.getD i 0 &&& c == 0)

/-- **All tests of one system.** -/
structure Tests (n m k : ℕ) (R : List (ℤ × ℤ × ℤ)) (need spare : List (ℕ × ℕ × ℕ)) (nb del one : List ℕ) (p : Fin 3 → ℤ × ℤ × ℤ) (F : Fin 3 → ℕ × ℕ × ℕ) (gaps : Finset (Fin n)) : Prop where
  lines : ∀ i j : Fin n, i < j → d5 (R.getD i (0, 0, 0)) (R.getD j (0, 0, 0)) ^ 2 < d5 (R.getD i (0, 0, 0)) (R.getD i (0, 0, 0)) * d5 (R.getD j (0, 0, 0)) (R.getD j (0, 0, 0))
  nonzero : ∀ i : Fin n, 0 < d5 (R.getD i (0, 0, 0)) (R.getD i (0, 0, 0))
  adj : ∀ i j : Fin n, (nb.getD i 0).testBit j = true ↔ i ≠ j ∧ d5 (R.getD i (0, 0, 0)) (R.getD j (0, 0, 0)) = 0
  small : ∀ t ∈ need ++ spare, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n ∧ (nb.getD t.1 0).testBit t.2.1 = true ∧ (nb.getD t.1 0).testBit t.2.2 = true ∧ (nb.getD t.2.1 0).testBit t.2.2 = true
  every : ∀ i j : Fin n, i < j → (nb.getD i 0).testBit j = true → ∀ l : Fin n, j < l → (nb.getD i 0).testBit l = true → (nb.getD j 0).testBit l = true → ((i : ℕ), (j : ℕ), (l : ℕ)) ∈ need ++ spare
  nodup : (need ++ spare).Nodup
  len : need.length = k
  count : ((univ : Finset (Fin n × Fin n)).filter fun q => q.1 < q.2 ∧ (nb.getD q.1 0).testBit q.2 = true).card = m
  fail : fails nb need 0 0 = true
  dels : ∀ v : Fin n, (del.getD v 0).testBit v = false ∧ indB n nb (del.getD v 0) = true ∧ ∀ t ∈ need ++ spare, v.1 ≠ t.1 → v.1 ≠ t.2.1 → v.1 ≠ t.2.2 → hitB (del.getD v 0) t = true
  ones : ∀ i < k, indB n nb (one.getD i 0) = true ∧ ∀ t ∈ need ++ spare, t ≠ need.getD i (0, 0, 0) → hitB (one.getD i 0) t = true
  pole : ∀ i, d1 (p i) (p i) ≠ 0 ∧ ∀ j, i ≠ j → d1 (p i) (p j) = 0
  missed : ∀ i, F i ∈ need ∧ ∀ t ∈ need ++ spare, if t = F i then (out (p i) (R.getD t.1 (0, 0, 0)) = true ∧ out (p i) (R.getD t.2.1 (0, 0, 0)) = true ∧ out (p i) (R.getD t.2.2 (0, 0, 0)) = true) else
    (inn (p i) (R.getD t.1 (0, 0, 0)) = true ∨ inn (p i) (R.getD t.2.1 (0, 0, 0)) = true ∨ inn (p i) (R.getD t.2.2 (0, 0, 0)) = true)
  gap : ∀ v : Fin n, if v ∈ gaps then ∀ i, out (p i) (R.getD v (0, 0, 0)) = true else ∃ i, inn (p i) (R.getD v (0, 0, 0)) = true

section Generic
variable {m k : ℕ} {need spare : List (ℕ × ℕ × ℕ)} {nb del one : List ℕ} {p : Fin 3 → ℤ × ℤ × ℤ} {F : Fin 3 → ℕ × ℕ × ℕ} {gaps : Finset (Fin n)}

theorem mem_base {t : ℕ × ℕ × ℕ} {v : Fin n} : v ∈ base n t ↔ v.1 = t.1 ∨ v.1 = t.2.1 ∨ v.1 = t.2.2 := by simp [base]
theorem mem_list {L : List (ℕ × ℕ × ℕ)} {s : Finset (Fin n)} : s ∈ list n L ↔ ∃ t ∈ L, base n t = s := by simp [list]

theorem Tests.report (h : Tests n m k R need spare nb del one p F gaps) : Report n m k R need spare p F gaps := by
  classical
  have hG : ∀ i j : Fin n, (nb.getD i 0).testBit j = true ↔ (orthGraph (ray R : Fin n → E)).Adj i j := fun i j => by
    rw [h.adj, orthGraph_adj, ray, ray, inner5]; norm_cast
  have enum : ∀ t ∈ need ++ spare, ∃ a b c : Fin n, a < b ∧ b < c ∧ t = (a.1, b.1, c.1) ∧ base n t = {a, b, c} := fun t ht => by
    obtain ⟨h1, h2, h3, -⟩ := h.small t ht
    refine ⟨⟨t.1, by omega⟩, ⟨t.2.1, by omega⟩, ⟨t.2.2, h3⟩, h1, h2, rfl, ?_⟩
    ext v; simp [mem_base, Fin.ext_iff]
  have inj : ∀ t ∈ need ++ spare, ∀ s ∈ need ++ spare, base n t = base n s → t = s := fun t ht s hs e => by
    obtain ⟨a, b, c, ab, bc, rfl, e1⟩ := enum t ht; obtain ⟨a', b', c', ab', bc', rfl, e2⟩ := enum s hs
    rw [e1, e2] at e
    have x1 : a ∈ ({a', b', c'} : Finset (Fin n)) := e ▸ by simp
    have x2 : b ∈ ({a', b', c'} : Finset (Fin n)) := e ▸ by simp
    have x3 : c ∈ ({a', b', c'} : Finset (Fin n)) := e ▸ by simp
    simp only [mem_insert, mem_singleton] at x1 x2 x3
    have : a = a' ∧ b = b' ∧ c = c' := by
      rcases x1 with rfl | rfl | rfl <;> rcases x2 with rfl | rfl | rfl <;> rcases x3 with rfl | rfl | rfl <;> first | exact ⟨rfl, rfl, rfl⟩ | (exfalso; omega)
    rw [this.1, this.2.1, this.2.2]
  have cl : ∀ t ∈ need ++ spare, (orthGraph (ray R : Fin n → E)).IsNClique 3 (base n t) := fun t ht => by
    have s := h.small t ht
    obtain ⟨a, b, c, -, -, rfl, e⟩ := enum t ht
    rw [e, SimpleGraph.is3Clique_triple_iff]
    exact ⟨(hG a b).1 s.2.2.2.1, (hG a c).1 s.2.2.2.2.1, (hG b c).1 s.2.2.2.2.2⟩
  have all : ∀ t : Finset (Fin n), (orthGraph (ray R)).IsNClique 3 t ↔ t ∈ list n (need ++ spare) := fun t => by
    constructor
    · intro ht
      have srt : ∀ a b c : Fin n, a < b → b < c → (orthGraph (ray R)).IsNClique 3 {a, b, c} → ({a, b, c} : Finset (Fin n)) ∈ list n (need ++ spare) := fun a b c ab bc k => by
        rw [SimpleGraph.is3Clique_triple_iff] at k
        refine mem_list.2 ⟨_, h.every a b ab ((hG a b).2 k.1) c bc ((hG a c).2 k.2.1) ((hG b c).2 k.2.2), ?_⟩
        ext v; simp [mem_base, Fin.ext_iff]
      obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.1 ht.card_eq
      rcases lt_or_gt_of_ne ab with u | u <;> rcases lt_or_gt_of_ne ac with v | v <;> rcases lt_or_gt_of_ne bc with w | w
      · exact srt a b c u w ht
      · have e : ({a, b, c} : Finset (Fin n)) = {a, c, b} := by ext; simp; tauto
        rw [e] at ht ⊢; exact srt a c b v w ht
      · omega
      · have e : ({a, b, c} : Finset (Fin n)) = {c, a, b} := by ext; simp; tauto
        rw [e] at ht ⊢; exact srt c a b v u ht
      · have e : ({a, b, c} : Finset (Fin n)) = {b, a, c} := by ext; simp; tauto
        rw [e] at ht ⊢; exact srt b a c u v ht
      · omega
      · have e : ({a, b, c} : Finset (Fin n)) = {b, c, a} := by ext; simp; tauto
        rw [e] at ht ⊢; exact srt b c a w v ht
      · have e : ({a, b, c} : Finset (Fin n)) = {c, b, a} := by ext; simp; tauto
        rw [e] at ht ⊢; exact srt c b a w u ht
    · intro ht; obtain ⟨s, hs, rfl⟩ := mem_list.1 ht; exact cl s hs
  have ind : ∀ c : ℕ, indB n nb c = true → ∀ a b : Fin n, c.testBit a = true → c.testBit b = true → ¬(orthGraph (ray R)).Adj a b := fun c hc a b ha hb k => by
    have := List.all_eq_true.1 hc a.1 (List.mem_range.2 a.2)
    rw [ha, Bool.not_true, Bool.false_or, beq_iff_eq] at this
    have e : (nb.getD a 0 &&& c).testBit b = true := by rw [Nat.testBit_and, (hG a b).2 k, hb]; rfl
    rw [this, Nat.zero_testBit] at e; cases e
  have hit : ∀ (c : ℕ), ∀ t ∈ need ++ spare, hitB c t = true → ∃ a ∈ base n t, c.testBit a = true := fun c t ht k => by
    obtain ⟨a, b, d, -, -, rfl, e⟩ := enum t ht
    simp only [hitB, Bool.or_eq_true] at k
    rcases k with (k | k) | k
    exacts [⟨a, by simp [e], k⟩, ⟨b, by simp [e], k⟩, ⟨d, by simp [e], k⟩]
  have sub : list n need ⊆ list n (need ++ spare) := fun s hs => by obtain ⟨t, ht, e⟩ := mem_list.1 hs; exact mem_list.2 ⟨t, List.mem_append_left _ ht, e⟩
  have unc : ∀ L, list n need ⊆ L → GraphUncolourable (orthGraph (ray R : Fin n → E)) L := fun L hL c hc => by
    by_contra hn
    push Not at hn
    exact fails_sound hG hc need 0 0 (fun v hv => by simp at hv) (fun t ht => by
      obtain ⟨v, v1, v2⟩ := hn _ (hL (mem_list.2 ⟨t, ht, rfl⟩)); exact ⟨v, v1, v2⟩) h.fail
  have crd : ∀ L : List (ℕ × ℕ × ℕ), L.Nodup → (∀ t ∈ L, t ∈ need ++ spare) → (list n L).card = L.length := fun L h1 h2 => by
    rw [list, List.toFinset_card_of_nodup, List.length_map]
    exact List.Nodup.map_on (fun a ha b hb => inj a (h2 a ha) b (h2 b hb)) h1
  have rays : BowTies.IsRays (ray R : Fin n → E) := by
    have n0 : ∀ v : Fin n, (0 : ℝ) < d5 (R.getD v (0, 0, 0)) (R.getD v (0, 0, 0)) := fun v => by exact_mod_cast h.nonzero v
    refine ⟨fun v e => ?_, fun v w vw r e => ?_⟩
    · have := n0 v; rw [← inner5, show vec5 _ = (0 : E) from e, inner_zero_left] at this; exact lt_irrefl _ this
    · have a := inner5 (R.getD v (0, 0, 0)) (R.getD w (0, 0, 0)); have b := inner5 (R.getD w (0, 0, 0)) (R.getD w (0, 0, 0)); have c := inner5 (R.getD v (0, 0, 0)) (R.getD v (0, 0, 0))
      rw [show vec5 (R.getD w (0, 0, 0)) = r • vec5 (R.getD v (0, 0, 0)) from e] at a b
      simp only [real_inner_smul_left, real_inner_smul_right, c] at a b
      have l : (d5 (R.getD v (0, 0, 0)) (R.getD w (0, 0, 0)) : ℝ) ^ 2 < d5 (R.getD v (0, 0, 0)) (R.getD v (0, 0, 0)) * d5 (R.getD w (0, 0, 0)) (R.getD w (0, 0, 0)) := by
        rcases lt_or_gt_of_ne vw with q | q
        · exact_mod_cast h.lines v w q
        · have := h.lines w v q
          rw [mul_comm, show d5 (R.getD w (0, 0, 0)) (R.getD v (0, 0, 0)) = d5 (R.getD v (0, 0, 0)) (R.getD w (0, 0, 0)) by simp only [d5]; ring] at this
          exact_mod_cast this
      rw [← a, ← b] at l; nlinarith
  refine ⟨⟨rays, fun t ht => (all t).2 ht, unc _ sub⟩, all, ⟨by rw [crd _ h.nodup fun _ q => q, List.length_append], by rw [crd _ (List.nodup_append.1 h.nodup).1 fun _ q => List.mem_append_left _ q, h.len]⟩,
    ⟨_, h.count, fun i j => ?_⟩, fun v => ?_, fun L hL => ⟨fun hU => ?_, unc L⟩, ⟨fun i e => ?_, fun i j ij => ?_⟩, fun L hL hL' i => ?_, fun v => ?_⟩
  · rw [mem_filter, hG, orthGraph_adj]; exact ⟨fun q => ⟨q.2.1, q.2.2.2⟩, fun q => ⟨mem_univ _, q.1, ne_of_lt q.1, q.2⟩⟩
  · obtain ⟨h1, h2, h3⟩ := h.dels v
    refine ⟨{a | (del.getD v 0).testBit a = true}, by simp only [Set.mem_setOf_eq, h1]; decide, fun a ha b hb => ind _ h2 a b ha hb, fun t ht hv => ?_⟩
    obtain ⟨s, hs, rfl⟩ := mem_list.1 ht
    rw [mem_base] at hv; push Not at hv
    exact hit _ s hs (h3 s hs hv.1 hv.2.1 hv.2.2)
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_list.1 hs
    by_contra hn
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem ht
    obtain ⟨h1, h2⟩ := h.ones i (h.len ▸ hi)
    obtain ⟨b, hb, h3⟩ := hU {a | (one.getD i 0).testBit a = true} fun a ha b hb => ind _ h1 a b ha hb
    obtain ⟨u, hu, rfl⟩ := mem_list.1 (hL hb)
    have ne : u ≠ need.getD i (0, 0, 0) := by
      rw [List.getD_eq_getElem _ _ hi, e]; rintro rfl; exact hn hb
    obtain ⟨a, a1, a2⟩ := hit _ u hu (h2 u hu ne)
    exact h3 a a1 a2
  · have := inner1 (p i) (p i); rw [e, inner_zero_left] at this; exact (h.pole i).1 (by exact_mod_cast this.symm)
  · rw [inner1, (h.pole i).2 j ij, Int.cast_zero]
  · obtain ⟨f1, f2⟩ := h.missed i
    unfold Misses
    ext s
    rw [mem_singleton]
    simp only [failing, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨t, ht, rfl⟩ := mem_list.1 (hL h1)
      by_contra ne
      have := f2 t ht
      rw [if_neg fun q => ne (by rw [q])] at this
      obtain ⟨a, b, c, -, -, rfl, e⟩ := enum t ht
      rcases this with q | q | q
      exacts [h2 a (by simp [e]) (inn_cap q), h2 b (by simp [e]) (inn_cap q), h2 c (by simp [e]) (inn_cap q)]
    · rintro rfl
      have := f2 (F i) (List.mem_append_left _ f1)
      rw [if_pos rfl] at this
      refine ⟨hL' (mem_list.2 ⟨_, f1, rfl⟩), fun v hv => ?_⟩
      rcases mem_base.1 hv with q | q | q
      · rw [← q] at this; exact out_cap this.1
      · rw [← q] at this; exact out_cap this.2.1
      · rw [← q] at this; exact out_cap this.2.2
  · have := h.gap v
    split_ifs at this with q
    · exact ⟨fun _ i => out_cap (this i), fun _ => q⟩
    · obtain ⟨i, hi⟩ := this; exact ⟨fun k => absurd k q, fun k => absurd (inn_cap hi) (k i)⟩

end Generic

/-! ### The kernel -/

set_option maxRecDepth 100000 in
theorem tests33 : Tests 33 78 17 rows33 need33 spare33 nb33 del33 one33 poles ![(6, 18, 25), (6, 18, 25), (19, 25, 29)] {6, 25} := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
theorem tests44 : Tests 44 108 20 rows44 need44 spare44 nb44 del44 one44 poles ![(6, 35, 36), (6, 35, 36), (6, 35, 36)] {6, 35, 36} := by
  constructor <;> decide +kernel

/-- **085d, section 1.** -/
theorem two_systems : TwoSystems := ⟨tests33.report, tests44.report⟩

/-- So the theorem on three equal failures applies to the 44 rays: at least nine sides. -/
theorem nine_sides44 : 9 ≤ (sides (ray rows44 : Fin 44 → E) (list 44 need44) (base 44 (6, 35, 36))).card := by
  have h := two_systems.2
  have sub : list 44 need44 ⊆ list 44 (need44 ++ spare44) := fun s hs => by obtain ⟨t, ht, e⟩ := mem_list.1 hs; exact mem_list.2 ⟨t, List.mem_append_left _ ht, e⟩
  have m := h.misses _ sub subset_rfl
  exact (three_same _ _ _ (base 44 (6, 35, 36)) (fun i => vec1 (poles i)) ⟨h.setting.rays, fun t ht => h.setting.bases t (sub ht), (h.minimal _ sub).2 subset_rfl⟩ h.poles.1 h.poles.2
    fun i => by have := m i; fin_cases i <;> exact this).2.2.2

/-! ### Without "no colouring" -/

/-- One base. -/
def rows3 : List (ℤ × ℤ × ℤ) := [(1, 0, 0), (0, 1, 0), (0, 0, 1)]

/-- **"No colouring" is needed**: one base, three orthogonal poles that miss it, and no side at all. -/
theorem colouring_needed : ∃ p : Fin 3 → E, BowTies.IsRays (ray rows3 : Fin 3 → E) ∧ (∀ t ∈ ({univ} : Finset (Finset (Fin 3))), (orthGraph (ray rows3 : Fin 3 → E)).IsNClique 3 t) ∧ (∀ i, p i ≠ 0) ∧ (∀ i j, i ≠ j → ⟪p i, p j⟫_ℝ = 0) ∧
    (∀ i, Misses (ray rows3 : Fin 3 → E) {univ} (p i) univ) ∧ sides (ray rows3 : Fin 3 → E) {univ} (univ : Finset (Fin 3)) = ∅ := by
  classical
  let a : Fin 3 → ℤ × ℤ × ℤ := ![(1, 2, 2), (2, 1, -2), (2, -2, 1)]
  have o : ∀ i j : Fin 3, i ≠ j → ⟪(ray rows3 i : E), ray rows3 j⟫_ℝ = 0 := fun i j ij => by
    rw [ray, ray, inner5]; exact_mod_cast (by decide : ∀ i j : Fin 3, i ≠ j → d5 (rows3.getD i (0, 0, 0)) (rows3.getD j (0, 0, 0)) = 0) i j ij
  have z : ∀ i : Fin 3, (ray rows3 i : E) ≠ 0 := fun i e => by
    have := inner5 (rows3.getD i (0, 0, 0)) (rows3.getD i (0, 0, 0))
    rw [show vec5 (rows3.getD i (0, 0, 0)) = 0 from e, inner_zero_left] at this
    exact (by decide : ∀ i : Fin 3, d5 (rows3.getD i (0, 0, 0)) (rows3.getD i (0, 0, 0)) ≠ 0) i (by exact_mod_cast this.symm)
  refine ⟨fun i => vec1 (a i), ⟨z, fun v w vw r e => ?_⟩, fun t ht => ?_, fun i e => ?_, fun i j ij => ?_, fun i => ?_, ?_⟩
  · have k := o v w vw
    rw [e, real_inner_smul_right] at k
    rcases mul_eq_zero.1 k with k | k
    · subst k; exact z w (by rw [e, zero_smul])
    · exact z v (inner_self_eq_zero.1 k)
  · rw [mem_singleton.1 ht]; exact ⟨fun v _ w _ vw => ⟨vw, o v w vw⟩, by simp⟩
  · have := inner1 (a i) (a i); rw [show vec1 (a i) = 0 from e, inner_zero_left] at this
    exact (by decide : ∀ i, d1 (a i) (a i) ≠ 0) i (by exact_mod_cast this.symm)
  · rw [inner1]; exact_mod_cast (by decide : ∀ i j, i ≠ j → d1 (a i) (a j) = 0) i j ij
  · unfold Misses; ext t
    simp only [failing, mem_filter, mem_singleton]
    exact ⟨fun q => q.1, fun q => ⟨q, fun v _ => out_cap ((by decide : ∀ i v : Fin 3, out (a i) (rows3.getD v (0, 0, 0)) = true) i v)⟩⟩
  · rw [eq_empty_iff_forall_notMem]; intro t ht
    have := mem_away.1 (mem_sides.1 ht).1
    rw [mem_singleton] at this
    exact disjoint_left.1 this.2 (this.1 ▸ mem_univ 0) (mem_univ 0)

end CoincidentFailures
