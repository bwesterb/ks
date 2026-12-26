import TriangleRules.Rules

/-! A small checker: refute a concrete graph with rule 1 or rule 2.  A certificate is a list
of triangles that allows no colouring (it need not contain all triangles) and one or two
vertices. -/

open scoped InnerProductSpace

namespace TriangleRules

/-- The graph on `0, …, n-1` with the listed edges. -/
def ofEdges (n : ℕ) (es : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.1, j.1) ∈ es ∨ (j.1, i.1) ∈ es)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph, or a graph with more orthogonal pairs, is that of distinct rays in ℝ³. -/
def Embeddable (n : ℕ) (es : List (ℕ × ℕ)) : Prop := ∃ x : Fin n → E, IsEmbedding (ofEdges n es) x

/-- Adjacency matrix as one number, bit `32 i + j`. -/
def mask : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e :: es => (2 ^ (32 * e.1 + e.2) ||| 2 ^ (32 * e.2 + e.1)) ||| mask es

def adj (M i j : ℕ) : Bool := M.testBit (32 * i + j)

/-- No choice of one vertex per triple, pairwise not joined, extends `one`. -/
def uncol (M : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → Bool
  | [], _ => false
  | (a, b, c) :: ts, one =>
    (one.any (adj M a) || uncol M ts (a :: one)) && (one.any (adj M b) || uncol M ts (b :: one)) &&
      (one.any (adj M c) || uncol M ts (c :: one))

/-- The edge list is proper and `ts` are triangles that allow no colouring. -/
def checkBase (n : ℕ) (es : List (ℕ × ℕ)) (M : ℕ) (ts : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (n ≤ 32) && es.all (fun e => decide (e.1 < e.2) && decide (e.2 < n)) &&
  ts.all (fun t => decide (t.1 < n) && decide (t.2.1 < n) && decide (t.2.2 < n) &&
    adj M t.1 t.2.1 && adj M t.1 t.2.2 && adj M t.2.1 t.2.2) && uncol M ts []

def off1 (M r : ℕ) (t : ℕ × ℕ × ℕ) : Bool := !adj M r t.1 && !adj M r t.2.1 && !adj M r t.2.2

def has (t : ℕ × ℕ × ℕ) (r : ℕ) : Bool :=
  decide (r = t.1) || decide (r = t.2.1) || decide (r = t.2.2)

/-- Rule 1 fails at `r`. -/
def check1 (n : ℕ) (es : List (ℕ × ℕ)) (ts : List (ℕ × ℕ × ℕ)) (r : ℕ) : Bool :=
  let M := mask es
  checkBase n es M ts && decide (r < n) && decide ((ts.filter (off1 M r)).length < 4)

/-- Rule 2 fails at the edge `r u`. -/
def check2 (n : ℕ) (es : List (ℕ × ℕ)) (ts : List (ℕ × ℕ × ℕ)) (r u : ℕ) : Bool :=
  let M := mask es
  checkBase n es M ts && decide (r < n) && decide (u < n) && adj M r u &&
    ts.all (fun t => !(has t r && has t u)) &&
    decide ((ts.filter fun t => off1 M r t && off1 M u t).length < 4)

theorem mask_sound {es : List (ℕ × ℕ)} {k : ℕ} (h : (mask es).testBit k = true) :
    ∃ e ∈ es, k = 32 * e.1 + e.2 ∨ k = 32 * e.2 + e.1 := by
  induction es with
  | nil => simp [mask] at h
  | cons e es ih =>
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · exact ⟨e, by simp, Or.inl h.symm⟩
    · exact ⟨e, by simp, Or.inr h.symm⟩
    · obtain ⟨e', he, h'⟩ := ih h
      exact ⟨e', by simp [he], h'⟩

theorem uncol_sound {M : ℕ} {c : ℕ → Prop} (hc : ∀ i j, c i → c j → adj M i j = false)
    (ts : List (ℕ × ℕ × ℕ)) (one : List ℕ) (h : uncol M ts one = true) (h1 : ∀ i ∈ one, c i) :
    ∃ t ∈ ts, ¬c t.1 ∧ ¬c t.2.1 ∧ ¬c t.2.2 := by
  induction ts generalizing one with
  | nil => simp [uncol] at h
  | cons t ts ih =>
    obtain ⟨a, b, d⟩ := t
    simp only [uncol, Bool.and_eq_true, Bool.or_eq_true] at h
    have step : ∀ v, c v → (one.any (adj M v) = true ∨ uncol M ts (v :: one) = true) →
        ∃ t ∈ (a, b, d) :: ts, ¬c t.1 ∧ ¬c t.2.1 ∧ ¬c t.2.2 := by
      intro v hv h
      rcases h with h | h
      · obtain ⟨i, hi, h⟩ := List.any_eq_true.1 h
        rw [hc v i hv (h1 i hi)] at h; simp at h
      · obtain ⟨t, ht, h⟩ := ih _ h (by simpa [hv] using h1)
        exact ⟨t, by simp [ht], h⟩
    by_cases ca : c a
    · exact step a ca h.1.1
    by_cases cb : c b
    · exact step b cb h.1.2
    by_cases cd : c d
    · exact step d cd h.2
    exact ⟨(a, b, d), by simp, ca, cb, cd⟩

/-- The set of vertices of a triple. -/
def tri (n : ℕ) (t : ℕ × ℕ × ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.1 = t.1 ∨ i.1 = t.2.1 ∨ i.1 = t.2.2

theorem mem_tri {n : ℕ} {t : ℕ × ℕ × ℕ} {i : Fin n} :
    i ∈ tri n t ↔ i.1 = t.1 ∨ i.1 = t.2.1 ∨ i.1 = t.2.2 := by simp [tri]

section
variable {n : ℕ} {es : List (ℕ × ℕ)} {ts : List (ℕ × ℕ × ℕ)}

theorem adj_sound (hn : n ≤ 32) (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) {i j : Fin n}
    (h : adj (mask es) i j = true) : (ofEdges n es).Adj i j := by
  obtain ⟨e, hm, h⟩ := mask_sound h
  obtain ⟨h1, h2⟩ := he e hm
  have := i.2
  have := j.2
  rcases h with h | h
  · have a : e.1 = i := by omega
    have b : e.2 = j := by omega
    refine ⟨fun hij => by rw [hij] at a; omega, Or.inl ?_⟩
    rw [← a, ← b]; exact hm
  · have a : e.2 = i := by omega
    have b : e.1 = j := by omega
    refine ⟨fun hij => by rw [hij] at a; omega, Or.inr ?_⟩
    rw [← a, ← b]; exact hm

theorem base_sound (h : checkBase n es (mask es) ts = true) {x : Fin n → E}
    (hx : IsEmbedding (ofEdges n es) x) :
    (n ≤ 32 ∧ ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) ∧ Realizes x (ts.toFinset.image (tri n)) ∧
      GraphUncolourable (ofEdges n es) (ts.toFinset.image (tri n)) := by
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hn, he⟩, ht⟩, hu⟩ := h
  refine ⟨⟨hn, he⟩, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht', rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, ab⟩, ac⟩, bc⟩ := ht t (by simpa using ht')
    have ab := adj_sound hn he (i := ⟨_, a⟩) (j := ⟨_, b⟩) ab
    have ac := adj_sound hn he (i := ⟨_, a⟩) (j := ⟨_, c⟩) ac
    have bc := adj_sound hn he (i := ⟨_, b⟩) (j := ⟨_, c⟩) bc
    have e : tri n t = {⟨_, a⟩, ⟨_, b⟩, ⟨_, c⟩} := by
      ext i; simp [mem_tri, Fin.ext_iff]
    refine ⟨Finset.card_eq_three.2 ⟨_, _, _, ab.1, ac.1, bc.1, e⟩, fun v _ => hx.ne_zero v, ?_⟩
    rw [e]
    intro v hv w hw hvw
    apply hx.orth
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      first | exact absurd rfl hvw | assumption | exact SimpleGraph.Adj.symm ‹_›
  · intro c hc
    obtain ⟨t, ht', h1, h2, h3⟩ := uncol_sound (c := fun i => ∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ c)
      (M := mask es) (by
        rintro i j ⟨hi, hi'⟩ ⟨hj, hj'⟩
        by_contra h
        exact hc _ hi' _ hj' (adj_sound hn he (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (by simpa using h)))
      ts [] hu (by simp)
    refine ⟨tri n t, Finset.mem_image.2 ⟨t, by simpa using ht', rfl⟩, fun v hv hvc => ?_⟩
    rcases mem_tri.1 hv with h | h | h
    · exact h1 (h ▸ ⟨v.2, hvc⟩)
    · exact h2 (h ▸ ⟨v.2, hvc⟩)
    · exact h3 (h ▸ ⟨v.2, hvc⟩)

theorem count_le {P : Finset (Fin n) → Prop} [DecidablePred P] {f : ℕ × ℕ × ℕ → Bool}
    (h : ∀ t ∈ ts, P (tri n t) → f t = true) :
    ((ts.toFinset.image (tri n)).filter P).card ≤ (ts.filter f).length := by
  refine le_trans (Finset.card_le_card (t := (ts.filter f).toFinset.image (tri n)) ?_)
    (Finset.card_image_le.trans (List.toFinset_card_le _))
  intro s hs
  obtain ⟨hs, hP⟩ := Finset.mem_filter.1 hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
  have ht : t ∈ ts := by simpa using ht
  exact Finset.mem_image.2 ⟨t, by simp [ht, h t ht hP], rfl⟩

theorem off1_of (hn : n ≤ 32) (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (ht : ∀ t ∈ ts, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n) (r : Fin n) {t : ℕ × ℕ × ℕ} (h : t ∈ ts)
    (hP : ∀ v ∈ tri n t, ¬(ofEdges n es).Adj r v) : off1 (mask es) r t = true := by
  obtain ⟨a, b, c⟩ := ht t h
  have key : ∀ v (hv : v < n), (⟨v, hv⟩ : Fin n) ∈ tri n t → adj (mask es) r v = false := by
    intro v hv hm
    by_contra h
    exact hP _ hm (adj_sound hn he (i := r) (j := ⟨v, hv⟩) (by simpa using h))
  simp [off1, key _ a (by simp [mem_tri]), key _ b (by simp [mem_tri]),
    key _ c (by simp [mem_tri])]

theorem tris_lt {M : ℕ} (h : checkBase n es M ts = true) :
    ∀ t ∈ ts, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n := by
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro t ht
  have := h.1.2 t ht
  tauto

theorem not_embeddable_of_check1 {r : ℕ} (h : check1 n es ts r = true) : ¬Embeddable n es := by
  classical
  rintro ⟨x, hx⟩
  simp only [check1, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb, hr⟩, hlt⟩ := h
  obtain ⟨⟨hn, he⟩, hT, hU⟩ := base_sound hb hx
  have h4 := rule1Listed _ (ofEdges n es) _ x hx hx.orth hT hU ⟨r, hr⟩
  have := count_le (ts := ts) (P := fun t => ∀ v ∈ t, ¬(ofEdges n es).Adj ⟨r, hr⟩ v)
    (fun t ht hP => off1_of hn he (tris_lt hb) ⟨r, hr⟩ ht hP)
  exact absurd (h4.trans (le_of_eq_of_le (by congr) this)) (not_le.2 hlt)

theorem not_embeddable_of_check2 {r u : ℕ} (h : check2 n es ts r u = true) :
    ¬Embeddable n es := by
  classical
  rintro ⟨x, hx⟩
  simp only [check2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hb, hr⟩, hu⟩, hru⟩, hno⟩, hlt⟩ := h
  obtain ⟨⟨hn, he⟩, hT, hU⟩ := base_sound hb hx
  have ha := adj_sound hn he (i := ⟨r, hr⟩) (j := ⟨u, hu⟩) hru
  have h4 := rule2Listed _ (ofEdges n es) _ x hx hx.orth hT hU ⟨r, hr⟩ ⟨u, hu⟩ ha.1
    (hx.orth _ _ ha) (by
      rintro ⟨s, hs, h1, h2⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
      have := hno t (by simpa using ht)
      rw [mem_tri] at h1 h2
      simp only [has, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at this
      tauto)
  have := count_le (ts := ts) (P := fun t => ∀ v ∈ t, ¬(ofEdges n es).Adj ⟨r, hr⟩ v ∧
      ¬(ofEdges n es).Adj ⟨u, hu⟩ v) (f := fun t => off1 (mask es) r t && off1 (mask es) u t)
    (fun t ht hP => by
      rw [Bool.and_eq_true]
      exact ⟨off1_of hn he (tris_lt hb) ⟨r, hr⟩ ht fun v hv => (hP v hv).1,
        off1_of hn he (tris_lt hb) ⟨u, hu⟩ ht fun v hv => (hP v hv).2⟩)
  exact absurd (h4.trans (le_of_eq_of_le (by congr) this)) (not_le.2 hlt)

end

/-! ### Controls: real rays with whole coordinates -/

def dotZ (p q : ℤ × ℤ × ℤ) : ℤ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

/-- The squared length of the cross product is not 0: the rays are nonzero and distinct. -/
def indepZ (p q : ℤ × ℤ × ℤ) : Bool := decide (dotZ p p * dotZ q q ≠ dotZ p q * dotZ p q)

def toE (p : ℤ × ℤ × ℤ) : E := !₂[(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)]

theorem inner_toE (p q : ℤ × ℤ × ℤ) : ⟪toE p, toE q⟫_ℝ = (dotZ p q : ℝ) := by
  rw [inner_eq]; simp [toE, dotZ]

theorem embeddable_of_rays {n : ℕ} {es : List (ℕ × ℕ)} {zs : List (ℤ × ℤ × ℤ)}
    (h : ((List.range n).all (fun i => decide (dotZ (zs.getD i (0, 0, 0)) (zs.getD i (0, 0, 0)) ≠ 0) &&
        (List.range n).all fun j => decide (i = j) ||
          indepZ (zs.getD i (0, 0, 0)) (zs.getD j (0, 0, 0))) &&
      es.all fun e => decide (dotZ (zs.getD e.1 (0, 0, 0)) (zs.getD e.2 (0, 0, 0)) = 0)) = true) :
    Embeddable n es := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.or_eq_true, indepZ] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i => toE (zs.getD i (0, 0, 0)), ?_, ?_, ?_⟩
  · intro v h0
    have := inner_toE (zs.getD v (0, 0, 0)) (zs.getD v (0, 0, 0))
    rw [h0, inner_zero_left] at this
    exact (h1 v v.2).1 (by exact_mod_cast this.symm)
  · intro v w hvw r hr
    rcases (h1 v v.2).2 w w.2 with h | h
    · exact hvw (Fin.ext h)
    · apply h
      have a := inner_toE (zs.getD v (0, 0, 0)) (zs.getD w (0, 0, 0))
      have b := inner_toE (zs.getD w (0, 0, 0)) (zs.getD w (0, 0, 0))
      have c := inner_toE (zs.getD v (0, 0, 0)) (zs.getD v (0, 0, 0))
      rw [hr, real_inner_smul_right] at a
      rw [hr, real_inner_smul_right, real_inner_smul_left] at b
      rw [c] at a b
      have : (dotZ (zs.getD v (0, 0, 0)) (zs.getD v (0, 0, 0)) : ℝ) *
          dotZ (zs.getD w (0, 0, 0)) (zs.getD w (0, 0, 0)) =
          dotZ (zs.getD v (0, 0, 0)) (zs.getD w (0, 0, 0)) *
          dotZ (zs.getD v (0, 0, 0)) (zs.getD w (0, 0, 0)) := by
        rw [← a, ← b]; ring
      exact_mod_cast this
  · intro v w ⟨_, h⟩
    rw [inner_toE]
    rcases h with h | h
    · have := h2 _ h
      exact_mod_cast this
    · have := h2 _ h
      have e : dotZ (zs.getD v (0, 0, 0)) (zs.getD w (0, 0, 0)) =
          dotZ (zs.getD w (0, 0, 0)) (zs.getD v (0, 0, 0)) := by unfold dotZ; ring
      rw [e]; exact_mod_cast this

end TriangleRules
