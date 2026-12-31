import FourPairs.Poly

/-!
# Sets of right angles that cannot occur together, with certificates

The fourteen outer slots are written as numbers `4 i + j`: residue `i`, quadrant `j`.  Four slopes `M 0 = 0 < M 1 < M 2 < M 3`; the slot `4 i + j` is the ray
`(r d, 1)` with `r > 0` and `d` the vector `(1, M i)` turned by `j` right angles.  Two such rays `a`, `b` are at a right angle if and only if `poss a b` and
`r a * r b * wval M (wc a b) = 1`, where the weight `wval M (wc a b)` is `M k - M i` or `1 + M i * M k`.

A full triple gives `r a ^ 2 = w(b, c) / (w(a, b) w(a, c))`.  So a right angle between two full triples is an equation between products of weights, and so are two
right angles at the last pair.  With `M 1 = A`, `M 2 = A + B`, `M 3 = A + B + C` a certificate is a combination of such equations in which all coefficients are positive.
-/

namespace FourPairs

/-- Two slots that may be at a right angle: in the order of residues, one or two quadrants on; equal residues: two quadrants. -/
def possLt (a b : ℕ) : Bool :=
  let s := (b % 4 + 4 - a % 4) % 4
  if a / 4 = b / 4 then s == 2 else s == 1 || s == 2

def poss (a b : ℕ) : Bool := if a < b then possLt a b else possLt b a

/-- The name of a weight: `16` for `1 + M i M k`, and `4 i + k`. -/
def wcLt (a b : ℕ) : ℕ := (if (b % 4 + 4 - a % 4) % 4 = 2 then 16 else 0) + 4 * (a / 4) + b / 4

def wc (a b : ℕ) : ℕ := if a < b then wcLt a b else wcLt b a

/-- The value of a weight. -/
def wval (M : ℕ → ℝ) (w : ℕ) : ℝ := if 16 ≤ w then 1 + M (w / 4 % 4) * M (w % 4) else M (w % 4) - M (w / 4 % 4)

theorem wc_comm {a b : ℕ} (h : a ≠ b) : wc a b = wc b a := by
  unfold wc
  rcases lt_or_gt_of_ne h with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_gt]

/-! ### Weights as polynomials -/

def mp : ℕ → Poly
  | 0 => []
  | 1 => [((1, 0, 0), 1)]
  | 2 => [((1, 0, 0), 1), ((0, 1, 0), 1)]
  | _ => [((1, 0, 0), 1), ((0, 1, 0), 1), ((0, 0, 1), 1)]

def wpoly (w : ℕ) : Poly :=
  if 16 ≤ w then add [((0, 0, 0), 1)] (mul (mp (w / 4 % 4)) (mp (w % 4))) else add (mp (w % 4)) (neg (mp (w / 4 % 4)))

def prodPoly : List ℕ → Poly
  | [] => [((0, 0, 0), 1)]
  | w :: l => mul (wpoly w) (prodPoly l)

variable {M : ℕ → ℝ} {A B C : ℝ}

theorem ev_wpoly (h0 : M 0 = 0) (h1 : M 1 = A) (h2 : M 2 = A + B) (h3 : M 3 = A + B + C) (w : ℕ) : ev A B C (wpoly w) = wval M w := by
  have key : ∀ i < 4, ev A B C (mp i) = M i := by
    intro i hi
    interval_cases i <;> simp [mp, ev, mev, h0, h1, h2, h3] <;> ring
  have k1 := key (w / 4 % 4) (Nat.mod_lt _ (by norm_num))
  have k2 := key (w % 4) (Nat.mod_lt _ (by norm_num))
  unfold wpoly wval
  split_ifs
  · rw [ev_add, ev_mul, k1, k2]; simp [ev, mev]
  · rw [ev_add, ev_neg, k1, k2]; ring

theorem ev_prodPoly (h0 : M 0 = 0) (h1 : M 1 = A) (h2 : M 2 = A + B) (h3 : M 3 = A + B + C) (l : List ℕ) :
    ev A B C (prodPoly l) = (l.map (wval M)).prod := by
  induction l with
  | nil => simp [prodPoly, ev, mev]
  | cons w l ih => rw [prodPoly, ev_mul, ih, ev_wpoly h0 h1 h2 h3]; simp

/-- Common factors are left out. -/
def canc : List ℕ → List ℕ → List ℕ × List ℕ
  | [], D => ([], D)
  | n :: N, D => if n ∈ D then canc N (D.erase n) else (n :: (canc N D).1, (canc N D).2)

theorem canc_eq (f : ℕ → ℝ) : ∀ N D : List ℕ, (N.map f).prod * ((canc N D).2.map f).prod = (D.map f).prod * ((canc N D).1.map f).prod
  | [], D => by simp [canc]
  | n :: N, D => by
    rw [canc]
    split_ifs with h
    · have e : (D.map f).prod = f n * ((D.erase n).map f).prod := by
        rw [((List.perm_cons_erase h).map f).prod_eq, List.map_cons, List.prod_cons]
      rw [List.map_cons, List.prod_cons, e]
      linear_combination f n * canc_eq f N (D.erase n)
    · simp only [List.map_cons, List.prod_cons]
      linear_combination f n * canc_eq f N D

/-! ### Facts -/

/-- An equation between products of weights.
`full a u v b u' v'`: the right angle `a, b`, where `a, u, v` and `b, u', v'` are full triples.
`last p q s a u v s' a' u' v'`: `p, q` is the last pair, `a, u, v` and `a', u', v'` are full triples; `a` is at a right angle to `p` (`s = false`) or `q` (`s = true`), and
so is `a'`. -/
inductive Fact
  | full (a u v b u' v' : ℕ)
  | last (p q : ℕ) (s : Bool) (a u v : ℕ) (s' : Bool) (a' u' v' : ℕ)

/-- `r p ^ 2 D = N`. -/
def half (p q : ℕ) (s : Bool) (a u v : ℕ) : List ℕ × List ℕ :=
  if s then ([wc u v, wc q a, wc q a], [wc a u, wc a v, wc p q, wc p q]) else ([wc a u, wc a v], [wc u v, wc p a, wc p a])

def Fact.sides : Fact → List ℕ × List ℕ
  | .full a u v b u' v' => ([wc u v, wc u' v', wc a b, wc a b], [wc a u, wc a v, wc b u', wc b v'])
  | .last p q s a u v s' a' u' v' => ((half p q s a u v).1 ++ (half p q s' a' u' v').2, (half p q s' a' u' v').1 ++ (half p q s a u v).2)

/-- Two different slots of one context. -/
def known (L : List (List ℕ)) (a b : ℕ) : Bool := a != b && L.any fun t => t.contains a && t.contains b

def inE (es : List (ℕ × ℕ)) (a b : ℕ) : Bool := es.contains (a, b) || es.contains (b, a)

/-- All right angles in the fact are inside a context or in the list `es`. -/
def Fact.ok (L : List (List ℕ)) (es : List (ℕ × ℕ)) : Fact → Bool
  | .full a u v b u' v' => known L a u && known L a v && known L u v && known L b u' && known L b v' && known L u' v' && inE es a b
  | .last p q s a u v s' a' u' v' => known L p q && known L a u && known L a v && known L u v && known L a' u' && known L a' v' && known L u' v' &&
      inE es (if s then q else p) a && inE es (if s' then q else p) a'

/-- A set of right angles with a certificate that it cannot occur. -/
structure NG where
  es : List (ℕ × ℕ)
  cs : List (Fact × Poly)

def total : List (Fact × Poly) → Poly
  | [] => []
  | c :: l => add (mul c.2 (add (prodPoly (canc c.1.sides.1 c.1.sides.2).1) (neg (prodPoly (canc c.1.sides.1 c.1.sides.2).2)))) (total l)

def NG.ok (L : List (List ℕ)) (g : NG) : Bool := g.cs.all (fun c => c.1.ok L g.es) && allPos (total g.cs)

/-! ### Soundness -/

/-- What right angles mean for the numbers. -/
structure Weighted (M r : ℕ → ℝ) (H : ℕ → ℕ → Prop) : Prop where
  symm : ∀ a b, H a b → H b a
  ne : ∀ a b, H a b → a ≠ b
  pos : ∀ a, 0 < r a
  eq : ∀ a b, H a b → r a * r b * wval M (wc a b) = 1

variable {r : ℕ → ℝ} {H : ℕ → ℕ → Prop} {L : List (List ℕ)} {es : List (ℕ × ℕ)}

theorem Weighted.wpos (h : Weighted M r H) {a b : ℕ} (k : H a b) : 0 < wval M (wc a b) := by
  have h1 := h.eq a b k
  have h2 := mul_pos (h.pos a) (h.pos b)
  by_contra h3
  nlinarith [mul_nonneg h2.le (neg_nonneg.2 (not_lt.1 h3))]

theorem inE_of (h : Weighted M r H) (hes : ∀ e ∈ es, H e.1 e.2) {a b : ℕ} (k : inE es a b = true) : H a b := by
  simp only [inE, Bool.or_eq_true, List.contains_iff_mem] at k
  rcases k with k | k
  · exact hes _ k
  · exact h.symm _ _ (hes _ k)

/-- `r a ^ 2 w(a, u) w(a, v) = w(u, v)` for a full triple. -/
theorem sq_eq (h : Weighted M r H) {a u v : ℕ} (h1 : H a u) (h2 : H a v) (h3 : H u v) : r a ^ 2 * (wval M (wc a u) * wval M (wc a v)) = wval M (wc u v) := by
  have e1 := h.eq _ _ h1
  have e2 := h.eq _ _ h2
  have e3 := h.eq _ _ h3
  have p := mul_pos (h.pos u) (h.pos v)
  apply mul_left_cancel₀ p.ne'
  linear_combination r a * r v * wval M (wc a v) * e1 + e2 - e3

theorem half_eq (h : Weighted M r H) {p q a u v : ℕ} {s : Bool} (h0 : H p q) (h1 : H a u) (h2 : H a v) (h3 : H u v) (h4 : H (if s then q else p) a) :
    r p ^ 2 * ((half p q s a u v).2.map (wval M)).prod = ((half p q s a u v).1.map (wval M)).prod := by
  have e := sq_eq h h1 h2 h3
  have f := h.eq _ _ h4
  have g := h.eq _ _ h0
  cases s
  · simp only [half, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at f ⊢
    linear_combination (-r p ^ 2 * wval M (wc p a) ^ 2) * e + (wval M (wc a u) * wval M (wc a v)) * (r p * r a * wval M (wc p a) + 1) * f
  · simp only [half, ite_true, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at f ⊢
    have q0 := h.pos q
    have a0 := h.pos a
    apply mul_left_cancel₀ (show r q ^ 2 * r a ^ 2 ≠ 0 by positivity)
    linear_combination (r q ^ 2 * r p ^ 2 * wval M (wc p q) ^ 2) * e
      - wval M (wc u v) * (r q * r a * wval M (wc q a) + 1) * f + (r p * r q * wval M (wc p q) + 1) * wval M (wc u v) * g

theorem half_pos (h : Weighted M r H) {p q a u v : ℕ} {s : Bool} (h0 : H p q) (h1 : H a u) (h2 : H a v) (h3 : H u v) (h4 : H (if s then q else p) a) :
    (∀ w ∈ (half p q s a u v).1, 0 < wval M w) ∧ ∀ w ∈ (half p q s a u v).2, 0 < wval M w := by
  have := h.wpos h0; have := h.wpos h1; have := h.wpos h2; have := h.wpos h3; have h4 := h.wpos h4
  cases s
  · simp only [Bool.false_eq_true, ite_false] at h4
    simp [half, *]
  · simp only [ite_true] at h4
    simp [half, *]

/-- The equation of a fact, and all its weights are positive. -/
theorem Fact.sound (h : Weighted M r H) (hL : ∀ a b, known L a b = true → H a b) (hes : ∀ e ∈ es, H e.1 e.2) {c : Fact} (hc : c.ok L es = true) :
    (c.sides.1.map (wval M)).prod = (c.sides.2.map (wval M)).prod ∧ (∀ w ∈ c.sides.1, 0 < wval M w) ∧ ∀ w ∈ c.sides.2, 0 < wval M w := by
  cases c with
  | full a u v b u' v' =>
    simp only [Fact.ok, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := hc
    have k7 := inE_of h hes c7
    have k1 := hL _ _ c1; have k2 := hL _ _ c2; have k3 := hL _ _ c3; have k4 := hL _ _ c4; have k5 := hL _ _ c5; have k6 := hL _ _ c6
    have e1 := sq_eq h k1 k2 k3
    have e2 := sq_eq h k4 k5 k6
    have e3 := h.eq _ _ k7
    refine ⟨?_, ?_, ?_⟩
    · simp only [Fact.sides, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      rw [← e1, ← e2]
      linear_combination (wval M (wc a u) * wval M (wc a v) * wval M (wc b u') * wval M (wc b v')) * (r a * r b * wval M (wc a b) + 1) * e3
    · have := h.wpos k3; have := h.wpos k6; have := h.wpos k7
      simp [Fact.sides, *]
    · have := h.wpos k1; have := h.wpos k2; have := h.wpos k4; have := h.wpos k5
      simp [Fact.sides, *]
  | last p q s a u v s' a' u' v' =>
    simp only [Fact.ok, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := hc
    have k7 := inE_of h hes c7; have k8 := inE_of h hes c8
    have k0 := hL _ _ c0; have k1 := hL _ _ c1; have k2 := hL _ _ c2; have k3 := hL _ _ c3; have k4 := hL _ _ c4; have k5 := hL _ _ c5; have k6 := hL _ _ c6
    have e1 := half_eq h k0 k1 k2 k3 k7
    have e2 := half_eq h k0 k4 k5 k6 k8
    have p1 := half_pos h k0 k1 k2 k3 k7
    have p2 := half_pos h k0 k4 k5 k6 k8
    refine ⟨?_, ?_, ?_⟩
    · simp only [Fact.sides, List.map_append, List.prod_append]
      rw [← e1, ← e2]; ring
    · intro w hw
      rcases List.mem_append.1 hw with hw | hw
      exacts [p1.1 w hw, p2.2 w hw]
    · intro w hw
      rcases List.mem_append.1 hw with hw | hw
      exacts [p2.1 w hw, p1.2 w hw]

theorem canc_sound (f : ℕ → ℝ) {N D : List ℕ} (hN : ∀ w ∈ N, 0 < f w) (h : (N.map f).prod = (D.map f).prod) :
    ((canc N D).1.map f).prod = ((canc N D).2.map f).prod := by
  have k := canc_eq f N D
  have p : 0 < (N.map f).prod := List.prod_pos fun y hy => by obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy; exact hN w hw
  rw [← h] at k
  exact (mul_left_cancel₀ p.ne' k).symm

/-- **A set of right angles with a valid certificate does not occur.** -/
theorem NG.sound (h : Weighted M r H) (h0 : M 0 = 0) (h1 : M 0 < M 1) (h2 : M 1 < M 2) (h3 : M 2 < M 3) (hL : ∀ a b, known L a b = true → H a b) {g : NG}
    (hg : g.ok L = true) : ¬∀ e ∈ g.es, H e.1 e.2 := by
  intro hes
  simp only [NG.ok, Bool.and_eq_true, List.all_eq_true] at hg
  have z : ∀ l : List (Fact × Poly), (∀ c ∈ l, c.1.ok L g.es = true) → ev (M 1) (M 2 - M 1) (M 3 - M 2) (total l) = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons c l ih =>
      obtain ⟨e, p, -⟩ := Fact.sound h hL hes (hl c List.mem_cons_self)
      have k := canc_sound (wval M) p e
      rw [total, ev_add, ev_mul, ev_add, ev_neg, ev_prodPoly h0 rfl (by ring) (by ring), ev_prodPoly h0 rfl (by ring) (by ring), k,
        ih fun c hc => hl c (List.mem_cons_of_mem _ hc)]
      ring
  have := ev_pos (A := M 1) (B := M 2 - M 1) (C := M 3 - M 2) (by linarith) (by linarith) (by linarith) hg.2
  rw [z _ hg.1] at this
  exact lt_irrefl _ this

end FourPairs
