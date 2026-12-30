import Interval.Thales

/-!
# PHI for graphs

`New S c`: `c` is forced by two members of `S`.  `Bad S`: three members of `S` (repetition allowed)
fit.  A refutation by `s + 1` moves gives `s` new rays and then a bad set (`Later`).
-/

open scoped InnerProductSpace

namespace Interval

open TriangleRules

def New (S : Set E) (c : E) : Prop := ∃ p ∈ S, ∃ p' ∈ S, Thales c p p'

def Bad (S : Set E) : Prop :=
  ∃ p ∈ S, ∃ p' ∈ S, ∃ g ∈ S, Fit ⟪p, p'⟫_ℝ ⟪p, g⟫_ℝ ⟪p', g⟫_ℝ

/-- `s` new rays, then a bad set. -/
def Later : ℕ → Set E → Prop
  | 0, S => Bad S
  | s + 1, S => ∃ c, New S c ∧ Later s (insert c S)

def Units (S : Set E) : Prop := ∀ p ∈ S, ‖p‖ = 1

/-! ### Signs -/

/-- Every member of `S` is one of `S'` up to sign. -/
def Upto (S S' : Set E) : Prop := ∀ p ∈ S, p ∈ S' ∨ -p ∈ S'

theorem Upto.insert {S S' : Set E} (h : Upto S S') (c : E) : Upto (insert c S) (insert c S') := by
  rintro p (rfl | hp)
  · exact Or.inl (Or.inl rfl)
  · exact (h p hp).imp Or.inr Or.inr

theorem New.upto {S S' : Set E} (h : Upto S S') {c : E} (hc : New S c) : New S' c := by
  obtain ⟨p, hp, q, hq, n, e⟩ := hc
  rcases h p hp with h1 | h1 <;> rcases h q hq with h2 | h2 <;>
    exact ⟨_, h1, _, h2, n, by simpa using e⟩

theorem Bad.upto {S S' : Set E} (h : Upto S S') (hS : Bad S) : Bad S' := by
  obtain ⟨p, hp, q, hq, g, hg, e⟩ := hS
  unfold Fit at e
  rcases h p hp with h1 | h1 <;> rcases h q hq with h2 | h2 <;> rcases h g hg with h3 | h3 <;>
    exact ⟨_, h1, _, h2, _, h3, by simpa [Fit] using e⟩

theorem Later.upto {s : ℕ} : ∀ {S S' : Set E}, Upto S S' → Later s S → Later s S' := by
  induction s with
  | zero => exact fun h hS => Bad.upto h hS
  | succ s ih => exact fun h ⟨c, hc, hl⟩ => ⟨c, hc.upto h, ih (h.insert c) hl⟩

/-- Both parents are the same ray: nothing new. -/
theorem same {c p : E} (np : ‖p‖ = 1) (h : Thales c p p) : c = p ∨ c = -p := by
  have e := h.2
  rw [inner_self_one np] at e
  rcases mul_self_eq_one_iff.1 e with h1 | h1
  · exact Or.inl ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) h.1 np).1 h1)
  · right
    refine (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) h.1 (by rw [norm_neg, np])).1 ?_
    rw [inner_neg_right, h1, neg_neg]

theorem upto_same {S : Set E} {c p : E} (hp : p ∈ S) (h : c = p ∨ c = -p) :
    Upto (insert c S) S := by
  rintro q (rfl | hq)
  · rcases h with rfl | rfl
    · exact Or.inl hp
    · exact Or.inr (by simpa using hp)
  · exact Or.inl hq

theorem Later.up {s : ℕ} : ∀ {S : Set E}, Units S → Later s S → Later (s + 1) S := by
  induction s with
  | zero =>
    intro S hu h
    obtain ⟨p, hp, h'⟩ := id h
    have n := inner_self_one (hu p hp)
    exact ⟨p, ⟨p, hp, p, hp, hu p hp, by rw [n, mul_one]⟩,
      Bad.upto (fun q hq => Or.inl (Or.inr hq)) h⟩
  | succ s ih =>
    rintro S hu ⟨c, hc, hl⟩
    refine ⟨c, hc, ih ?_ hl⟩
    rintro q (rfl | hq)
    · obtain ⟨_, _, _, _, h⟩ := hc; exact h.1
    · exact hu q hq

theorem bad_of_orth {S : Set E} (hu : Units S) {p q : E} (hp : p ∈ S) (hq : q ∈ S)
    (h : ⟪p, q⟫_ℝ = 0) : Bad S :=
  ⟨p, hp, p, hp, q, hq, by rw [inner_self_one (hu p hp), h]; norm_num [Fit]⟩

/-! ### From graphs to rays -/

section
variable {V : Type*} {G : SimpleGraph V} {x : V → E} (hx : Orthogonal G x)
include hx

theorem units (S : Set V) : Units ((fun v => hat (x v)) '' S) := by
  rintro _ ⟨v, -, rfl⟩; exact hat_norm (hx.ne_zero v)

theorem thales_step {S : Set V} {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (ha : Zero G S a) (hb : Zero G S b) :
    ∃ o ∈ S, ∃ o' ∈ S, Thales (hat (x c)) (hat (x o)) (hat (x o')) := by
  obtain ⟨o, ho, h⟩ := ha
  obtain ⟨o', ho', h'⟩ := hb
  exact ⟨o, ho, o', ho', thales_of_base
    ⟨hat_norm (hx.ne_zero a), hat_norm (hx.ne_zero b), hat_norm (hx.ne_zero c),
      hat_orth (hx.orth _ _ ab), hat_orth (hx.orth _ _ ac), hat_orth (hx.orth _ _ bc)⟩
    (hat_orth (hx.orth _ _ h)) (hat_orth (hx.orth _ _ h'))⟩

theorem later_of_refuted {n : ℕ} {S : Set V} (h : Refuted G n S) :
    ∀ s, n = s + 1 → Later s ((fun v => hat (x v)) '' S) := by
  induction h with
  | @orth n S u w hu hw h =>
    rintro s -
    have b : Bad ((fun v => hat (x v)) '' S) :=
      bad_of_orth (units hx S) ⟨u, hu, rfl⟩ ⟨w, hw, rfl⟩ (hat_orth (hx.orth _ _ h))
    induction s with
    | zero => exact b
    | succ s ih => exact ih.up (units hx S)
  | @clash n S a b c ab ac bc ha hb hc =>
    rintro s -
    have b : Bad ((fun v => hat (x v)) '' S) := by
      obtain ⟨o, ho, o', ho', h⟩ := thales_step hx ab ac bc ha hb
      obtain ⟨g, hg, h'⟩ := hc
      exact ⟨_, ⟨o, ho, rfl⟩, _, ⟨o', ho', rfl⟩, _, ⟨g, hg, rfl⟩,
        fit_of_orth (hat_norm (hx.ne_zero _)) (hat_norm (hx.ne_zero _)) (hat_norm (hx.ne_zero _)) h
          (hat_orth (hx.orth _ _ h'))⟩
    induction s with
    | zero => exact b
    | succ s ih => exact ih.up (units hx S)
  | @move n S a b c ab ac bc ha hb h ih =>
    intro s hs
    obtain ⟨o, ho, o', ho', ht⟩ := thales_step hx ab ac bc ha hb
    obtain rfl : n = s := by omega
    cases n with
    | zero =>
      -- the move is the last one: two joined 1s
      cases h with
      | orth hu hw h =>
        have key : ∀ g ∈ S, G.Adj c g → Bad ((fun v => hat (x v)) '' S) := fun g hg h' =>
          ⟨_, ⟨o, ho, rfl⟩, _, ⟨o', ho', rfl⟩, _, ⟨g, hg, rfl⟩,
            fit_of_orth (hat_norm (hx.ne_zero _)) (hat_norm (hx.ne_zero _))
              (hat_norm (hx.ne_zero _)) ht (hat_orth (hx.orth _ _ h'))⟩
        rcases hu with rfl | hu <;> rcases hw with rfl | hw
        · exact absurd h (G.loopless.irrefl _)
        · exact key _ hw h
        · exact key _ hu h.symm
        · exact bad_of_orth (units hx S) ⟨_, hu, rfl⟩ ⟨_, hw, rfl⟩ (hat_orth (hx.orth _ _ h))
    | succ m =>
      refine ⟨hat (x c), ⟨_, ⟨o, ho, rfl⟩, _, ⟨o', ho', rfl⟩, ht⟩, ?_⟩
      have := ih m rfl
      rwa [Set.image_insert_eq] at this

end

/-! ### The three bounds for unit vectors -/

theorem Fit.swap {x y z : ℝ} (h : Fit x y z) : Fit x z y := by unfold Fit at *; linarith
theorem Fit.rot {x y z : ℝ} (h : Fit x y z) : Fit y z x := by unfold Fit at *; linarith

theorem Fit.one {x y : ℝ} (h : Fit 1 x y) (e : x = y) : x = 0 := by
  unfold Fit at h; subst e; nlinarith [sq_nonneg x]

/-- A bad set with one more ray: the new ray takes part once. -/
theorem Bad.of_insert {S : Set E} {c : E} (hu : Units S) (hc : ‖c‖ = 1) (h : Bad (insert c S)) :
    Bad S ∨ ∃ p ∈ S, ∃ p' ∈ S, Fit ⟪c, p⟫_ℝ ⟪c, p'⟫_ℝ ⟪p, p'⟫_ℝ := by
  have cc := inner_self_one hc
  have dbl : ∀ g ∈ S, Fit 1 ⟪c, g⟫_ℝ ⟪c, g⟫_ℝ →
      ∃ p ∈ S, ∃ p' ∈ S, Fit ⟪c, p⟫_ℝ ⟪c, p'⟫_ℝ ⟪p, p'⟫_ℝ := fun g hg hF =>
    ⟨g, hg, g, hg, by rw [hF.one rfl, inner_self_one (hu g hg)]; norm_num [Fit]⟩
  obtain ⟨p, hp, q, hq, g, hg, hF⟩ := h
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> rcases hg with hg | hg
  · rw [hp, hq, hg, cc] at hF; norm_num [Fit] at hF
  · rw [hp, hq, cc] at hF; exact Or.inr (dbl g hg hF)
  · rw [hp, hg, cc, real_inner_comm c q] at hF
    exact Or.inr (dbl q hq (by unfold Fit at *; linarith))
  · rw [hp] at hF; exact Or.inr ⟨q, hq, g, hg, hF⟩
  · rw [hq, hg, cc, real_inner_comm c p] at hF
    exact Or.inr (dbl p hp (by unfold Fit at *; linarith))
  · rw [hq, real_inner_comm c p] at hF
    exact Or.inr ⟨p, hp, g, hg, by unfold Fit at *; linarith⟩
  · rw [hg, real_inner_comm c p, real_inner_comm c q] at hF
    exact Or.inr ⟨p, hp, q, hq, hF.rot⟩
  · exact Or.inl ⟨p, hp, q, hq, g, hg, hF⟩

section
variable {v w : E} (nv : ‖v‖ = 1) (nw : ‖w‖ = 1)
include nv nw

theorem units2 : Units {v, w} := by rintro p (rfl | rfl) <;> assumption

theorem bound1 (h : Bad {v, w}) : ⟪v, w⟫_ℝ = 0 := by
  have e1 := inner_self_one nv
  have e2 := inner_self_one nw
  obtain ⟨p, hp, q, hq, g, hg, hF⟩ := h
  have k : ∀ t : ℝ, t ^ 2 + 2 * t * t ≤ 0 → t = 0 := fun t ht => by nlinarith [sq_nonneg t]
  have c := real_inner_comm v w
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hg with rfl | rfl <;>
    simp only [e1, e2, c, Fit] at hF <;> first | (exfalso; norm_num at hF; done) | exact k _ (by nlinarith)

/-- One new ray. -/
theorem bound2 (h : Later 1 {v, w}) : ⟪v, w⟫_ℝ ^ 2 ≤ 1 / 9 := by
  have z : ⟪v, w⟫_ℝ = 0 → ⟪v, w⟫_ℝ ^ 2 ≤ 1 / 9 := fun h => by rw [h]; norm_num
  have main : ∀ c, Thales c v w → Bad (insert c {v, w}) → ⟪v, w⟫_ℝ ^ 2 ≤ 1 / 9 := by
    intro c hc hb
    have pr : ⟪c, v⟫_ℝ = 0 ∨ ⟪c, w⟫_ℝ = 0 → ⟪v, w⟫_ℝ = 0 := by
      rw [← hc.2]; rintro (h | h) <;> simp [h]
    rcases hb.of_insert (units2 nv nw) hc.1 with hb | ⟨p, hp, q, hq, hF⟩
    · exact z (bound1 nv nw hb)
    · rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq] at hF
      · rw [inner_self_one nv] at hF; exact z (pr (Or.inl (hF.rot.rot.one rfl)))
      · exact two hc hF
      · refine two hc ?_
        rw [real_inner_comm v w] at hF
        unfold Fit at *; linarith
      · rw [inner_self_one nw] at hF; exact z (pr (Or.inr (hF.rot.rot.one rfl)))
  obtain ⟨c, ⟨p, hp, q, hq, ht⟩, hb⟩ := h
  have hb : Bad (insert c {v, w}) := hb
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact z (bound1 nv nw (hb.upto (upto_same (by simp) (same nv ht))))
  · exact main c ht hb
  · exact main c ht.symm hb
  · exact z (bound1 nv nw (hb.upto (upto_same (by simp) (same nw ht))))

/-- Two new rays, the first from `v` and `w`. -/
theorem bound3_aux {c d : E} (h5 : 1 / 5 < ⟪v, w⟫_ℝ ^ 2) (hc : Thales c v w)
    (hd : New (insert c {v, w}) d) (hb : Bad (insert d (insert c {v, w}))) : False := by
  have h0 := ne0 h5
  have vv := inner_self_one nv; have ww := inner_self_one nw; have cc := inner_self_one hc.1
  have nc := hc.1
  obtain ⟨cv, cw⟩ := thales_ne hc h0
  have uS : Units (insert c {v, w}) := by
    rintro p (rfl | hp)
    · exact nc
    · exact units2 nv nw p hp
  -- the configuration with one new ray is not bad
  have old : ¬Bad (insert c {v, w}) := fun h => by
    have := bound2 nv nw ⟨c, ⟨v, by simp, w, by simp, hc⟩, h⟩
    linarith
  -- `c` and its parents do not fit
  have nofit : ¬Fit ⟪v, w⟫_ℝ ⟪v, c⟫_ℝ ⟪w, c⟫_ℝ := fun h =>
    old ⟨v, by simp, w, by simp, c, by simp, h⟩
  -- the products with `c` are large too
  have big : ∀ {a b : ℝ}, a * b = ⟪v, w⟫_ℝ → b ^ 2 ≤ 1 → 1 / 5 < a ^ 2 := by
    intro a b e hb
    rw [← e, mul_pow] at h5
    nlinarith [sq_nonneg a]
  have bv : 1 / 5 < ⟪v, c⟫_ℝ ^ 2 := by
    rw [real_inner_comm]; exact big hc.2 (abs_le_one nc nw)
  have bw : 1 / 5 < ⟪w, c⟫_ℝ ^ 2 := by
    rw [real_inner_comm]; exact big (by rw [mul_comm]; exact hc.2) (abs_le_one nc nv)
  have nd : ‖d‖ = 1 := by obtain ⟨_, _, _, _, h⟩ := hd; exact h.1
  -- it is enough to exclude the six products and triples with `d`
  have fin : ⟪d, v⟫_ℝ ≠ 0 → ⟪d, w⟫_ℝ ≠ 0 → ⟪d, c⟫_ℝ ≠ 0 →
      ¬Fit ⟪d, v⟫_ℝ ⟪d, w⟫_ℝ ⟪v, w⟫_ℝ → ¬Fit ⟪d, c⟫_ℝ ⟪d, v⟫_ℝ ⟪c, v⟫_ℝ →
      ¬Fit ⟪d, c⟫_ℝ ⟪d, w⟫_ℝ ⟪c, w⟫_ℝ → False := by
    intro k1 k2 k3 k4 k5 k6
    rcases hb.of_insert uS nd with hb | ⟨p, hp, q, hq, hF⟩
    · exact old hb
    · have sw : ∀ {a b : E}, Fit ⟪d, a⟫_ℝ ⟪d, b⟫_ℝ ⟪a, b⟫_ℝ → Fit ⟪d, b⟫_ℝ ⟪d, a⟫_ℝ ⟪b, a⟫_ℝ := by
        intro a b h; rw [real_inner_comm a b]; unfold Fit at *; linarith
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · rw [cc] at hF; exact k3 (hF.rot.rot.one rfl)
      · exact k5 hF
      · exact k6 hF
      · exact k5 (sw hF)
      · rw [vv] at hF; exact k1 (hF.rot.rot.one rfl)
      · exact k4 hF
      · exact k6 (sw hF)
      · exact k4 (sw hF)
      · rw [ww] at hF; exact k2 (hF.rot.rot.one rfl)
  -- both rays from `v` and `w`
  have t1 : Thales d v w → False := fun h => by
    obtain ⟨dv, dw⟩ := thales_ne h h0
    refine fin dv dw (fun e => nofit (fit_of_orth nv nw nc h e)) (fun hF => ?_)
      (type1 nv nw h5 hc h) (type1 nw nv (by rw [real_inner_comm]; exact h5) hc.symm h.symm)
    have := two h hF
    linarith
  -- the second one from a first ray and `c`
  have t2 : ∀ {a b : E}, ‖a‖ = 1 → ‖b‖ = 1 → 1 / 5 < ⟪a, b⟫_ℝ ^ 2 → 1 / 5 < ⟪a, c⟫_ℝ ^ 2 →
      Thales c a b → Thales d a c → ¬Fit ⟪a, b⟫_ℝ ⟪a, c⟫_ℝ ⟪b, c⟫_ℝ →
      ⟪d, a⟫_ℝ ≠ 0 ∧ ⟪d, b⟫_ℝ ≠ 0 ∧ ⟪d, c⟫_ℝ ≠ 0 ∧ ¬Fit ⟪d, a⟫_ℝ ⟪d, b⟫_ℝ ⟪a, b⟫_ℝ ∧
      ¬Fit ⟪d, c⟫_ℝ ⟪d, a⟫_ℝ ⟪c, a⟫_ℝ ∧ ¬Fit ⟪d, c⟫_ℝ ⟪d, b⟫_ℝ ⟪c, b⟫_ℝ := by
    intro a b na nb h5 bac hc hd nof
    obtain ⟨da, dc⟩ := thales_ne hd (ne0 bac)
    refine ⟨da, fun e => nof ?_, dc, fun hF => ?_, fun hF => ?_, fun hF => ?_⟩
    · have := fit_of_orth na nc nb hd e
      rw [real_inner_comm b c] at this
      unfold Fit at *; linarith
    · apply type2 na nb h5 hc hd
      rw [real_inner_comm d b, real_inner_comm a b]
      unfold Fit at *; linarith
    · have := two hd (by rw [real_inner_comm c a]; unfold Fit at *; linarith)
      linarith
    · apply type2' na nb h5 hc hd
      rw [real_inner_comm d b, real_inner_comm c b]
      unfold Fit at *; linarith
  have t2v : Thales d v c → False := fun h => by
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := t2 nv nw h5 bv hc h nofit
    exact fin k1 k2 k3 k4 k5 k6
  have t2w : Thales d w c → False := fun h => by
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := t2 nw nv (by rw [real_inner_comm]; exact h5) bw hc.symm h
      (fun hF => nofit (by rw [real_inner_comm v w] at hF; unfold Fit at *; linarith))
    refine fin k2 k1 k3 (fun hF => k4 ?_) k6 k5
    rw [real_inner_comm v w]; unfold Fit at *; linarith
  have rep : ∀ p ∈ (insert c {v, w} : Set E), Thales d p p → False := fun p hp h =>
    old (hb.upto (upto_same hp (same (uS p hp) h)))
  obtain ⟨p, hp, q, hq, ht⟩ := hd
  have hp' := hp
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact rep _ hp' ht
  · exact t2v ht.symm
  · exact t2w ht.symm
  · exact t2v ht
  · exact rep _ hp' ht
  · exact t1 ht
  · exact t2w ht
  · exact t1 ht.symm
  · exact rep _ hp' ht

theorem bound3 (h : Later 2 {v, w}) : ⟪v, w⟫_ℝ ^ 2 ≤ 1 / 5 := by
  by_contra h5
  push Not at h5
  obtain ⟨c, ⟨p, hp, q, hq, ht⟩, hl⟩ := h
  have deg : Later 1 {v, w} → False := fun h => by have := bound2 nv nw h; linarith
  have hl : Later 1 (insert c {v, w}) := hl
  obtain ⟨d, hd, hb⟩ := id hl
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact deg (hl.upto (upto_same (by simp) (same nv ht)))
  · exact bound3_aux nv nw h5 ht hd hb
  · exact bound3_aux nv nw h5 ht.symm hd hb
  · exact deg (hl.upto (upto_same (by simp) (same nw ht)))

end

/-! ### The theorems -/

theorem phi1 : Phi1 := by
  intro V G x hx v w h
  have := later_of_refuted hx h 0 rfl
  rw [Set.image_pair] at this
  have h0 := bound1 (hat_norm (hx.ne_zero v)) (hat_norm (hx.ne_zero w)) this
  rw [← csq_eq_zero (hx.ne_zero v) (hx.ne_zero w), csq_hat, h0]; norm_num

theorem phi2 : Phi2 := by
  intro V G x hx v w h
  have := later_of_refuted hx h 1 rfl
  rw [Set.image_pair] at this
  rw [csq_hat]
  exact bound2 (hat_norm (hx.ne_zero v)) (hat_norm (hx.ne_zero w)) this

theorem phi3 : Phi3 := by
  intro V G x hx v w h
  have := later_of_refuted hx h 2 rfl
  rw [Set.image_pair] at this
  rw [csq_hat]
  exact bound3 (hat_norm (hx.ne_zero v)) (hat_norm (hx.ne_zero w)) this

end Interval
