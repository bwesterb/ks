import FiveUntouched.Core

/-!
# Completing a choice of roots (math-model 024c, "A conflict must give a short word", first part)

`v` gets 0.  Horizontal rays `S` and one slope (root) of every untouched base are selected.  Only bases at
the unselected horizontal rays `G l` still need a choice between two opposite slopes on the line of `a l`.
Projecting the selected slopes onto these lines forces choices; if no forced slope conflicts with a *root*,
there is a colouring.
-/

open Classical Ring

namespace FiveUntouched

theorem cs {x y : P2} : pd x y ^ 2 ≤ pd x x * pd y y := by
  simp only [pd]; nlinarith [sq_nonneg (x.1 * y.2 - x.2 * y.1)]

/-- Equality in Cauchy-Schwarz for two unit-size slopes. -/
theorem opp_of {x y : P2} (h : pd x y = -1) (hx : pd x x ≤ 1) (hy : pd y y ≤ 1) :
    pd x x = 1 ∧ pd y y = 1 ∧ y = -x := by
  have h1 := cs (x := x) (y := y)
  have nx := pd_self_nonneg x
  have ny := pd_self_nonneg y
  rw [h] at h1
  have a : pd x x = 1 := by nlinarith
  have b : pd y y = 1 := by nlinarith
  refine ⟨a, b, ?_⟩
  have e : pd (x + y) (x + y) = 0 := by
    rw [pd_add_left, pd_add_right, pd_add_right, pd_comm y x, a, b, h]; ring
  have : x + y = 0 := by by_contra hn; exact (pd_pos hn).ne' e
  exact (neg_eq_of_add_eq_zero_right this).symm

namespace Flat
variable {V : Type} (F : Flat V)

/-- `q` and `q'` are the two slopes of a base at the horizontal ray `h`. -/
structure Pair (h q q' : V) : Prop where
  zq : F.z q = 1
  zq' : F.z q' = 1
  hq : pd (F.p h) (F.p q) = 0
  hq' : pd (F.p h) (F.p q') = 0
  opp : pd (F.p q) (F.p q') = -1

variable {F}

theorem Pair.symm {h q q' : V} (k : F.Pair h q q') : F.Pair h q' q :=
  ⟨k.zq', k.zq, k.hq', k.hq, by rw [pd_comm]; exact k.opp⟩

/-- Two horizontal rays orthogonal to the same slope are equal. -/
theorem hor_eq {u w : V} (hu : F.z u = 0) (hw : F.z w = 0) {a : P2} (a0 : a ≠ 0) (h1 : pd (F.p u) a = 0)
    (h2 : pd (F.p w) a = 0) : u = w := by
  by_contra hne
  have e1 := orth_J a0 h1
  have e2 := orth_J a0 h2
  set s := pd (F.p u) (J a) / pd a a
  set t := pd (F.p w) (J a) / pd a a
  have s0 : s ≠ 0 := fun h => F.p_ne_of_hor hu (by rw [e1, h, zero_smul])
  refine F.dist u w hne (t * s⁻¹) ⟨?_, by rw [hu, hw, mul_zero]⟩
  rw [e1, e2, smul_smul, inv_mul_cancel_right₀ s0]

/-- The selection: active letters `on`, their lines `a`, the unselected horizontal rays `G`, the selected
horizontal rays `S`, the roots `R`. -/
structure Sel (F : Flat V) where
  on : Fin 4 → Prop
  a : Fin 4 → P2
  G : Fin 4 → V
  S : Set V
  R : Set V
  apos : ∀ l l', on l → on l' → 0 < pd (a l) (a l')
  zG : ∀ l, on l → F.z (G l) = 0
  Ga : ∀ l, on l → pd (F.p (G l)) (a l) = 0
  GS : ∀ l, on l → G l ∉ S
  zS : ∀ u ∈ S, F.z u = 0
  Sfree : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → pd (F.p u) (F.p w) ≠ 0
  Spair : ∀ u w, F.z u = 0 → F.z w = 0 → pd (F.p u) (F.p w) = 0 → u ∈ S ∨ w ∈ S
  Scover : ∀ u q q', F.z u = 0 → u ∉ S → F.Pair u q q' → ∃ l, on l ∧ u = G l
  zR : ∀ r ∈ R, F.z r = 1
  RS : ∀ r ∈ R, ∀ u ∈ S, pd (F.p r) (F.p u) ≠ 0
  Runt : ∀ t, F.Unt t → ∃ r ∈ R, r ∈ t

namespace Sel
variable (s : Sel F)

theorem a0 {l : Fin 4} (h : s.on l) : s.a l ≠ 0 := by
  intro e; have := s.apos l l h h; rw [e] at this; simp [pd] at this

/-- Slopes of a base at `G l` are on the line of `a l`. -/
theorem on_line {l : Fin 4} (h : s.on l) {q : V} (hq : pd (F.p (s.G l)) (F.p q) = 0) :
    ∃ t : ℝ, F.p q = t • s.a l := by
  have g0 := F.p_ne_of_hor (s.zG l h)
  have e1 := orth_J g0 (by rw [pd_comm]; exact hq)
  have e2 := orth_J g0 (by rw [pd_comm]; exact s.Ga l h)
  set k := pd (s.a l) (J (F.p (s.G l))) / pd (F.p (s.G l)) (F.p (s.G l))
  have k0 : k ≠ 0 := fun h' => s.a0 h (by rw [e2, h', zero_smul])
  refine ⟨pd (F.p q) (J (F.p (s.G l))) / pd (F.p (s.G l)) (F.p (s.G l)) * k⁻¹, ?_⟩
  rw [e2, smul_smul, inv_mul_cancel_right₀ k0, ← e1]

/-- `q` is the projection of `z` on the line of `l`. -/
def Proj (l : Fin 4) (z q : V) : Prop := pd (F.p z) (s.a l) = pd (F.p q) (s.a l)

/-- `z · q = -1` exactly if the other slope `q'` is the projection of `z`. -/
theorem proj_iff {l : Fin 4} (h : s.on l) {q q' z : V} (k : F.Pair (s.G l) q q') :
    pd (F.p z) (F.p q) = -1 ↔ s.Proj l z q' := by
  obtain ⟨t, ht⟩ := s.on_line h k.hq
  obtain ⟨t', ht'⟩ := s.on_line h k.hq'
  have o := k.opp
  rw [ht, ht', pd_smul_smul] at o
  have aa := s.apos l l h h
  have t0 : t ≠ 0 := by rintro rfl; simp at o
  unfold Proj
  rw [ht, ht', pd_smul_right, pd_smul_left]
  constructor
  · intro e
    apply mul_left_cancel₀ t0
    rw [e]; linarith
  · intro e; rw [e]; linarith

/-- For `x` on the line of `l`, products with `z` and with its projection agree. -/
theorem proj_mul {l : Fin 4} {z q : V} (k : s.Proj l z q) {x : P2} (hx : ∃ t : ℝ, x = t • s.a l) :
    pd (F.p z) x = pd (F.p q) x := by
  obtain ⟨t, rfl⟩ := hx
  rw [pd_smul_right, pd_smul_right, k]

/-- `z` leads to `q` in one step with letter `l`. -/
def Step (l : Fin 4) (z q : V) : Prop := s.on l ∧ (∃ q', F.Pair (s.G l) q q') ∧ s.Proj l z q

/-- Selected by force. -/
inductive Reach : V → Prop
  | root (r : V) : r ∈ s.R → Reach r
  | step (l : Fin 4) (z q : V) : Reach z → s.Step l z q → Reach q

variable {s}

theorem Reach.z1 {q : V} (h : s.Reach q) : F.z q = 1 := by
  cases h with
  | root r hr => exact s.zR _ hr
  | step l z q hz hs => obtain ⟨-, ⟨q', k⟩, -⟩ := hs; exact k.zq

theorem reach_free (hno : ∀ q, s.Reach q → ∀ b ∈ s.R, pd (F.p q) (F.p b) ≠ -1) {y : V} (hy : s.Reach y) :
    ∀ q, s.Reach q → pd (F.p q) (F.p y) ≠ -1 := by
  induction hy with
  | root r hr => exact fun q hq => hno q hq r hr
  | step l z y hz hs ih =>
    obtain ⟨hl, ⟨y', k⟩, hp⟩ := hs
    intro q hq e
    -- the other slope `y'` is the projection of `q`, and conflicts with `z`
    have h1 : s.Proj l q y' := (s.proj_iff hl k).1 e
    have h2 : s.Reach y' := Reach.step l q y' hq ⟨hl, ⟨y, k.symm⟩, h1⟩
    refine ih y' h2 ?_
    rw [pd_comm, s.proj_mul hp (s.on_line hl k.hq')]
    exact k.opp

/-- **Completion.**  If no forced slope conflicts with a root there is a colouring; so there is a conflict. -/
theorem conflict (s : Sel F) : ∃ q, s.Reach q ∧ ∃ b ∈ s.R, pd (F.p q) (F.p b) = -1 := by
  by_contra hcon
  have hno : ∀ q, s.Reach q → ∀ b ∈ s.R, pd (F.p q) (F.p b) ≠ -1 := fun q hq b hb e => hcon ⟨q, hq, b, hb, e⟩
  -- shorter slope of an unfilled pair
  let Short : V → Prop := fun q => ∃ l q', s.on l ∧ F.Pair (s.G l) q q' ∧ ¬s.Reach q ∧ ¬s.Reach q' ∧
    pd (F.p q) (F.p q) ≤ 1 ∧ (pd (F.p q) (F.p q) = 1 → 0 < pd (F.p q) (s.a l))
  let c : Set V := {q | q ∈ s.S ∨ s.Reach q ∨ Short q}
  have hzS : ∀ {q}, Short q → F.z q = 1 := fun ⟨l, q', _, k, _⟩ => k.zq
  -- a selected horizontal ray against a slope of a pair
  have hS : ∀ u ∈ s.S, ∀ l q q', s.on l → F.Pair (s.G l) q q' → pd (F.p u) (F.p q) ≠ 0 := by
    intro u hu l q q' hl k e
    have q0 : F.p q ≠ 0 := by intro h; have := k.opp; rw [h] at this; simp [pd] at this
    exact s.GS l hl (hor_eq (s.zS u hu) (s.zG l hl) q0 e k.hq ▸ hu)
  have hSl : ∀ u ∈ s.S, ∀ q, (s.Reach q ∨ Short q) → pd (F.p u) (F.p q) ≠ 0 := by
    rintro u hu q (h | ⟨l, q', hl, k, -⟩)
    · cases h with
      | root r hr => rw [pd_comm]; exact s.RS _ hr u hu
      | step l z q hz hs => obtain ⟨hl, ⟨q', k⟩, -⟩ := hs; exact hS u hu l q q' hl k
    · exact hS u hu l q q' hl k
  have hRS : ∀ z q, s.Reach z → Short q → pd (F.p z) (F.p q) ≠ -1 := by
    rintro z q hz ⟨l, q', hl, k, h1, h2, -⟩ e
    exact h2 (Reach.step l z q' hz ⟨hl, ⟨q, k.symm⟩, (s.proj_iff hl k).1 e⟩)
  have hSS : ∀ q y, Short q → Short y → pd (F.p q) (F.p y) ≠ -1 := by
    rintro q y ⟨l, q', hl, k, -, -, n1, t1⟩ ⟨l', y', hl', k', -, -, n2, t2⟩ e
    obtain ⟨a1, a2, a3⟩ := opp_of e n1 n2
    have p1 := t1 a1
    have p2 := t2 a2
    obtain ⟨α, hα⟩ := s.on_line hl k.hq
    obtain ⟨β, hβ⟩ := s.on_line hl' k'.hq
    have ap := s.apos l l' hl hl'
    have aa := s.apos l l hl hl
    have aa' := s.apos l' l' hl' hl'
    rw [hα, pd_smul_left] at p1
    rw [hβ, pd_smul_left] at p2
    rw [hα, hβ, pd_smul_smul] at e
    have : 0 < α := pos_of_mul_pos_left p1 aa.le
    have : 0 < β := pos_of_mul_pos_left p2 aa'.le
    have : 0 < α * β * pd (s.a l) (s.a l') := by positivity
    linarith
  have hc : ∀ u ∈ c, ∀ w ∈ c, u ≠ w → pd (F.p u) (F.p w) + F.z u * F.z w ≠ 0 := by
    rintro u (hu | hu) w (hw | hw) huw
    · rw [s.zS u hu, zero_mul, add_zero]; exact s.Sfree u hu w hw huw
    · rw [s.zS u hu, zero_mul, add_zero]; exact hSl u hu w hw
    · rw [s.zS w hw, mul_zero, add_zero, pd_comm]; exact hSl w hw u hu
    · have zu : F.z u = 1 := hu.elim Reach.z1 hzS
      have zw : F.z w = 1 := hw.elim Reach.z1 hzS
      rw [zu, zw]
      have : pd (F.p u) (F.p w) ≠ -1 := by
        rcases hu with hu | hu <;> rcases hw with hw | hw
        · exact reach_free hno hw u hu
        · exact hRS u w hu hw
        · rw [pd_comm]; exact hRS w u hw hu
        · exact hSS u w hu hw
      intro e; apply this; linarith
  obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := F.uncol c hc
  -- no horizontal ray in this base
  have key : ∀ u v w, F.Orth u v → F.Orth u w → F.Orth v w → u ∉ c → v ∉ c → w ∉ c → F.z u ≠ 0 := by
    intro u v w uv uw vw hu hv hw zu
    unfold Orth at uv uw vw
    rw [zu, zero_mul, add_zero] at uv uw
    have uS : u ∉ s.S := fun h => hu (Or.inl h)
    rcases F.z01 v with zv | zv
    · exact (s.Spair u v zu zv uv).elim uS fun h => hv (Or.inl h)
    rcases F.z01 w with zw | zw
    · exact (s.Spair u w zu zw uw).elim uS fun h => hw (Or.inl h)
    have k : F.Pair u v w := ⟨zv, zw, uv, uw, by rw [zv, zw] at vw; linarith⟩
    obtain ⟨l, hl, rfl⟩ := s.Scover u v w zu uS k
    have rv : ¬s.Reach v := fun h => hv (Or.inr (Or.inl h))
    have rw' : ¬s.Reach w := fun h => hw (Or.inr (Or.inl h))
    have sv : ¬(pd (F.p v) (F.p v) ≤ 1 ∧ (pd (F.p v) (F.p v) = 1 → 0 < pd (F.p v) (s.a l))) := fun h =>
      hv (Or.inr (Or.inr ⟨l, w, hl, k, rv, rw', h.1, h.2⟩))
    have sw : ¬(pd (F.p w) (F.p w) ≤ 1 ∧ (pd (F.p w) (F.p w) = 1 → 0 < pd (F.p w) (s.a l))) := fun h =>
      hw (Or.inr (Or.inr ⟨l, v, hl, k.symm, rw', rv, h.1, h.2⟩))
    obtain ⟨α, hα⟩ := s.on_line hl k.hq
    obtain ⟨β, hβ⟩ := s.on_line hl k.hq'
    have aa := s.apos l l hl hl
    have o := k.opp
    rw [hα, hβ, pd_smul_smul] at o
    rw [hα, pd_smul_smul, pd_smul_left] at sv
    rw [hβ, pd_smul_smul, pd_smul_left] at sw
    set A := pd (s.a l) (s.a l)
    have hprod : (α * α * A) * (β * β * A) = 1 := by
      have : (α * α * A) * (β * β * A) = (α * β * A) ^ 2 := by ring
      rw [this, o]; norm_num
    have nα : 0 ≤ α * α * A := mul_nonneg (mul_self_nonneg α) aa.le
    have nβ : 0 ≤ β * β * A := mul_nonneg (mul_self_nonneg β) aa.le
    have hαβ : α * β < 0 := by
      by_contra hh; push Not at hh
      have := mul_nonneg hh aa.le; linarith
    rcases lt_trichotomy (α * α * A) 1 with x | x | x
    · exact sv ⟨x.le, fun h => absurd h x.ne⟩
    · have y : β * β * A = 1 := by rw [x, one_mul] at hprod; exact hprod
      rcases mul_neg_iff.1 hαβ with ⟨i, j⟩ | ⟨i, j⟩
      · exact sv ⟨x.le, fun _ => mul_pos i aa⟩
      · exact sw ⟨y.le, fun _ => mul_pos j aa⟩
    · have y : β * β * A < 1 := by
        by_contra hh; push Not at hh
        nlinarith
      exact sw ⟨y.le, fun h => absurd h y.ne⟩
  have zu := (F.z01 u).resolve_left (key u v w h4 h5 h6 h7 h8 h9)
  have zv := (F.z01 v).resolve_left (key v u w (Orth.symm h4) h6 h5 h8 h7 h9)
  have zw := (F.z01 w).resolve_left (key w u v (Orth.symm h5) (Orth.symm h6) h4 h9 h7 h8)
  have b : F.Base u v w := ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨r, hr, hrt⟩ := s.Runt _ (b.unt zu zv zw)
  have hrc : r ∈ c := Or.inr (Or.inl (Reach.root r hr))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrt
  rcases hrt with rfl | rfl | rfl
  · exact h7 hrc
  · exact h8 hrc
  · exact h9 hrc

end Sel
end Flat
end FiveUntouched
