import FiveUntouched.Flat

/-!
# The sweep of a sector of 90 degrees (math-model 024d, first section)

A sector is half-open, so every nonzero direction lies in exactly one of its four quarter-turns and no
"generic" position is needed: with either choice of the closed side the sector holds exactly three of the
twelve slopes, so as many slopes point along `d` as along `J d`.
-/

open Classical Ring

namespace FiveUntouched

/-- A half-open sector of 90 degrees, by its properties. -/
structure Sector (Q : P2 → Prop) : Prop where
  scale : ∀ z (s : ℝ), 0 < s → Q z → Q (s • z)
  pos : ∀ z z', Q z → Q z' → 0 < pd z z'
  four : ∀ z, z ≠ 0 → Q z ∨ Q (J z) ∨ Q (-z) ∨ Q (-J z)

theorem pd_pos {z : P2} (h : z ≠ 0) : 0 < pd z z := by
  rcases (pd_self_nonneg z).lt_or_eq with h1 | h1
  · exact h1
  · refine absurd ?_ h
    simp only [pd] at h1
    ext
    · show z.1 = 0; nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    · show z.2 = 0; nlinarith [sq_nonneg z.1, sq_nonneg z.2]

theorem pd2' (z z' d : P2) :
    pd z z' * pd d d = pd z d * pd z' d + pd z (J d) * pd z' (J d) := by simp [pd, J]; ring

theorem pd_smul_left (t : ℝ) (x y : P2) : pd (t • x) y = t * pd x y := by simp [pd]; ring
theorem pd_smul_right (t : ℝ) (x y : P2) : pd x (t • y) = t * pd x y := by simp [pd]; ring
theorem pd_neg_left (x y : P2) : pd (-x) y = -pd x y := by simp [pd]; ring
theorem J_neg (x : P2) : J (-x) = -J x := by ext <;> simp [J]
theorem J_ne {x : P2} (h : x ≠ 0) : J x ≠ 0 := by
  intro e; have := pd_pos h; rw [← pd_J_J, e] at this; simp [pd] at this
theorem pd_J_right (x y : P2) : pd x (J y) = -pd (J x) y := by simp [pd, J]

/-- Orthogonal in the plane: parallel to the turned vector. -/
theorem orth_J {z h : P2} (h0 : h ≠ 0) (e : pd z h = 0) : z = (pd z (J h) / pd h h) • J h := by
  have hp := (pd_pos h0).ne'
  have e' : z.1 * h.1 + z.2 * h.2 = 0 := e
  ext
  · show z.1 = pd z (J h) / pd h h * -h.2
    rw [div_mul_eq_mul_div, eq_div_iff hp]; simp only [pd, J]; linear_combination h.1 * e'
  · show z.2 = pd z (J h) / pd h h * h.1
    rw [div_mul_eq_mul_div, eq_div_iff hp]; simp only [pd, J]; linear_combination h.2 * e'

/-- On the line of `d`. -/
theorem par_of_J {z d : P2} (d0 : d ≠ 0) (e : pd z (J d) = 0) : z = (pd z d / pd d d) • d := by
  have h := orth_J (J_ne d0) e
  rw [J_J, pd_neg_right, pd_J_J] at h
  refine h.trans ?_
  rw [smul_neg, ← neg_smul]
  congr 1
  ring

def HQ (d z : P2) : Prop := 0 < pd z d ∧ 0 ≤ pd z (J d)
def HQ' (d z : P2) : Prop := 0 ≤ pd z d ∧ 0 < pd z (J d)

theorem ne_or {z d : P2} (hz : z ≠ 0) (hd : d ≠ 0) : pd z d ≠ 0 ∨ pd z (J d) ≠ 0 := by
  by_contra hc
  push Not at hc
  have h1 := pd2' z z d
  rw [hc.1, hc.2] at h1
  have := mul_pos (pd_pos hz) (pd_pos hd)
  linarith

theorem sector_HQ {d : P2} (hd : d ≠ 0) : Sector (HQ d) := by
  refine ⟨fun z s hs h => ?_, fun z z' h h' => ?_, fun z hz => ?_⟩
  · unfold HQ; rw [pd_smul_left, pd_smul_left]; exact ⟨mul_pos hs h.1, mul_nonneg hs.le h.2⟩
  · have h1 := pd2' z z' d
    have h2 := pd_pos hd
    have h3 := mul_pos h.1 h'.1
    have h4 := mul_nonneg h.2 h'.2
    exact pos_of_mul_pos_left (by rw [h1]; linarith) h2.le
  · have h := ne_or hz hd
    have e1 : pd (J z) d = -pd z (J d) := by simp [pd, J]
    have e2 : pd (J z) (J d) = pd z d := pd_J_J z d
    unfold HQ
    simp only [pd_neg_left, e1, e2, Left.neg_pos_iff, neg_neg, Left.nonneg_neg_iff]
    rcases lt_trichotomy (pd z d) 0 with a | a | a <;> rcases lt_trichotomy (pd z (J d)) 0 with b | b | b
    all_goals first
      | exact Or.inl ⟨a, b.le⟩
      | exact Or.inl ⟨a, b.ge⟩
      | exact Or.inr (Or.inl ⟨b, a.le⟩)
      | exact Or.inr (Or.inl ⟨b, a.ge⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨a, b.le⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨b, a.le⟩))
      | (rcases h with h | h <;> contradiction)

theorem sector_HQ' {d : P2} (hd : d ≠ 0) : Sector (HQ' d) := by
  refine ⟨fun z s hs h => ?_, fun z z' h h' => ?_, fun z hz => ?_⟩
  · unfold HQ'; rw [pd_smul_left, pd_smul_left]; exact ⟨mul_nonneg hs.le h.1, mul_pos hs h.2⟩
  · have h1 := pd2' z z' d
    have h2 := pd_pos hd
    have h3 := mul_nonneg h.1 h'.1
    have h4 := mul_pos h.2 h'.2
    exact pos_of_mul_pos_left (by rw [h1]; linarith) h2.le
  · have h := ne_or hz hd
    have e1 : pd (J z) d = -pd z (J d) := by simp [pd, J]
    have e2 : pd (J z) (J d) = pd z d := pd_J_J z d
    unfold HQ'
    simp only [pd_neg_left, e1, e2, Left.neg_pos_iff, neg_neg, Left.nonneg_neg_iff]
    rcases lt_trichotomy (pd z d) 0 with a | a | a <;> rcases lt_trichotomy (pd z (J d)) 0 with b | b | b
    all_goals first
      | exact Or.inl ⟨a.le, b⟩
      | exact Or.inl ⟨a.ge, b⟩
      | exact Or.inr (Or.inl ⟨b.le, a⟩)
      | exact Or.inr (Or.inl ⟨b.ge, a⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨a.le, b⟩))
      | exact Or.inr (Or.inr (Or.inl ⟨a.ge, b⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨b.le, a⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨b.ge, a⟩))
      | (rcases h with h | h <;> contradiction)

/-- A turned sector. -/
theorem Sector.turn {Q : P2 → Prop} (h : Sector Q) : Sector fun z => Q (J z) := by
  refine ⟨fun z s hs hz => ?_, fun z z' hz hz' => ?_, fun z hz => ?_⟩
  · show Q (J (s • z)); rw [J_smul]; exact h.scale _ s hs hz
  · have := h.pos _ _ hz hz'; rwa [pd_J_J] at this
  · have := h.four z hz
    simp only [J_J, J_neg, neg_neg]
    tauto

/-- Exactly one of the four turned sectors holds a nonzero `z`. -/
theorem Sector.count {Q : P2 → Prop} (h : Sector Q) {z : P2} (hz : z ≠ 0) :
    (if Q z then 1 else 0) + (if Q (J z) then 1 else 0) + (if Q (-z) then 1 else 0) +
      (if Q (-J z) then 1 else 0) = 1 := by
  have a : ¬(Q z ∧ Q (J z)) := fun k => by have := h.pos _ _ k.1 k.2; rw [pd_J_self] at this; exact this.false
  have b : ¬(Q z ∧ Q (-z)) := fun k => by
    have := h.pos _ _ k.1 k.2; rw [pd_neg_right] at this; linarith [pd_pos hz]
  have c : ¬(Q z ∧ Q (-J z)) := fun k => by
    have := h.pos _ _ k.1 k.2; rw [pd_neg_right, pd_J_self] at this; simp at this
  have d : ¬(Q (J z) ∧ Q (-z)) := fun k => by
    have := h.pos _ _ k.1 k.2; rw [pd_neg_right, pd_self_J] at this; simp at this
  have e : ¬(Q (J z) ∧ Q (-J z)) := fun k => by
    have := h.pos _ _ k.1 k.2; rw [pd_neg_right, pd_J_J] at this; linarith [pd_pos hz]
  have f : ¬(Q (-z) ∧ Q (-J z)) := fun k => by
    have := h.pos _ _ k.1 k.2
    rw [pd_neg_right, pd_neg_left, pd_J_self] at this; simp at this
  have g := h.four z hz
  by_cases h1 : Q z <;> by_cases h2 : Q (J z) <;> by_cases h3 : Q (-z) <;> by_cases h4 : Q (-J z) <;>
    simp_all

namespace Flat
variable {V : Type} (F : Flat V)

/-- At a right angle. -/
def Orth (u w : V) : Prop := pd (F.p u) (F.p w) + F.z u * F.z w = 0

theorem Orth.symm {F : Flat V} {u w : V} (h : F.Orth u w) : F.Orth w u := by
  unfold Orth at *; rw [pd_comm, mul_comm]; exact h

/-- A base: three different rays, pairwise at right angles. -/
structure Base (u v w : V) : Prop where
  uv : u ≠ v
  uw : u ≠ w
  vw : v ≠ w
  ouv : F.Orth u v
  ouw : F.Orth u w
  ovw : F.Orth v w

theorem p_ne_of_hor {u : V} (h : F.z u = 0) : F.p u ≠ 0 := fun e => F.ne0 u ⟨e, h⟩

theorem p_ne {u : V} (h : u ≠ F.o) : F.p u ≠ 0 := by
  intro e
  rcases F.z01 u with h1 | h1
  · exact F.ne0 u ⟨e, h1⟩
  · exact F.dist F.o u h.symm 1 ⟨by rw [e, F.po, smul_zero], by rw [h1, F.zo, one_mul]⟩

/-- Rays with a slope and the same slope are the same. -/
theorem eq_of_p {u w : V} (hu : F.z u = 1) (hw : F.z w = 1) (h : F.p u = F.p w) : u = w := by
  by_contra hne
  exact F.dist u w hne 1 ⟨by rw [one_smul, h], by rw [hu, hw, one_mul]⟩

/-- Every sector misses an untouched base. -/
theorem miss {Q : P2 → Prop} (hQ : Sector Q) : ∃ u v w, F.Base u v w ∧ F.z u = 1 ∧ F.z v = 1 ∧ F.z w = 1 ∧
    ¬Q (F.p u) ∧ ¬Q (F.p v) ∧ ¬Q (F.p w) := by
  let c : Set V := {u | (F.z u = 1 ∧ Q (F.p u)) ∨ (F.z u = 0 ∧ (Q (F.p u) ∨ Q (-F.p u)))}
  have hc : ∀ u ∈ c, ∀ w ∈ c, u ≠ w → pd (F.p u) (F.p w) + F.z u * F.z w ≠ 0 := by
    rintro u (⟨h1, h2⟩ | ⟨h1, h2⟩) w (⟨h3, h4⟩ | ⟨h3, h4⟩) -
    · have := hQ.pos _ _ h2 h4; rw [h1, h3]; linarith
    · rcases h4 with h4 | h4 <;> have := hQ.pos _ _ h2 h4 <;> rw [h1, h3] <;>
        (try rw [pd_neg_right] at this) <;> intro e <;> linarith
    · rcases h2 with h2 | h2 <;> have := hQ.pos _ _ h2 h4 <;> rw [h1, h3] <;>
        (try rw [pd_neg_left] at this) <;> intro e <;> linarith
    · rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4 <;> have := hQ.pos _ _ h2 h4 <;> rw [h1, h3] <;>
        (try simp only [pd_neg_left, pd_neg_right] at this) <;> intro e <;> linarith
  obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := F.uncol c hc
  -- no horizontal ray
  have key : ∀ u v w, F.Orth u v → F.Orth u w → F.Orth v w → u ∉ c → v ∉ c → w ∉ c → F.z u ≠ 0 := by
    intro u v w uv uw vw hu hv hw zu
    have pu := F.p_ne_of_hor zu
    have hu' : ¬Q (F.p u) ∧ ¬Q (-F.p u) := by
      constructor <;> intro e <;> exact hu (Or.inr ⟨zu, by tauto⟩)
    have hf : Q (J (F.p u)) ∨ Q (-J (F.p u)) := by have := hQ.four _ pu; tauto
    have ev : pd (F.p v) (F.p u) = 0 := by have := uv.symm; unfold Orth at this; rwa [zu, mul_zero, add_zero] at this
    have ew : pd (F.p w) (F.p u) = 0 := by have := uw.symm; unfold Orth at this; rwa [zu, mul_zero, add_zero] at this
    obtain ⟨s, hs⟩ : ∃ s : ℝ, F.p v = s • J (F.p u) := ⟨_, orth_J pu ev⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, F.p w = t • J (F.p u) := ⟨_, orth_J pu ew⟩
    -- a horizontal ray on the line `J (p u)` is selected
    have hor : ∀ (v : V) (s : ℝ), F.p v = s • J (F.p u) → F.z v = 0 → v ∈ c := by
      intro v s hs zv
      refine Or.inr ⟨zv, ?_⟩
      have s0 : s ≠ 0 := by rintro rfl; exact F.p_ne_of_hor zv (by rw [hs, zero_smul])
      rw [hs]
      rcases lt_or_gt_of_ne s0 with s0 | s0
      · rw [show -(s • J (F.p u)) = (-s) • J (F.p u) by module,
          show s • J (F.p u) = (-s) • -J (F.p u) by module]
        rcases hf with hf | hf
        · exact Or.inr (hQ.scale _ _ (by linarith) hf)
        · exact Or.inl (hQ.scale _ _ (by linarith) hf)
      · rw [show -(s • J (F.p u)) = s • -J (F.p u) by module]
        rcases hf with hf | hf
        · exact Or.inl (hQ.scale _ _ s0 hf)
        · exact Or.inr (hQ.scale _ _ s0 hf)
    rcases F.z01 v with zv | zv
    · exact hv (hor v s hs zv)
    rcases F.z01 w with zw | zw
    · exact hw (hor w t ht zw)
    have hst : s * t * pd (F.p u) (F.p u) = -1 := by
      have := vw; unfold Orth at this
      rw [hs, ht, pd_smul_smul, pd_J_J, zv, zw] at this; linarith
    have hneg : s * t < 0 := by
      by_contra hh; push Not at hh
      have := mul_nonneg hh (pd_pos pu).le; linarith
    have sel : ∀ (v : V) (s : ℝ), F.p v = s • J (F.p u) → F.z v = 1 → v ∉ c → ¬(0 < s ∧ Q (J (F.p u))) ∧ ¬(s < 0 ∧ Q (-J (F.p u))) := by
      intro v s hs zv hv
      constructor
      · rintro ⟨a, b⟩; exact hv (Or.inl ⟨zv, by rw [hs]; exact hQ.scale _ _ a b⟩)
      · rintro ⟨a, b⟩
        exact hv (Or.inl ⟨zv, by rw [hs, show s • J (F.p u) = (-s) • -J (F.p u) by module]; exact hQ.scale _ _ (by linarith) b⟩)
    have a := sel v s hs zv hv
    have b := sel w t ht zw hw
    rcases mul_neg_iff.1 hneg with ⟨x, y⟩ | ⟨x, y⟩ <;> tauto
  have zu := (F.z01 u).resolve_left (key u v w h4 h5 h6 h7 h8 h9)
  have zv := (F.z01 v).resolve_left (key v u w (Orth.symm h4) h6 h5 h8 h7 h9)
  have zw := (F.z01 w).resolve_left (key w u v (Orth.symm h5) (Orth.symm h6) h4 h9 h7 h8)
  exact ⟨u, v, w, ⟨h1, h2, h3, h4, h5, h6⟩, zu, zv, zw, fun e => h7 (Or.inl ⟨zu, e⟩), fun e => h8 (Or.inl ⟨zv, e⟩),
    fun e => h9 (Or.inl ⟨zw, e⟩)⟩

end Flat
end FiveUntouched
