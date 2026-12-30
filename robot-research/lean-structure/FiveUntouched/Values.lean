import FiveUntouched.Chain

/-!
# The squared lengths along a chain (math-model 024c, formulas (1) and (2))
-/

open Classical Ring

namespace FiveUntouched

/-- `X` for a chain that starts with positive sign, `1/X` for one that starts with negative sign. -/
noncomputable def sg (σ : Bool) (X : ℝ) : ℝ := if σ then X else X⁻¹

/-- The equation and the costs of a word.  `X` is the squared length reached at the letter `a`; `f`: this is
the start; `z`: the last letter; `m l Y`: the number of free rays of the pair with value `Y` on the line `l`.
Every interior letter costs two free rays, one if it is next to an end by a step 02 or 20. -/
def Run (g : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → ℝ) (m : Fin 4 → ℝ → ℕ) (σ : Bool) (z : Fin 4) :
    ℝ → Fin 4 → Bool → List (Fin 4) → Prop
  | X, a, _, [] => a ≠ z ∧ X * D a z * g z = 1
  | X, a, f, l :: L => a ≠ l ∧
      (if (f = true ∧ Cheap a l) ∨ (L = [] ∧ Cheap l z) then 1 else 2) ≤ m l (sg σ (X * D a l)) ∧
      Run g D m σ z (X * D a l) l false L

namespace Flat
variable {V : Type} {F : Flat V}

namespace Sel
variable (s : Sel F)

/-- Squared cosine of the lines of two letters. -/
noncomputable def D (l l' : Fin 4) : ℝ := pd (s.a l) (s.a l') ^ 2 / (pd (s.a l) (s.a l) * pd (s.a l') (s.a l'))

/-- The squared length of the member with positive sign of the pair of `q`. -/
noncomputable def inv (l : Fin 4) (q : V) : ℝ :=
  if 0 < pd (F.p q) (s.a l) then pd (F.p q) (F.p q) else (pd (F.p q) (F.p q))⁻¹

variable [Fintype V]

/-- The free slopes on the line of `l`. -/
noncomputable def free (core : V → Prop) (l : Fin 4) : Finset V :=
  {q | ¬core q ∧ F.z q = 1 ∧ pd (F.p (s.G l)) (F.p q) = 0}

noncomputable def m (core : V → Prop) (l : Fin 4) (X : ℝ) : ℕ := ({q ∈ s.free core l | s.inv l q = X}).card

theorem sum_m (core : V → Prop) (l : Fin 4) (Z : Finset ℝ) : ∑ X ∈ Z, s.m core l X ≤ (s.free core l).card := by
  unfold m
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card (Finset.biUnion_subset.2 fun X _ => Finset.filter_subset _ _)
  · intro X _ Y _ hne
    rw [Function.onFun, Finset.disjoint_filter]
    exact fun q _ h1 h2 => hne (h1.symm.trans h2)

/-- Sign of a slope on the line of `l`. -/
def Sg (σ : Bool) (l : Fin 4) (q : V) : Prop := if σ then 0 < pd (F.p q) (s.a l) else pd (F.p q) (s.a l) < 0

variable {s} in
/-- One pair on the line of `l`: `q'` has the sign `σ` and squared length `Y`. -/
theorem pair_m {core : V → Prop} {l : Fin 4} (hl : s.on l) {q q' : V} (k : F.Pair (s.G l) q q') {σ : Bool}
    (hs : s.Sg σ l q') {Y : ℝ} (hY : pd (F.p q') (F.p q') = Y) :
    (¬core q ∧ ¬core q' → 2 ≤ s.m core l (sg σ Y)) ∧ (¬core q ∨ ¬core q' → 1 ≤ s.m core l (sg σ Y)) := by
  obtain ⟨t, ht⟩ := s.on_line hl k.hq
  obtain ⟨t', ht'⟩ := s.on_line hl k.hq'
  have aa := s.apos l l hl hl
  have o := k.opp
  rw [ht, ht', pd_smul_smul] at o
  have hqq : pd (F.p q) (F.p q) * pd (F.p q') (F.p q') = 1 := by
    rw [ht, ht', pd_smul_smul, pd_smul_smul]
    have : t * t * pd (s.a l) (s.a l) * (t' * t' * pd (s.a l) (s.a l)) = (t * t' * pd (s.a l) (s.a l)) ^ 2 := by ring
    rw [this, o]; norm_num
  have htt : t * t' < 0 := by
    by_contra hh; push Not at hh
    have := mul_nonneg hh aa.le; linarith
  have e1 : pd (F.p q) (s.a l) = t * pd (s.a l) (s.a l) := by rw [ht, pd_smul_left]
  have e2 : pd (F.p q') (s.a l) = t' * pd (s.a l) (s.a l) := by rw [ht', pd_smul_left]
  have hY' : pd (F.p q) (F.p q) = Y⁻¹ := by rw [← hY]; exact eq_inv_of_mul_eq_one_left hqq
  have i1 : s.inv l q' = sg σ Y := by
    unfold inv sg Sg at *
    cases σ
    · simp only [Bool.false_eq_true, ite_false] at hs ⊢; rw [ite_eq_right hs.not_gt, hY]
    · simp only [ite_true] at hs ⊢; rw [ite_eq_left hs, hY]
  have i2 : s.inv l q = sg σ Y := by
    unfold inv sg Sg at *
    rw [e2] at hs
    rw [e1, hY']
    cases σ
    · simp only [Bool.false_eq_true, ite_false] at hs ⊢
      have t'n : t' < 0 := by by_contra hh; push Not at hh; have := mul_nonneg hh aa.le; linarith
      rw [ite_eq_left (mul_pos (by by_contra hh; push Not at hh; nlinarith) aa)]
    · simp only [ite_true] at hs ⊢
      have t'n : 0 < t' := pos_of_mul_pos_left hs aa.le
      have tn : t < 0 := by by_contra hh; push Not at hh; have := mul_nonneg hh t'n.le; linarith
      rw [ite_eq_right (by have := mul_neg_of_neg_of_pos tn aa; exact this.not_gt), inv_inv]
  have ne : q ≠ q' := by
    rintro rfl
    have := k.opp; have := pd_self_nonneg (F.p q); linarith
  have mem : ∀ y, (y = q ∨ y = q') → ¬core y → y ∈ ({q ∈ s.free core l | s.inv l q = sg σ Y} : Finset V) := by
    intro y hy hc
    unfold free
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hy with rfl | rfl
    · exact ⟨⟨hc, k.zq, k.hq⟩, i2⟩
    · exact ⟨⟨hc, k.zq', k.hq'⟩, i1⟩
  constructor
  · rintro ⟨h1, h2⟩
    unfold m
    rw [← Finset.card_pair ne]
    refine Finset.card_le_card fun y hy => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    refine mem y hy ?_
    rcases hy with rfl | rfl <;> assumption
  · intro h
    refine Finset.card_pos.2 ?_
    rcases h with h | h
    · exact ⟨q, mem q (Or.inl rfl) h⟩
    · exact ⟨q', mem q' (Or.inr rfl) h⟩

theorem run_of_read {core : V → Prop} {lt : V → Fin 4} (h : s.Info core lt) {g : Fin 4 → ℝ}
    (hg : ∀ r ∈ s.R, pd (F.p r) (F.p r) = g (lt r)) {r : V} (hr : r ∈ s.R) {σ : Bool} :
    ∀ (L : List (Fin 4 × V)) (z : V) (a : Fin 4) (f : Bool) (X : ℝ), s.Good r L →
      s.Read core lt r a (f = true) L → s.on a → (∃ t : ℝ, F.p z = t • s.a a) → s.Sg σ a z →
      pd (F.p z) (F.p z) = X → pd (F.p (cur r L)) (F.p z) = -1 →
      Run g s.D (s.m core) σ (lt r) X a f (L.map Prod.fst) ∧ s.Sg (!σ) (lt r) r := by
  intro L
  induction L with
  | nil =>
    rintro z a f X - ha hon ⟨t, ht⟩ hs hX hc
    obtain ⟨u, hu⟩ := h.line r hr
    have hr' := h.on r hr
    have pa := s.apos a a hon hon
    have pb := s.apos _ _ hr' hr'
    have pab := s.apos _ _ hr' hon
    change pd (F.p r) (F.p z) = -1 at hc
    rw [hu, ht, pd_smul_smul] at hc
    refine ⟨⟨ha, ?_⟩, ?_⟩
    · rw [← hX, ← hg r hr, ht, hu, pd_smul_smul, pd_smul_smul, D, pd_comm (s.a a) (s.a (lt r))]
      have : t * t * pd (s.a a) (s.a a) * (pd (s.a (lt r)) (s.a a) ^ 2 / (pd (s.a a) (s.a a) * pd (s.a (lt r)) (s.a (lt r)))) *
          (u * u * pd (s.a (lt r)) (s.a (lt r))) = (u * t * pd (s.a (lt r)) (s.a a)) ^ 2 := by
        field_simp
      rw [this, hc]; norm_num
    · unfold Sg at hs ⊢
      rw [ht, pd_smul_left] at hs
      rw [hu, pd_smul_left]
      have hut : u * t < 0 := by
        by_contra hh; push Not at hh
        have := mul_nonneg hh pab.le; linarith
      cases σ
      · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true] at hs ⊢
        refine mul_pos ?_ pb
        by_contra hh; push Not at hh
        have : t < 0 := by by_contra h2; push Not at h2; have := mul_nonneg h2 pa.le; linarith
        nlinarith
      · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at hs ⊢
        refine mul_neg_of_neg_of_pos ?_ pb
        by_contra hh; push Not at hh
        have : 0 < t := pos_of_mul_pos_left hs pa.le
        nlinarith
  | cons x L ih =>
    obtain ⟨l, q⟩ := x
    rintro z a f X ⟨g1, hl, -, hp⟩ ⟨ha, ⟨q', k, hcost⟩, hread⟩ hon ⟨t, ht⟩ hs hX hc
    change pd (F.p q) (F.p z) = -1 at hc
    have pa := s.apos a a hon hon
    have pl := s.apos l l hl hl
    have pal := s.apos a l hon hl
    have hz : s.Proj l z q' := (s.proj_iff hl k).1 (by rw [pd_comm]; exact hc)
    obtain ⟨t', ht'⟩ := s.on_line hl k.hq'
    have ec : t * pd (s.a a) (s.a l) = t' * pd (s.a l) (s.a l) := by
      have := hz; unfold Proj at this; rwa [ht, ht', pd_smul_left, pd_smul_left] at this
    have hs' : s.Sg σ l q' := by
      unfold Sg at hs ⊢
      rw [ht, pd_smul_left] at hs
      rw [ht', pd_smul_left, ← ec]
      cases σ
      · simp only [Bool.false_eq_true, ite_false] at hs ⊢
        have : t < 0 := by by_contra h2; push Not at h2; have := mul_nonneg h2 pa.le; linarith
        exact mul_neg_of_neg_of_pos this pal
      · simp only [ite_true] at hs ⊢
        exact mul_pos (pos_of_mul_pos_left hs pa.le) pal
    have hY : pd (F.p q') (F.p q') = X * s.D a l := by
      rw [← hX, ht, ht', pd_smul_smul, pd_smul_smul, D]
      have e2 : t' = t * pd (s.a a) (s.a l) / pd (s.a l) (s.a l) := by rw [ec]; field_simp
      rw [e2]; field_simp
    have hc' : pd (F.p (cur r L)) (F.p q') = -1 := by
      rw [s.proj_mul hp (s.on_line hl k.hq')]; exact k.opp
    obtain ⟨h2, h3⟩ := ih q' l false _ g1 (by simpa using hread) hl (s.on_line hl k.hq') hs' hY hc'
    refine ⟨⟨ha, ?_, h2⟩, h3⟩
    obtain ⟨m2, m1⟩ := pair_m (core := core) hl k hs' hY
    have hnil : L.map Prod.fst = [] ↔ L = [] := List.map_eq_nil_iff
    rcases hcost with hh | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
    · refine le_trans ?_ (m2 hh); split_ifs <;> norm_num
    · rw [ite_eq_left (Or.inl ⟨h4, h5⟩)]; exact m1 (Or.inr h6)
    · rw [ite_eq_left (Or.inr ⟨hnil.2 h4, h5⟩)]; exact m1 (Or.inl h6)

/-- **A word for every choice of roots** (math-model 024c and 024d). -/
theorem exists_run {core : V → Prop} {lt : V → Fin 4} (h : s.Info core lt) {g : Fin 4 → ℝ}
    (hg : ∀ r ∈ s.R, pd (F.p r) (F.p r) = g (lt r)) :
    ∃ r ∈ s.R, ∃ b ∈ s.R, ∃ σ L, (∀ l ∈ L, s.on l ∧ ∃ q q', F.Pair (s.G l) q q') ∧ s.Sg σ (lt b) b ∧ s.Sg (!σ) (lt r) r ∧
      Run g s.D (s.m core) σ (lt r) (g (lt b)) (lt b) true L := by
  obtain ⟨r, L, b, hc, hread⟩ := s.exists_read h
  have hb := hc.hb
  have : ∃ σ, s.Sg σ (lt b) b := by
    obtain ⟨t, ht⟩ := h.line b hb
    have pb := s.apos _ _ (h.on b hb) (h.on b hb)
    unfold Sg
    rcases lt_trichotomy (pd (F.p b) (s.a (lt b))) 0 with x | x | x
    · exact ⟨false, by simpa using x⟩
    · exfalso
      rw [ht, pd_smul_left] at x
      have t0 : t = 0 := (mul_eq_zero.1 x).resolve_right pb.ne'
      have := hc.bad
      rw [ht, t0, zero_smul] at this
      simp [pd] at this
    · exact ⟨true, by simpa using x⟩
  obtain ⟨σ, hσ⟩ := this
  obtain ⟨h1, h2⟩ := s.run_of_read h hg hc.hr L b (lt b) true (g (lt b)) hc.good (by simpa using hread) (h.on b hb)
    (h.line b hb) hσ (hg b hb) hc.bad
  refine ⟨r, hc.hr, b, hb, σ, _, ?_, hσ, h2, h1⟩
  have hon : ∀ M, s.Good r M → ∀ l ∈ M.map Prod.fst, s.on l ∧ ∃ q q', F.Pair (s.G l) q q' := by
    intro M
    induction M with
    | nil => intro _ l hl; simp at hl
    | cons x M ih =>
      rintro ⟨g1, g2, ⟨q', k⟩, -⟩ l hl
      rw [List.map_cons, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact ⟨g2, _, _, k⟩
      · exact ih g1 l hl
  exact hon L hc.good

end Sel
end Flat
end FiveUntouched
