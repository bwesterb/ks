import SignField.OneLabel

/-! # If no label is zero (math-model 049l, section 4) -/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField

namespace SignField

variable {V : Type} {x : V → E} {S : Set V} {K L : Subfield ℝ}

/-- The label of a triangle. -/
noncomputable def lab (L : Subfield ℝ) (x : V → E) (a b c : V) : Cls L := cl L (t x a b c)

theorem lab_rot (a b c : V) : lab L x a b c = lab L x b c a := by rw [lab, t_rot]; rfl
theorem lab_flip (a b c : V) : lab L x a b c = lab L x b a c := by rw [lab, t_flip]; rfl
theorem lab_right (a b c : V) : lab L x a b c = lab L x a c b := by rw [lab, t_right]; rfl

section
variable (h : Selection x S) (hL : partField x S ≤ L)
include h hL

theorem Selection.lab_one {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : lab L x a b c = 1 ↔ t x a b c ∈ L := cl_eq_one (h.t_ne ha hb hc)

theorem Selection.lab_eq {a b c a' b' c' : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ha' : a' ∈ S) (hb' : b' ∈ S) (hc' : c' ∈ S) :
    lab L x a b c = lab L x a' b' c' ↔ t x a b c * t x a' b' c' ∈ L := cl_eq (h.t_ne ha hb hc) (h.t_ne ha' hb' hc') (t_mem hL ha' hb' hc')

theorem Selection.lab_sq {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : lab L x a b c * lab L x a b c = 1 := cl_sq (t_mem hL ha hb hc)

/-- Section 2 for four different rays `a, b, c, d` of `S`. -/
theorem Selection.lab_pairs {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    (lab L x a b c = lab L x a b d ∧ lab L x a c d = lab L x b c d) ∨ (lab L x a b c = lab L x a c d ∧ lab L x a b d = lab L x b c d) ∨
    (lab L x a b c = lab L x b c d ∧ lab L x a b d = lab L x a c d) := by
  have p := (h.four hL ha hb hc hd ab ac ad bc bd cd).pairs
  rwa [show g x a b * g x a c * g x b c = t x a b c by rw [t, g_comm c a]; ring, show g x a b * g x a d * g x b d = t x a b d by rw [t, g_comm d a]; ring,
    show g x a c * g x a d * g x c d = t x a c d by rw [t, g_comm d a]; ring, show g x b c * g x b d * g x c d = t x b c d by rw [t, g_comm d b]; ring] at p

/-- (2): label `P` on `abc`, `abd`, label `Q` on `acd`, `bcd`. -/
theorem Selection.lab_two {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (e : lab L x a b c = lab L x a b d) (n : lab L x a b c ≠ lab L x a c d) (P1 : lab L x a b c ≠ 1) (Q1 : lab L x a c d ≠ 1) :
    t x a b c = -t x a b d ∧ t x a c d = -t x b c d ∧ g x a d ^ 2 = g x a c ^ 2 ∧ g x b c ^ 2 = g x a c ^ 2 ∧ g x b d ^ 2 = g x a c ^ 2 := by
  have p := (h.four hL ha hb hc hd ab ac ad bc bd cd).two_labels
  rw [show g x a b * g x a c * g x b c = t x a b c by rw [t, g_comm c a]; ring, show g x a b * g x a d * g x b d = t x a b d by rw [t, g_comm d a]; ring,
    show g x a c * g x a d * g x c d = t x a c d by rw [t, g_comm d a]; ring, show g x b c * g x b d * g x c d = t x b c d by rw [t, g_comm d b]; ring] at p
  exact p e n P1 Q1

theorem Selection.lab_sum {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (e : lab L x a b c = lab L x a b d) (e' : lab L x a b c = lab L x a c d) (P1 : lab L x a b c ≠ 1) : t x a b c + t x a b d + t x a c d + t x b c d = 0 := by
  have p := (h.four hL ha hb hc hd ab ac ad bc bd cd).one_label
  rw [show g x a b * g x a c * g x b c = t x a b c by rw [t, g_comm c a]; ring, show g x a b * g x a d * g x b d = t x a b d by rw [t, g_comm d a]; ring,
    show g x a c * g x a d * g x c d = t x a c d by rw [t, g_comm d a]; ring, show g x b c * g x b d * g x c d = t x b c d by rw [t, g_comm d b]; ring] at p
  exact p e e' P1

omit hL in
theorem Selection.not_zero (hz : ¬ZeroLabel L x S) {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : lab L x a b c ≠ 1 := fun e =>
  hz ⟨a, ha, b, hb, c, hc, ab, ac, bc, by rw [tri_eq]; exact (cl_eq_one (h.t_ne ha hb hc)).1 e⟩

end

/-- Two different nonzero labels, crossing: `P` on `abc`, `abd` and `Q` on `acd`, `bcd`; and `cd` is not one of the equal pairs. -/
structure Cross (L : Subfield ℝ) (x : V → E) (S : Set V) (a b c d : V) : Prop where
  ha : a ∈ S
  hb : b ∈ S
  hc : c ∈ S
  hd : d ∈ S
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  P : lab L x a b c = lab L x a b d
  Q : lab L x a c d = lab L x b c d
  ne : lab L x a b c ≠ lab L x a c d
  far : g x c d ^ 2 ≠ g x a c ^ 2

/-- `v` has the same inner products with `c` and `d` as `b`, up to one common sign. -/
def Mirror (x : V → E) (b c d v : V) : Prop := ∃ s : ℝ, s ^ 2 = 1 ∧ g x v c = s * g x b c ∧ g x v d = s * g x b d

section
variable (h : Selection x S) (hL : partField x S ≤ L) (hz : ¬ZeroLabel L x S)
include h hL hz

/-- Two triangles with a common edge and different labels give a cross. -/
theorem Selection.exists_cross {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (n : lab L x a b c ≠ lab L x a b d) : ∃ a b c d, Cross L x S a b c d := by
  have main : ∀ {a b c d : V}, a ∈ S → b ∈ S → c ∈ S → d ∈ S → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → lab L x a b c = lab L x a b d → lab L x a c d = lab L x b c d →
      lab L x a b c ≠ lab L x a c d → ∃ a b c d, Cross L x S a b c d := fun {a b c d} ha hb hc hd ab ac ad bc bd cd e1 e2 n => by
    obtain ⟨-, -, q1, q2, q3⟩ := h.lab_two hL ha hb hc hd ab ac ad bc bd cd e1 n (h.not_zero hz ha hb hc ab ac bc) (h.not_zero hz ha hc hd ac ad cd)
    by_cases f : g x c d ^ 2 = g x a c ^ 2
    · refine ⟨c, d, a, b, hc, hd, ha, hb, cd, ac.symm, bc.symm, ad.symm, bd.symm, ab, ?_, ?_, ?_, ?_⟩
      · rw [← lab_rot a c d, ← lab_rot b c d]; exact e2
      · rw [lab_rot c a b, lab_rot d a b]; exact e1
      · rw [← lab_rot a c d, lab_rot c a b]; exact n.symm
      · intro f'
        rw [g_comm c a] at f'
        refine n ((h.lab_eq hL ha hb hc ha hc hd).2 ?_)
        -- `ab = ± cd` and `bc · da = ± ac²`
        have s1 : g x a b * g x c d ∈ L := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.1 (f'.trans f.symm) with e | e <;> rw [e]
          · rw [← pow_two]; exact g_mem hL hc hd
          · rw [neg_mul, ← pow_two]; exact L.neg_mem (g_mem hL hc hd)
        have s2 : g x b c * g x d a ∈ L := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.1 (q2.trans q1.symm) with e | e <;> rw [e, g_comm d a]
          · rw [← pow_two]; exact g_mem hL ha hd
          · rw [neg_mul, ← pow_two]; exact L.neg_mem (g_mem hL ha hd)
        rw [show t x a b c * t x a c d = g x a b * g x c d * (g x b c * g x d a) * g x a c ^ 2 by rw [t, t, g_comm c a]; ring]
        exact L.mul_mem (L.mul_mem s1 s2) (g_mem hL ha hc)
    · exact ⟨a, b, c, d, ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, e1, e2, n, f⟩
  rcases h.lab_pairs hL ha hb hc hd ab ac ad bc bd cd with p | p | p
  · exact absurd p.1 n
  · refine main ha hc hb hd ac ab ad bc.symm cd bd ?_ ?_ ?_
    · rw [← lab_right a b c]; exact p.1
    · rw [← lab_flip b c d]; exact p.2
    · rw [← lab_right a b c]; exact n
  · refine main hb hc ha hd bc ab.symm bd ac.symm cd ad ?_ ?_ ?_
    · rw [← lab_rot a b c]; exact p.1
    · rw [← lab_flip a b d, ← lab_flip a c d]; exact p.2
    · rw [← lab_rot a b c, ← lab_flip a b d]; exact n

/-- **A further ray**: the mirror image of `a` or of `b` in the plane of `c` and `d`. -/
theorem Selection.further {a b c d : V} (C : Cross L x S a b c d) {v : V} (hv : v ∈ S) (va : v ≠ a) (vb : v ≠ b) (vc : v ≠ c) (vd : v ≠ d) :
    (Mirror x b c d v ∧ lab L x a c v = lab L x a b c ∧ lab L x a d v = lab L x a b c) ∨ (Mirror x a c d v ∧ lab L x a c v = lab L x a c d ∧ lab L x a d v = lab L x a c d) := by
  obtain ⟨ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, eP, eQ, ne, far⟩ := C
  have nz := fun {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) => h.not_zero hz ha hb hc ab ac bc
  obtain ⟨o1, o2, q1, q2, q3⟩ := h.lab_two hL ha hb hc hd ab ac ad bc bd cd eP ne (nz ha hb hc ab ac bc) (nz ha hc hd ac ad cd)
  -- the label of `cdv`
  have hQ : lab L x c d v = lab L x a c d := by
    by_contra n
    rcases h.lab_pairs hL ha hc hd hv ac ad va.symm cd vc.symm vd.symm with p | p | p
    · obtain ⟨-, -, -, r, -⟩ := h.lab_two hL ha hc hd hv ac ad va.symm cd vc.symm vd.symm p.1 (fun e => n (by rw [← p.2, e])) (nz ha hc hd ac ad cd) (nz ha hd hv ad va.symm vd.symm)
      exact far (r.trans q1)
    · have e1 : lab L x a d c = lab L x a d v := by rw [lab_right]; exact p.1
      obtain ⟨-, -, -, r, -⟩ := h.lab_two hL ha hd hc hv ad ac va.symm cd.symm vd.symm vc.symm e1 (fun e => n (by rw [← p.2, ← e, lab_right]))
        (nz ha hd hc ad ac cd.symm) (nz ha hc hv ac va.symm vc.symm)
      rw [g_comm d c] at r; exact far r
    · exact n p.1.symm
  have pairU : ∀ {a : V}, a ∈ S → a ≠ c → a ≠ d → v ≠ a → lab L x c d v = lab L x a c d → lab L x a c v = lab L x a d v := fun {a} ha ac ad va e => by
    rcases h.lab_pairs hL ha hc hd hv ac ad va.symm cd vc.symm vd.symm with p | p | p
    · rw [← p.1, p.2, e]
    · rw [← p.1, p.2, e]
    · exact p.2
  have eU := pairU ha ac ad va hQ
  have eV := pairU hb bc bd vb (hQ.trans eQ)
  -- opposite signs at the edge `cd` for a pair with a label that is not `Q`
  have opp : ∀ {a : V}, a ∈ S → a ≠ c → a ≠ d → v ≠ a → lab L x c d v = lab L x a c d → lab L x a c v = lab L x a d v → lab L x a c v ≠ lab L x a c d →
      t x a c d = -t x c d v ∧ g x c v ^ 2 = g x a c ^ 2 ∧ g x d v ^ 2 = g x a c ^ 2 := fun {a} ha ac ad va e e' n => by
    obtain ⟨r1, -, r2, -, r3⟩ := h.lab_two hL hc hd ha hv cd ac.symm vc.symm ad.symm vd.symm va.symm (by rw [← lab_rot a c d]; exact e.symm)
      (by rw [← lab_rot a c d, lab_flip c a v]; exact n.symm) (nz hc hd ha cd ac.symm ad.symm) (nz hc ha hv ac.symm vc.symm va.symm)
    rw [← t_rot a c d] at r1
    rw [g_comm c a] at r2 r3
    exact ⟨r1, r2, r3⟩
  have mir : ∀ {b : V}, b ∈ S → g x b c ^ 2 = g x c v ^ 2 → t x c d v = t x b c d → Mirror x b c d v := fun {b} hb e e' => by
    have n1 := h.g_ne hc hd; have n2 := h.g_ne hb hc; have n3 := h.g_ne hc hv
    have k : g x v d * g x v c = g x b d * g x b c := by
      refine mul_left_cancel₀ n1 ?_
      rw [t, t] at e'
      rw [g_comm v d, g_comm b d]; linear_combination e'
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with r | r
    · refine ⟨1, by norm_num, by rw [one_mul, g_comm v c, r], ?_⟩
      rw [g_comm v c, r] at k; rw [one_mul]; exact mul_right_cancel₀ n3 k
    · refine ⟨-1, by norm_num, by rw [g_comm v c, r]; ring, ?_⟩
      rw [g_comm v c, r] at k; refine mul_right_cancel₀ n3 ?_; linear_combination k
  by_cases U : lab L x a c v = lab L x a c d <;> by_cases W : lab L x b c v = lab L x b c d
  · -- both `Q`
    exfalso
    have big : ∀ {c : V}, c ∈ S → a ≠ c → b ≠ c → v ≠ c → lab L x a b c = lab L x a b d ∨ lab L x a b c = lab L x a b c → lab L x a c v = lab L x a c d → lab L x b c v = lab L x a c v →
        lab L x a b c ≠ lab L x a c v → t x a b c = -t x a b v := fun {c} hc ac bc vc _ _ e2 n => by
      rcases h.lab_pairs hL ha hb hc hv ab ac va.symm bc vb.symm vc.symm with p | p | p
      · exact (h.lab_two hL ha hb hc hv ab ac va.symm bc vb.symm vc.symm p.1 n (nz ha hb hc ab ac bc) (nz ha hc hv ac va.symm vc.symm)).1
      · exact absurd p.1 n
      · exact absurd (p.1.trans e2) n
    have k1 := big hc ac bc vc (Or.inr rfl) U (by rw [W, U, eQ]) (by rw [U]; exact ne)
    have k2 : t x a b d = -t x a b v := by
      rcases h.lab_pairs hL ha hb hd hv ab ad va.symm bd vb.symm vd.symm with p | p | p
      · refine (h.lab_two hL ha hb hd hv ab ad va.symm bd vb.symm vd.symm p.1 ?_ (nz ha hb hd ab ad bd) (nz ha hd hv ad va.symm vd.symm)).1
        rw [← eP, ← eU, U]; exact ne
      · exact absurd (eP.trans (p.1.trans (eU.symm.trans U))) ne
      · exact absurd (eP.trans (p.1.trans (eV.symm.trans (W.trans eQ.symm)))) ne
    have := h.t_ne ha hb hd
    exact this (by linarith)
  · right
    obtain ⟨r1, r2, r3⟩ := opp hb bc bd vb (hQ.trans eQ) eV W
    refine ⟨mir ha ?_ ?_, U, by rw [← eU]; exact U⟩
    · rw [r2, q2]
    · linarith
  · left
    obtain ⟨r1, r2, r3⟩ := opp ha ac ad va hQ eU U
    have eUP : lab L x a c v = lab L x a b c := by
      rcases h.lab_pairs hL ha hb hc hv ab ac va.symm bc vb.symm vc.symm with p | p | p
      · exact absurd (p.2.trans (W.trans eQ.symm)) U
      · exact p.1.symm
      · exact absurd (p.1.trans (W.trans eQ.symm)) ne
    refine ⟨mir hb ?_ ?_, eUP, by rw [← eU]; exact eUP⟩
    · rw [r2, q2]
    · linarith
  · exfalso
    obtain ⟨r1, -⟩ := opp ha ac ad va hQ eU U
    obtain ⟨r2, -⟩ := opp hb bc bd vb (hQ.trans eQ) eV W
    have := h.t_ne hb hc hd
    exact this (by linarith)

omit hL hz in
/-- **There is only one mirror image.** -/
theorem Selection.mirror_unique {b c d v w : V} (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (hv : v ∈ S) (hw : w ∈ S) (cd : c ≠ d) (bv : b ≠ v) (bw : b ≠ w) (mv : Mirror x b c d v)
    (mw : Mirror x b c d w) : v = w := by
  obtain ⟨s, s1, c1, d1⟩ := mv
  obtain ⟨r, r1, c2, d2⟩ := mw
  obtain ⟨y, hy⟩ : ∃ y : V → E, ∀ v, y v = ‖x v‖⁻¹ • x v := ⟨_, fun _ => rfl⟩
  have yn : ∀ {v}, v ∈ S → ‖x v‖⁻¹ ≠ 0 := fun hv => inv_ne_zero (h.norm hv)
  have s0 : s ≠ 0 := by rintro rfl; norm_num at s1
  have r0 : r ≠ 0 := by rintro rfl; norm_num at r1
  obtain ⟨n, n0, nc, nd⟩ := exists_perp (x c) (x d)
  have diff : ∀ {p : E}, ⟪p, y c⟫_ℝ = 0 → ⟪p, y d⟫_ℝ = 0 → ∃ l : ℝ, p = l • n := fun {p} h1 h2 => by
    refine parallel (h.ne_zero c hc) (h.lines c hc d hd cd) n0 ?_ ?_ nc nd
    · rw [hy, real_inner_smul_right] at h1; exact (mul_eq_zero.1 h1).resolve_left (yn hc)
    · rw [hy, real_inner_smul_right] at h2; exact (mul_eq_zero.1 h2).resolve_left (yn hd)
  have gy : ∀ v w, ⟪y v, y w⟫_ℝ = g x v w := fun v w => by rw [hy, hy]; rfl
  have line : ∀ {v w : V} {e : ℝ}, v ∈ S → w ∈ S → v ≠ w → y w ≠ e • y v := fun {v w e} hv hw vw k => by
    refine h.lines v hv w hw vw (‖x w‖ * (e * ‖x v‖⁻¹)) ?_
    have : ‖x w‖ • y w = x w := by rw [hy, smul_smul, mul_inv_cancel₀ (h.norm hw), one_smul]
    refine this.symm.trans ?_; rw [k, hy, smul_smul, smul_smul, mul_assoc]
  -- `s y_v = y_b - l n` with `l (l n² - 2 y_b·n) = 0`
  have one : ∀ {v : V} {s : ℝ}, v ∈ S → b ≠ v → s ^ 2 = 1 → g x v c = s * g x b c → g x v d = s * g x b d → ∃ l : ℝ, s • y v = y b - l • n ∧ l * ⟪n, n⟫_ℝ = 2 * ⟪y b, n⟫_ℝ :=
      fun {v s} hv bv s1 c1 d1 => by
    obtain ⟨l, hl⟩ := diff (p := y b - s • y v) (by rw [inner_sub_left, real_inner_smul_left, gy, gy, c1]; linear_combination -(g x b c) * s1)
      (by rw [inner_sub_left, real_inner_smul_left, gy, gy, d1]; linear_combination -(g x b d) * s1)
    have e : s • y v = y b - l • n := by rw [← hl]; abel
    refine ⟨l, e, ?_⟩
    have l0 : l ≠ 0 := by
      rintro rfl
      rw [zero_smul, sub_zero] at e
      exact line hv hb bv.symm e.symm
    have k : ⟪s • y v, s • y v⟫_ℝ = ⟪y b - l • n, y b - l • n⟫_ℝ := by rw [e]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (y b) n] at k
    rw [gy, gy, h.g_self hv, h.g_self hb] at k
    refine mul_left_cancel₀ l0 ?_
    linear_combination -k + s1
  obtain ⟨l, e1, l1⟩ := one hv bv s1 c1 d1
  obtain ⟨m, e2, m1⟩ := one hw bw r1 c2 d2
  have lm : l = m := mul_right_cancel₀ (inner_self_ne_zero.2 n0) (l1.trans m1.symm)
  by_contra vw
  refine line (e := r⁻¹ * s) hv hw vw ?_
  rw [← smul_smul, e1, lm, ← e2, smul_smul, inv_mul_cancel₀ r0, one_smul]

/-- **At most six rays** if two labels occur; and `E` arises by two square roots. -/
theorem Selection.cross {a b c d : V} (C : Cross L x S a b c d) :
    S.encard ≤ 6 ∧ signField L x S = adjoinTwo L (tri (x a) (x b) (x c)) (tri (x a) (x c) (x d)) := by
  have nz := h.not_zero hz C.ha C.hc C.hd C.ac C.ad C.cd
  constructor
  · -- the two images
    classical
    have pick : ∀ p ∈ S, ∃ m : V, ∀ v ∈ S, v ≠ p → Mirror x p c d v → v = m := fun p hp => by
      by_cases e : ∃ v ∈ S, v ≠ p ∧ Mirror x p c d v
      · obtain ⟨m, hm, mp, mm⟩ := e
        exact ⟨m, fun v hv vp mv => h.mirror_unique hp C.hc C.hd hv hm C.cd vp.symm mp.symm mv mm⟩
      · exact ⟨p, fun v hv vp mv => absurd ⟨v, hv, vp, mv⟩ e⟩
    obtain ⟨m, hm⟩ := pick b C.hb
    obtain ⟨m', hm'⟩ := pick a C.ha
    have sub : S ⊆ (({a, b, c, d, m, m'} : Finset V) : Set V) := fun v hv => by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases va : v = a; · exact Or.inl va
      by_cases vb : v = b; · exact Or.inr (Or.inl vb)
      by_cases vc : v = c; · exact Or.inr (Or.inr (Or.inl vc))
      by_cases vd : v = d; · exact Or.inr (Or.inr (Or.inr (Or.inl vd)))
      rcases h.further hL hz C hv va vb vc vd with k | k
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hm v hv vb k.1)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hm' v hv va k.1)))))
    refine (Set.encard_le_encard sub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Finset.card_le_six
  · rw [tri_eq, tri_eq]
    set K := adjoinTwo L (t x a b c) (t x a c d) with hK
    have LK : L ≤ K := le_adjoinTwo _ _ _
    have kP : t x a b c ∈ K := Subfield.subset_closure (Or.inr (Or.inl rfl))
    have kQ : t x a c d ∈ K := Subfield.subset_closure (Or.inr (Or.inr rfl))
    refine le_antisymm ?_ (Subfield.closure_le.2 ?_)
    · have mem : ∀ m, ![a, c, d] m ∈ S := fun m => by
        fin_cases m
        exacts [C.ha, C.hc, C.hd]
      have li := h.indep hL mem (fun k => nz ((h.lab_one hL C.ha C.hc C.hd).2 k))
      have fromP : ∀ {p q r : V}, p ∈ S → q ∈ S → r ∈ S → lab L x p q r = lab L x a b c → t x p q r ∈ K := fun hp hq hr e => by
        have := K.div_mem (LK ((h.lab_eq hL hp hq hr C.ha C.hb C.hc).1 e)) kP
        rwa [mul_div_cancel_right₀ _ (h.t_ne C.ha C.hb C.hc)] at this
      have fromQ : ∀ {p q r : V}, p ∈ S → q ∈ S → r ∈ S → lab L x p q r = lab L x a c d → t x p q r ∈ K := fun hp hq hr e => by
        have := K.div_mem (LK ((h.lab_eq hL hp hq hr C.ha C.hc C.hd).1 e)) kQ
        rwa [mul_div_cancel_right₀ _ (h.t_ne C.ha C.hc C.hd)] at this
      have dg : ∀ {p q r : V}, p ∈ S → q ∈ S → r ∈ S → (p = q ∨ p = r ∨ q = r) → t x p q r ∈ K := fun {p q r} hp hq hr e => LK (by
        by_contra n
        have k := h.distinct hL hp hq hr n
        rcases e with e | e | e
        exacts [k.1 e, k.2.1 e, k.2.2 e])
      refine signField_le_of_known LK (h.known (hL.trans LK) mem li kQ fun v hv m hm => ?_)
      have both : t x v a c ∈ K ∧ t x v a d ∈ K := by
        by_cases va : v = a; · subst va; exact ⟨dg hv hv C.hc (Or.inl rfl), dg hv hv C.hd (Or.inl rfl)⟩
        by_cases vb : v = b
        · subst vb
          exact ⟨fromP hv C.ha C.hc (by rw [lab_flip]), fromP hv C.ha C.hd (by rw [lab_flip]; exact C.P.symm)⟩
        by_cases vc : v = c
        · subst vc
          exact ⟨dg hv C.ha hv (Or.inr (Or.inl rfl)), fromQ hv C.ha C.hd (by rw [lab_flip])⟩
        by_cases vd : v = d
        · subst vd
          exact ⟨fromQ hv C.ha C.hc (by rw [lab_rot]), dg hv C.ha hv (Or.inr (Or.inl rfl))⟩
        rcases h.further hL hz C hv va vb vc vd with ⟨-, k1, k2⟩ | ⟨-, k1, k2⟩
        · exact ⟨fromP hv C.ha C.hc (by rw [lab_rot]; exact k1), fromP hv C.ha C.hd (by rw [lab_rot]; exact k2)⟩
        · exact ⟨fromQ hv C.ha C.hc (by rw [lab_rot]; exact k1), fromQ hv C.ha C.hd (by rw [lab_rot]; exact k2)⟩
      fin_cases m
      · exact absurd rfl hm
      · exact both.1
      · exact both.2
    · rintro r (hr | rfl | hr)
      · exact le_signField hr
      · exact t_mem_signField C.ha C.hb C.hc
      · rw [Set.mem_singleton_iff.1 hr]; exact t_mem_signField C.ha C.hc C.hd

/-- If no two labels cross, all labels agree. -/
theorem Selection.agree (n : ¬∃ a b c d, Cross L x S a b c d) {a b c p q r : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : lab L x p q r = lab L x a b c := by
  have edge : ∀ {a b c d : V}, a ∈ S → b ∈ S → c ∈ S → d ∈ S → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → lab L x a b c = lab L x a b d := fun {a b c d} ha hb hc hd ab ac ad bc bd => by
    by_contra k
    by_cases cd : c = d
    · subst cd; exact k rfl
    · exact n (h.exists_cross hL hz ha hb hc hd ab ac ad bc bd cd k)
  have s1 : ∀ {k : V}, k ∈ S → k ≠ a → k ≠ b → lab L x a b k = lab L x a b c := fun hk ka kb => edge ha hb hk hc ab ka.symm ac kb.symm bc
  have s2 : ∀ {j k : V}, j ∈ S → k ∈ S → j ≠ a → k ≠ a → j ≠ k → lab L x a j k = lab L x a b c := fun {j k} hj hk ja ka jk => by
    by_cases jb : j = b; · subst jb; exact s1 hk ka jk.symm
    rw [← s1 hj ja jb, lab_right a b j]
    by_cases kb : k = b
    · subst kb; rfl
    · exact edge ha hj hk hb ja.symm ka.symm ab jk jb
  by_cases pa : p = a; · subst pa; exact s2 hq hr pq.symm pr.symm qr
  by_cases qa : q = a; · subst qa; rw [lab_flip]; exact s2 hp hr pq qr.symm pr
  by_cases ra : r = a; · subst ra; rw [← lab_rot r p q]; exact s2 hp hq pr qr pq
  rw [← s2 hp hq pa qa pq, lab_rot a p q]
  exact edge hp hq hr ha pq pr pa qr qa

/-- One common nonzero label is impossible on seven rays. -/
theorem Selection.seven (n : ¬∃ a b c d, Cross L x S a b c d) : S.encard < 7 := by
  by_contra k
  rw [not_lt] at k
  obtain ⟨T, hT, cT⟩ := Set.exists_subset_encard_eq k
  have fT : T.Finite := Set.finite_of_encard_eq_coe (k := 7) cT
  have nT : fT.toFinset.card = 7 := by
    have := fT.encard_eq_coe_toFinset_card
    rw [cT] at this; exact_mod_cast this.symm
  let e' := (Finset.equivFinOfCardEq nT).symm
  let f : Fin 7 → V := fun m => (e' m : V)
  have fS : ∀ m, f m ∈ S := fun m => hT (fT.mem_toFinset.1 (e' m).2)
  have inj : ∀ {m n}, m ≠ n → f m ≠ f n := fun hh c => hh (e'.injective (Subtype.ext c))
  have e : ∀ i j k l : Fin 7, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → t x (f i) (f j) (f k) + t x (f i) (f j) (f l) + t x (f i) (f k) (f l) + t x (f j) (f k) (f l) = 0 :=
      fun i j k l ij ik il jk jl kl => by
    have ag := fun {p q r : V} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) => h.agree hL hz n (fS i) (fS j) (fS k) hp hq hr (inj ij) (inj ik) (inj jk)
    exact h.lab_sum hL (fS i) (fS j) (fS k) (fS l) (inj ij) (inj ik) (inj il) (inj jk) (inj jl) (inj kl) (ag (fS i) (fS j) (fS l) (inj ij) (inj il) (inj jl)).symm
      (ag (fS i) (fS k) (fS l) (inj ik) (inj il) (inj kl)).symm (h.not_zero hz (fS i) (fS j) (fS k) (inj ij) (inj ik) (inj jk))
  refine h.t_ne (fS 0) (fS 1) (fS 2) ?_
  linear_combination (1/4) * e 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (1/4) * e 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (1/4) * e 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (1/4) * e 0 1 2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 0 1 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 0 1 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 0 1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 0 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 0 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 0 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 0 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (1/12) * e 0 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (1/12) * e 0 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (1/12) * e 0 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (1/12) * e 0 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 1 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 1 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/12) * e 1 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (1/12) * e 1 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (1/12) * e 1 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (1/12) * e 1 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (1/12) * e 1 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (1/12) * e 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (1/12) * e 2 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (1/12) * e 2 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (1/12) * e 2 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) +
      (-1/4) * e 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end

/-- **Section 4**: seven rays always have a triangle with label zero. -/
theorem Selection.zero_of_seven (h : Selection x S) (hL : partField x S ≤ L) (h7 : 7 ≤ S.encard) : ZeroLabel L x S := by
  by_contra hz
  by_cases n : ∃ a b c d, Cross L x S a b c d
  · obtain ⟨a, b, c, d, C⟩ := n
    have := h7.trans (h.cross hL hz C).1
    exact absurd this (by decide)
  · exact absurd h7 (not_le.2 (h.seven hL hz n))

/-- Two triangles generate `E`, always. -/
theorem Selection.two_triangles (h : Selection x S) (hL : partField x S ≤ L) (hS : S.Nonempty) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, signField L x S = adjoinTwo L (tri (x a) (x b) (x c)) (tri (x p) (x q) (x r)) := by
  have add : ∀ {u w : ℝ}, w ∈ L → adjoinTwo L u 1 = adjoinTwo L u w := fun {u w} hw => by
    refine le_antisymm (Subfield.closure_le.2 ?_) (Subfield.closure_le.2 ?_)
    · rintro r (hr | rfl | hr)
      · exact le_adjoinTwo _ _ _ hr
      · exact Subfield.subset_closure (Or.inr (Or.inl rfl))
      · rw [Set.mem_singleton_iff.1 hr]; exact Subfield.one_mem _
    · rintro r (hr | rfl | hr)
      · exact le_adjoinTwo _ _ _ hr
      · exact Subfield.subset_closure (Or.inr (Or.inl rfl))
      · rw [Set.mem_singleton_iff.1 hr]; exact le_adjoinTwo _ _ _ hw
  have deg : ∀ {a : V}, a ∈ S → tri (x a) (x a) (x a) ∈ L := fun ha => by
    rw [tri_eq]; by_contra k; exact (h.distinct hL ha ha ha k).1 rfl
  by_cases hz : ZeroLabel L x S
  · obtain ⟨a, ha, b, hb, c, hc, e⟩ := h.one_label hL hz
    exact ⟨a, ha, b, hb, c, hc, a, ha, a, ha, a, ha, by rw [e, add (deg ha)]⟩
  by_cases n : ∃ a b c d, Cross L x S a b c d
  · obtain ⟨a, b, c, d, C⟩ := n
    exact ⟨a, C.ha, b, C.hb, c, C.hc, a, C.ha, c, C.hc, d, C.hd, (h.cross hL hz C).2⟩
  -- one common label, or no triangle at all
  by_cases ex : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c
  · obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := ex
    refine ⟨a, ha, b, hb, c, hc, a, ha, a, ha, a, ha, le_antisymm (Subfield.closure_le.2 ?_) (Subfield.closure_le.2 ?_)⟩
    · rintro r (hr | ⟨p, hp, q, hq, r, hr, rfl⟩)
      · exact le_adjoinTwo _ _ _ hr
      · rw [SetLike.mem_coe, tri_eq p q r]
        by_cases m : t x p q r ∈ L
        · exact le_adjoinTwo _ _ _ m
        obtain ⟨pq, pr, qr⟩ := h.distinct hL hp hq hr m
        have := (h.lab_eq hL hp hq hr ha hb hc).1 (h.agree hL hz n ha hb hc hp hq hr ab ac bc pq pr qr)
        have := Subfield.div_mem _ (le_adjoinTwo L (tri (x a) (x b) (x c)) (tri (x a) (x a) (x a)) this) (Subfield.subset_closure (Or.inr (Or.inl (tri_eq a b c).symm)))
        rwa [mul_div_cancel_right₀ _ (h.t_ne ha hb hc)] at this
    · rintro r (hr | rfl | hr)
      · exact le_signField hr
      · rw [tri_eq]; exact t_mem_signField ha hb hc
      · rw [Set.mem_singleton_iff.1 hr, tri_eq]; exact t_mem_signField ha ha ha
  · obtain ⟨a, ha⟩ := hS
    refine ⟨a, ha, a, ha, a, ha, a, ha, a, ha, a, ha, le_antisymm (Subfield.closure_le.2 ?_) (Subfield.closure_le.2 ?_)⟩
    · rintro r (hr | ⟨p, hp, q, hq, r, hr, rfl⟩)
      · exact le_adjoinTwo _ _ _ hr
      · rw [SetLike.mem_coe, tri_eq p q r]
        refine le_adjoinTwo _ _ _ ?_
        by_contra m
        exact ex ⟨p, hp, q, hq, r, hr, h.distinct hL hp hq hr m⟩
    · rintro r (hr | rfl | hr)
      · exact le_signField hr
      · rw [tri_eq]; exact t_mem_signField ha ha ha
      · rw [Set.mem_singleton_iff.1 hr, tri_eq]; exact t_mem_signField ha ha ha

end SignField
