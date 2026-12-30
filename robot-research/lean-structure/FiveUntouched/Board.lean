import FiveUntouched.Values

/-!
# The choices at four untouched bases (math-model 024c "Choosing the horizontals", 024d)

Order `o, o+1, o+2` of the three indices; `e` says which of the two sets of three lines is active.  Letters
0, 1, 2: the lines of `-P o`, `J (P (o+1))`, `P (o+2)` turned `e` times; letter 3 (if `on3`): the line `a3` of
one more horizontal ray `G3`.  `lam q` is the letter of the root in the untouched base `q`.
-/

open Classical Ring

namespace FiveUntouched

/-- Parity of a number of quarter-turns. -/
def par (q : Fin 4) : Fin 2 := ⟨q.val % 2, Nat.mod_lt _ (by norm_num)⟩

/-- Index of a letter in the order `o`. -/
def idx (o : Fin 3) (l : Fin 4) : Fin 3 := o + ⟨l.val % 3, Nat.mod_lt _ (by norm_num)⟩

/-- Letter of an index. -/
def letr (o i : Fin 3) : Fin 4 := (i - o).castSucc

/-- Number of quarter-turns of the line of a letter. -/
def turns (e l : Fin 4) : Fin 4 := e + (if l = 0 then 2 else if l = 1 then 1 else 0)

theorem idx_letr (o i : Fin 3) : idx o (letr o i) = i := by revert o i; decide
theorem letr_idx (o : Fin 3) (l : Fin 4) (h : l ≠ 3) : letr o (idx o l) = l := by revert o l; decide

theorem rot_rot (q q' : Fin 4) (z : P2) : rot q (rot q' z) = rot (q + q') z := by
  have two : ∀ q z, rot q (J z) = rot (q + 1) z := by
    intro q z; fin_cases q
    · rfl
    · exact J_J z
    · rfl
    · show -J (J z) = z; rw [J_J, neg_neg]
  have three : ∀ q z, rot q (-z) = rot (q + 2) z := by
    intro q z; rw [← J_J, two, two, add_assoc]; rfl
  fin_cases q'
  · show rot q z = rot (q + 0) z; rw [add_zero]
  · exact two q z
  · exact three q z
  · show rot q (-J z) = rot (q + 3) z; rw [three, two, add_assoc]; rfl

theorem rot_ne {q : Fin 4} {z : P2} (h : z ≠ 0) : rot q z ≠ 0 := by
  intro e; have := pd_pos h; rw [← pd_rot q, e] at this; simp [pd] at this

/-- Products of turned vectors. -/
theorem pd_rot_rot (q q' : Fin 4) (x y : P2) : pd (rot q x) (rot q' y) = pd x (rot (q' - q) y) := by
  have : rot q' y = rot q (rot (q' - q) y) := by rw [rot_rot, add_sub_cancel]
  rw [this, pd_rot]

namespace Core
variable {V : Type} {F : Flat V} (C : Core F)

theorem h_perp (i : Fin 3) (t : Fin 2) (q : Fin 4) : pd (F.p (C.h i t)) (rot q (C.P i)) = 0 ↔ t = par q := by
  have a := C.h0 i; have b := C.h1 i
  have hp := pd_pos (C.P0 i)
  have a' : pd (F.p (C.h i 0)) (J (C.P i)) ≠ 0 := by
    obtain ⟨⟨s, s0, hs⟩, -⟩ := C.h_par i
    rw [hs, pd_smul_left, pd_J_J]; exact mul_ne_zero s0 hp.ne'
  have b' : pd (F.p (C.h i 1)) (C.P i) ≠ 0 := by
    obtain ⟨-, s, s0, hs⟩ := C.h_par i
    rw [hs, pd_smul_left]; exact mul_ne_zero s0 hp.ne'
  fin_cases t <;> fin_cases q <;> simp [rot, par, a, b, a', b', pd_neg_right]

theorem w_inj {q q' : Fin 4} {i i' : Fin 3} (h : C.w q i = C.w q' i') : q = q' ∧ i = i' := by
  have e := C.pw q i
  rw [h, C.pw] at e
  have hi : i = i' := by
    by_contra hne
    have k1 : pd (rot q (C.P i)) (rot q' (C.P i')) = pd (rot q (C.P i)) (rot q (C.P i)) := by rw [e]
    rw [pd_rot, pd_rot_rot] at k1
    have hp := pd_pos (C.P0 i)
    have i1 := C.indep hne
    have k2 : pd (rot q (C.P i)) (J (rot q' (C.P i'))) = 0 := by rw [e, pd_J_self]
    rw [J_rot, pd_rot_rot] at k2
    have p := C.prod i i' hne
    have : ∀ d : Fin 4, pd (C.P i) (rot d (C.P i')) = pd (C.P i) (C.P i) →
        pd (C.P i) (rot (d + 1) (C.P i')) = 0 → False := by
      intro d h1 h2
      fin_cases d
      · exact i1 h2
      · change pd (C.P i) (-C.P i') = 0 at h2; rw [pd_neg_right, p] at h2; norm_num at h2
      · change pd (C.P i) (-J (C.P i')) = 0 at h2; rw [pd_neg_right, neg_eq_zero] at h2; exact i1 h2
      · change pd (C.P i) (C.P i') = 0 at h2; rw [p] at h2; norm_num at h2
    exact this (q' - q) k1 (by rw [show q' - q + 1 = q' + 1 - q by abel]; exact k2)
  subst hi
  exact ⟨(rot_inj (C.P0 i) e).symm, rfl⟩

/-- The nineteen fixed rays. -/
def core (v : V) : Prop := v = F.o ∨ (∃ q i, v = C.w q i) ∨ ∃ i t, v = C.h i t

/-- The letter of a ray of an untouched base. -/
noncomputable def lt (o : Fin 3) (v : V) : Fin 4 := if h : ∃ q i, v = C.w q i then letr o h.choose_spec.choose else 0

theorem lt_w (o : Fin 3) (q : Fin 4) (i : Fin 3) : C.lt o (C.w q i) = letr o i := by
  have h : ∃ q' i', C.w q i = C.w q' i' := ⟨q, i, rfl⟩
  unfold lt
  rw [dite_eq_left h]
  congr 1
  exact (C.w_inj h.choose_spec.choose_spec).2.symm

/-- There is a base at the horizontal ray `u` with two slopes. -/
def Busy (F : Flat V) (u : V) : Prop := ∃ q q', F.Pair u q q'

/-- The data of a choice. -/
structure Choice where
  o : Fin 3
  e : Fin 4
  on3 : Prop
  a3 : P2
  G3 : V
  lam : Fin 4 → Fin 4
  /-- positive orientation -/
  or : ∀ i, 0 < pd (J (C.P i)) (C.P (i + 1))
  z3 : on3 → F.z G3 = 0
  p3 : on3 → pd (F.p G3) a3 = 0
  n3 : on3 → ∀ q i, pd (F.p G3) (rot q (C.P i)) ≠ 0
  pos3 : on3 → ∀ l : Fin 4, l ≠ 3 → 0 < pd a3 (rot (turns e l) (C.P (idx o l)))
  pos33 : on3 → a3 ≠ 0
  busy : ∀ u u', F.z u = 0 → F.z u' = 0 → pd (F.p u) (F.p u') = 0 → (∀ i t, u ≠ C.h i t) → Busy F u → Busy F u' →
    on3 ∧ (u = G3 ∨ u' = G3)
  lam3 : ∀ q, lam q ≠ 3
  lamp : ∀ q, par q = par (turns e (lam q))
  /-- at height `cos² = 1/2` there is exactly one root on the two rays -/
  half : ∀ l : Fin 4, l ≠ 3 → pd (C.P (idx o l)) (C.P (idx o l)) = 1 →
    ∃ q, (lam q = l ∨ lam (q + 2) = l) ∧ ¬(lam q = l ∧ lam (q + 2) = l) ∧ par q = par (turns e l)

namespace Choice
variable {C} (c : C.Choice)

def on (l : Fin 4) : Prop := l ≠ 3 ∨ c.on3
noncomputable def a (l : Fin 4) : P2 := if l = 3 then c.a3 else rot (turns c.e l) (C.P (idx c.o l))
noncomputable def G (l : Fin 4) : V := if l = 3 then c.G3 else C.h (idx c.o l) (par (turns c.e l))
def Active (u : V) : Prop := ∃ l, c.on l ∧ u = c.G l
def pref (F : Flat V) (u u' : V) : Prop := (Busy F u ∧ ¬Busy F u') ∨ ((Busy F u ↔ Busy F u') ∧ WellOrderingRel u u')
def S : Set V := {u | F.z u = 0 ∧ ¬c.Active u ∧ ∀ u', F.z u' = 0 → pd (F.p u) (F.p u') = 0 → ¬c.Active u' → pref F u u'}

theorem a_pos {l l' : Fin 4} (h : c.on l) (h' : c.on l') : 0 < pd (c.a l) (c.a l') := by
  have P0 := C.P0
  have key : ∀ l l' : Fin 4, l ≠ 3 → l' ≠ 3 → 0 < pd (rot (turns c.e l) (C.P (idx c.o l))) (rot (turns c.e l') (C.P (idx c.o l'))) := by
    intro l l' h3 h3'
    unfold turns
    rw [pd_rot_rot, add_sub_add_left_eq_sub]
    have o1 := c.or c.o
    have o2 := c.or (c.o + 1)
    have e2 : c.o + 1 + 1 = c.o + 2 := by rw [add_assoc]; rfl
    rw [e2] at o2
    have p := C.prod c.o (c.o + 2) (by generalize c.o = o; revert o; decide)
    have i0 : idx c.o 0 = c.o := by unfold idx; exact add_zero _
    have i1 : idx c.o 1 = c.o + 1 := rfl
    have i2 : idx c.o 2 = c.o + 2 := rfl
    fin_cases l <;> fin_cases l' <;> first | exact absurd rfl h3 | exact absurd rfl h3' | skip
    · exact pd_pos (P0 _)
    · show 0 < pd (C.P (idx c.o 0)) (-J (C.P (idx c.o 1)))
      rw [i0, i1, pd_neg_right, pd_J_right, neg_neg]; exact o1
    · show 0 < pd (C.P (idx c.o 0)) (-(C.P (idx c.o 2)))
      rw [i0, i2, pd_neg_right, p]; norm_num
    · show 0 < pd (C.P (idx c.o 1)) (J (C.P (idx c.o 0)))
      rw [i0, i1, pd_comm]; exact o1
    · exact pd_pos (P0 _)
    · show 0 < pd (C.P (idx c.o 1)) (-J (C.P (idx c.o 2)))
      rw [i1, i2, pd_neg_right, pd_J_right, neg_neg]; exact o2
    · show 0 < pd (C.P (idx c.o 2)) (-(C.P (idx c.o 0)))
      rw [i0, i2, pd_neg_right, pd_comm, p]; norm_num
    · show 0 < pd (C.P (idx c.o 2)) (J (C.P (idx c.o 1)))
      rw [i1, i2, pd_comm]; exact o2
    · exact pd_pos (P0 _)
  unfold a
  by_cases h3 : l = 3 <;> by_cases h3' : l' = 3
  · have := h.resolve_left (not_not.2 h3)
    rw [ite_eq_left h3, ite_eq_left h3']; exact pd_pos (c.pos33 this)
  · have := h.resolve_left (not_not.2 h3)
    rw [ite_eq_left h3, ite_eq_right h3']; exact c.pos3 this l' h3'
  · have := h'.resolve_left (not_not.2 h3')
    rw [ite_eq_right h3, ite_eq_left h3', pd_comm]; exact c.pos3 this l h3
  · rw [ite_eq_right h3, ite_eq_right h3']; exact key l l' h3 h3'

theorem zG {l : Fin 4} (h : c.on l) : F.z (c.G l) = 0 := by
  unfold G; split_ifs with h3
  · exact c.z3 (h.resolve_left (not_not.2 h3))
  · exact C.zh _ _

theorem Ga {l : Fin 4} (h : c.on l) : pd (F.p (c.G l)) (c.a l) = 0 := by
  unfold G a; split_ifs with h3
  · exact c.p3 (h.resolve_left (not_not.2 h3))
  · exact (C.h_perp _ _ _).2 rfl

/-- The partner of a horizontal ray is unique. -/
theorem partner {u w w' : V} (hu : F.z u = 0) (hw : F.z w = 0) (hw' : F.z w' = 0) (h : pd (F.p u) (F.p w) = 0)
    (h' : pd (F.p u) (F.p w') = 0) : w = w' :=
  Flat.hor_eq hw hw' (F.p_ne_of_hor hu) (by rw [pd_comm]; exact h) (by rw [pd_comm]; exact h')

theorem not_both {u w : V} (h : c.Active u) (h' : c.Active w) : pd (F.p u) (F.p w) ≠ 0 := by
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨l', hl', rfl⟩ := h'
  intro e
  have g0 := F.p_ne_of_hor (c.zG hl)
  have g0' := F.p_ne_of_hor (c.zG hl')
  -- both `a l` and `G l'` are orthogonal to `G l`
  have e1 := orth_J g0 (by rw [pd_comm]; exact c.Ga hl)
  have e2 := orth_J g0 (by rw [pd_comm]; exact e)
  set s := pd (F.p (c.G l')) (J (F.p (c.G l))) / pd (F.p (c.G l)) (F.p (c.G l))
  have s0 : s ≠ 0 := fun h => g0' (by rw [e2, h, zero_smul])
  have e3 := c.Ga hl'
  rw [e2, pd_smul_left] at e3
  have e4 := (mul_eq_zero.1 e3).resolve_left s0
  have := c.a_pos hl hl'
  rw [e1, pd_smul_left, e4, mul_zero] at this
  exact this.false

theorem active_h (i : Fin 3) : ∃ t, c.Active (C.h i t) := by
  refine ⟨par (turns c.e (letr c.o i)), letr c.o i, Or.inl (by generalize c.o = o; revert o i; decide), ?_⟩
  unfold G
  rw [ite_eq_right (by generalize c.o = o; revert o i; decide), idx_letr]

theorem root_G (q : Fin 4) {u : V} (hu : F.z u = 0) (h : pd (F.p u) (rot q (C.P (idx c.o (c.lam q)))) = 0) : c.Active u := by
  refine ⟨c.lam q, Or.inl (c.lam3 q), ?_⟩
  have e : c.G (c.lam q) = C.h (idx c.o (c.lam q)) (par (turns c.e (c.lam q))) := by unfold G; rw [ite_eq_right (c.lam3 q)]
  refine Flat.hor_eq hu (c.zG (Or.inl (c.lam3 q))) (rot_ne (q := q) (C.P0 _)) h ?_
  rw [e, C.h_perp]; exact (c.lamp q).symm

/-- The selection of a choice. -/
noncomputable def sel : F.Sel where
  on := c.on
  a := c.a
  G := c.G
  S := c.S
  R := {r | ∃ q, r = C.w q (idx c.o (c.lam q))}
  apos := fun _ _ h h' => c.a_pos h h'
  zG := fun _ h => c.zG h
  Ga := fun _ h => c.Ga h
  GS := fun l h hs => hs.2.1 ⟨l, h, rfl⟩
  zS := fun _ h => h.1
  Sfree := by
    intro u hu w hw _ e
    have h1 := hu.2.2 w hw.1 e hw.2.1
    have h2 := hw.2.2 u hu.1 (by rw [pd_comm]; exact e) hu.2.1
    have : ¬(WellOrderingRel u w ∧ WellOrderingRel w u) := fun h => asymm h.1 h.2
    unfold pref at h1 h2
    tauto
  Spair := by
    intro u w hu hw e
    have e' : pd (F.p w) (F.p u) = 0 := by rw [pd_comm]; exact e
    have aux : ∀ u w, F.z u = 0 → F.z w = 0 → pd (F.p u) (F.p w) = 0 → c.Active w → u ∈ c.S := by
      intro u w hu hw e ha
      refine ⟨hu, fun h => c.not_both h ha e, fun u' hu' h1 h2 => ?_⟩
      rw [partner hu hu' hw h1 e] at h2; exact absurd ha h2
    by_cases au : c.Active u
    · exact Or.inr (aux w u hw hu e' au)
    by_cases aw : c.Active w
    · exact Or.inl (aux u w hu hw e aw)
    have huw : u ≠ w := by
      rintro rfl; exact (pd_pos (F.p_ne_of_hor hu)).ne' e
    have : pref F u w ∨ pref F w u := by
      have := trichotomous_of (WellOrderingRel : V → V → Prop) u w
      unfold pref; tauto
    rcases this with h | h
    · exact Or.inl ⟨hu, au, fun u' hu' h1 _ => by rw [partner hu hu' hw h1 e]; exact h⟩
    · exact Or.inr ⟨hw, aw, fun u' hu' h1 _ => by rw [partner hw hu' hu h1 e']; exact h⟩
  Scover := by
    intro u q q' hu hS k
    by_contra hna
    have hna : ¬c.Active u := hna
    have bu : Busy F u := ⟨q, q', k⟩
    have : ∃ u', F.z u' = 0 ∧ pd (F.p u) (F.p u') = 0 ∧ ¬c.Active u' ∧ ¬pref F u u' := by
      by_contra hc
      push Not at hc
      exact hS ⟨hu, hna, hc⟩
    obtain ⟨u', hu', e, hna', hp⟩ := this
    have bu' : Busy F u' := by unfold pref at hp; tauto
    by_cases hh : ∃ i t, u = C.h i t
    · obtain ⟨i, t, rfl⟩ := hh
      obtain ⟨t', ht'⟩ := c.active_h i
      have hhh : pd (F.p (C.h i 0)) (F.p (C.h i 1)) = 0 := by
        obtain ⟨⟨s, -, hs⟩, t, -, ht⟩ := C.h_par i
        rw [hs, ht, pd_smul_smul, pd_self_J, mul_zero]
      by_cases htt : t' = t
      · subst htt; exact hna ht'
      · refine hna' ?_
        have : u' = C.h i t' := by
          refine partner hu hu' (C.zh i t') e ?_
          fin_cases t <;> fin_cases t'
          · exact absurd rfl htt
          · exact hhh
          · rw [pd_comm]; exact hhh
          · exact absurd rfl htt
        rw [this]; exact ht'
    · push Not at hh
      obtain ⟨h3, h | h⟩ := c.busy u u' hu hu' e hh bu bu'
      · exact hna ⟨3, Or.inr h3, by unfold G; rw [ite_eq_left rfl]; exact h⟩
      · exact hna' ⟨3, Or.inr h3, by unfold G; rw [ite_eq_left rfl]; exact h⟩
  zR := by rintro r ⟨q, rfl⟩; exact C.zw _ _
  RS := by
    rintro r ⟨q, rfl⟩ u hu e
    rw [C.pw, pd_comm] at e
    exact hu.2.1 (c.root_G q hu.1 e)
  Runt := by
    intro t ht
    obtain ⟨q, rfl⟩ := (C.unt t).1 ht
    refine ⟨_, ⟨q, rfl⟩, ?_⟩
    generalize idx c.o (c.lam q) = i
    fin_cases i <;> simp

end Choice
end Core
end FiveUntouched
