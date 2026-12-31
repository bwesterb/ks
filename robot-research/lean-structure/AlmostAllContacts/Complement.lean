import AlmostAllContacts.TreeSound

/-!
# Certificates with complements (057f, section 2)

If base `i` has its contact with base `j` on the ray `x`, then `x` is in the plane of two rays `y`, `y'` of base `j`, so
`(x y)² + (x y')² = 1`: **equal costs have equal complementary costs.**  A certificate derives some equalities of two costs from the
equations with two terms, takes the complements, and adds them to an ordinary certificate of logarithms.
-/

namespace AlmostAllContacts
open SevenFrames (bs st ry rot enc cost cost_pos)

/-- `m` equations, packed in `w`, say `k * cost (x, y) = k * cost (u, v)`; then `cost (x, y') = cost (u, v')`, used `c` times in the direction `d`. -/
structure Item where
  (W m w k x y y' u v v' c : ℕ)
  d : Bool

/-- `x` is the ray with the contact, `y` and `y'` are the two rays of the other base that are not in the contact. -/
def plane (n t x y y' : ℕ) : Bool :=
  decide (x < 3 * n ∧ y < 3 * n ∧ y' < 3 * n ∧ bs x ≠ bs y ∧ bs y = bs y' ∧ st y ≠ st y' ∧ dg t (bs x) (bs y) = st x + 1 ∧
    dg t (bs y) (bs x) ≠ 0 ∧ dg t (bs y) (bs x) < 4 ∧ dg t (bs y) (bs x) ≠ st y + 1 ∧ dg t (bs y) (bs x) ≠ st y' + 1)

noncomputable def Item.ok (n t : ℕ) (I : Item) : Bool :=
  plane n t I.x I.y I.y' && plane n t I.u I.v I.v' && decide (0 < I.k) &&
    ego n t I.W I.m I.w 0 0 0 0 fun L l R r =>
      Nat.beq (L + I.k * 2 ^ (20 * idn I.u I.v)) (R + I.k * 2 ^ (20 * idn I.x I.y)) && decide (l + I.k < 2 ^ 20) && decide (r + I.k < 2 ^ 20)

/-- The two sides of the derived equalities. -/
def lhs (l : List Item) : List ℕ := l.flatMap fun I => List.replicate I.c (bif I.d then idn I.x I.y' else idn I.u I.v')
def rhs (l : List Item) : List ℕ := l.flatMap fun I => List.replicate I.c (bif I.d then idn I.u I.v' else idn I.x I.y')
/-- The positive entries, with multiplicities. -/
def posL (p : List (ℕ × ℕ × ℕ)) : List ℕ := p.flatMap fun q => List.replicate q.2.2 (idn q.1 q.2.1)

noncomputable def compOK (n t : ℕ) (its : List Item) (W m w : ℕ) (p : List (ℕ × ℕ × ℕ)) : Bool :=
  its.all (Item.ok n t) && p.all (fun q => decide (q.1 < 3 * n ∧ q.2.1 < 3 * n ∧ bs q.1 ≠ bs q.2.1) && nzB t q.1 q.2.1) && decide (posL p ≠ []) &&
    ego n t W m w 0 0 0 0 fun L l R r =>
      Nat.beq (L + enc (lhs its)) (enc (posL p) + (R + enc (rhs its))) && decide (l + (lhs its).length < 2 ^ 20) &&
        decide ((posL p).length + (r + (rhs its).length) < 2 ^ 20)

variable {n t : ℕ} {G : ℕ → ℕ → ℝ} {sl : ℕ → ℕ → ℕ}

lemma cost_inj {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : cost a = cost b) : a ^ 2 = b ^ 2 := by
  unfold cost at h
  have h1 : Real.log |a| = Real.log |b| := by linarith
  have h2 := Real.log_injOn_pos (Set.mem_Ioi.2 (abs_pos.2 ha)) (Set.mem_Ioi.2 (abs_pos.2 hb)) h1
  rw [← sq_abs a, h2, sq_abs]

lemma cost_of_sq {a b : ℝ} (h : a ^ 2 = b ^ 2) : cost a = cost b := by
  unfold cost; rw [(sq_eq_sq_iff_abs_eq_abs a b).1 h]

/-- The three rays: the entries `x, y` and `x, y'` are not 0 and their squares have the sum 1. -/
lemma plane_sound (hn : n ≤ 9) (W : World n G sl) (hE : Ext n t sl) {x y y' : ℕ} (h : plane n t x y y' = true) :
    G x y ≠ 0 ∧ G x y' ≠ 0 ∧ G x y ^ 2 + G x y' ^ 2 = 1 ∧ x < 27 ∧ y < 27 ∧ y' < 27 := by
  simp only [plane, decide_eq_true_eq] at h
  obtain ⟨hx, hy, hy', hb, hbb, hs, d1, d2, d5, d3, d4⟩ := h
  have hi : bs x < n := by show x / 3 < n; omega
  have hj : bs y < n := by show y / 3 < n; omega
  have e1 := (hE _ _ hi hj hb).resolve_left (by omega)
  have e2 := (hE _ _ hj hi hb.symm).resolve_left d2
  have a1 := SevenFrames.st_lt x
  have a2 := SevenFrames.st_lt y
  have a3 := SevenFrames.st_lt y'
  have rx : ry (bs x) (st x) = x := SevenFrames.ray x
  have r1 : ry (bs y) (st y) = y := SevenFrames.ray y
  have r2 : ry (bs y) (st y') = y' := by rw [hbb]; exact SevenFrames.ray y'
  have key : ∀ b, b < 3 → (G x (ry (bs y) b) = 0 ↔ sl (bs y) (bs x) = b) := by
    intro b hb3
    have := W.zero (bs x) (bs y) (st x) b hi hj hb a1 hb3
    rw [rx] at this
    rw [this]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hp := W.par x x (bs y) hx hx hj
  have h1 : G x x = 1 := by
    have := W.one (bs x) (st x) (st x) hi a1 a1
    rwa [rx, ite_eq_left rfl] at this
  rw [h1, W.symm _ x, W.symm _ x, W.symm _ x] at hp
  have k0 := key 0 (by norm_num)
  have k1 := key 1 (by norm_num)
  have k2 := key 2 (by norm_num)
  have ky := key _ a2
  have ky' := key _ a3
  rw [r1] at ky
  rw [r2] at ky'
  refine ⟨fun h => d3 (by rw [e2, ky.1 h]), fun h => d4 (by rw [e2, ky'.1 h]), ?_, by omega, by omega, by omega⟩
  conv_lhs => rw [← r1, ← r2]
  generalize st y = a at *
  generalize st y' = b at *
  have hs2 : sl (bs y) (bs x) < 3 := by omega
  generalize sl (bs y) (bs x) = c at *
  interval_cases a <;> interval_cases b <;> first | exact absurd rfl hs | (interval_cases c <;> first
    | exact absurd e2 (by omega)
    | (first | rw [k0.2 rfl] at hp | rw [k1.2 rfl] at hp | rw [k2.2 rfl] at hp) <;> linarith)

lemma enc_single (d : ℕ) : enc [d] = 2 ^ (20 * d) := by simp [enc, Nat.one_shiftLeft]

lemma tot_perm {A B : List ℕ} (h : enc A = enc B) (h1 : A.length < 2 ^ 20) (h2 : B.length < 2 ^ 20) : tot G A = tot G B :=
  ((SevenFrames.enc_perm h1 h2 h).map _).sum_eq

theorem Item.sound (hn : n ≤ 9) (W : World n G sl) (hE : Ext n t sl) {I : Item} (h : I.ok n t = true) :
    cost (gv G (idn I.x I.y')) = cost (gv G (idn I.u I.v')) := by
  simp only [Item.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, hk⟩, h3⟩ := h
  obtain ⟨a1, a2, a3, lx, ly, ly'⟩ := plane_sound hn W hE h1
  obtain ⟨b1, b2, b3, lu, lv, lv'⟩ := plane_sound hn W hE h2
  obtain ⟨L, l, R, r, x, hL, hR, h⟩ := ego_sound hn W hE _ _ _ _ _ _ _ _ 0 Rp.nil Rp.nil h3
  simp only [Bool.and_eq_true, beq_iff, decide_eq_true_eq] at h
  obtain ⟨⟨e, h4⟩, h5⟩ := h
  obtain ⟨A, rfl, rfl, hA⟩ := hL
  obtain ⟨B, rfl, rfl, hB⟩ := hR
  have key := tot_perm (G := G) (A := SevenFrames.rep I.k [idn I.u I.v] ++ A) (B := SevenFrames.rep I.k [idn I.x I.y] ++ B)
    (by rw [SevenFrames.enc_rep, SevenFrames.enc_rep, enc_single, enc_single]; linarith)
    (by rw [SevenFrames.length_rep]; simp only [List.length_singleton]; omega) (by rw [SevenFrames.length_rep]; simp only [List.length_singleton]; omega)
  rw [tot_app, tot_app, tot_rep, tot_rep, hA, hB] at key
  have hk' : (0 : ℝ) < I.k := by exact_mod_cast hk
  have e1 : tot G [idn I.u I.v] = tot G [idn I.x I.y] := by
    have : (I.k : ℝ) * tot G [idn I.u I.v] = I.k * tot G [idn I.x I.y] := by linarith
    exact mul_left_cancel₀ hk'.ne' this
  simp only [tot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, (gv_idn W lu lv).1, (gv_idn W lx ly).1] at e1
  rw [(gv_idn W lx ly').1, (gv_idn W lu lv').1]
  have := cost_inj b1 a1 e1
  exact cost_of_sq (by linarith)

/-- **A certificate with complements is sound.** -/
theorem compOK_sound (hn : n ≤ 9) (W : World n G sl) (hE : Ext n t sl) {its : List Item} {V m w : ℕ} {p : List (ℕ × ℕ × ℕ)}
    (h : compOK n t its V m w p = true) : False := by
  simp only [compOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨L, l, R, r, x, hL, hR, h⟩ := ego_sound hn W hE _ _ _ _ _ _ _ _ 0 Rp.nil Rp.nil h4
  simp only [Bool.and_eq_true, beq_iff, decide_eq_true_eq] at h
  obtain ⟨⟨e, h5⟩, h6⟩ := h
  obtain ⟨A, rfl, rfl, hA⟩ := hL
  obtain ⟨B, rfl, rfl, hB⟩ := hR
  have key := tot_perm (G := G) (A := A ++ lhs its) (B := posL p ++ (B ++ rhs its))
    (by rw [SevenFrames.enc_app, SevenFrames.enc_app, SevenFrames.enc_app]; exact e) (by rw [List.length_append]; exact h5)
    (by rw [List.length_append, List.length_append]; exact h6)
  have hs : tot G (lhs its) = tot G (rhs its) := by
    clear key h5 h6 e h4 h3 h2
    induction its with
    | nil => rfl
    | cons I l ih =>
      have h7 := Item.sound hn W hE (h1 I (List.mem_cons_self ..))
      have h8 := ih (fun J hJ => h1 J (List.mem_cons_of_mem _ hJ))
      show tot G (List.replicate _ _ ++ lhs l) = tot G (List.replicate _ _ ++ rhs l)
      rw [tot_app, tot_app, h8]
      congr 1
      cases I.d <;> simp [tot, List.map_replicate, List.sum_replicate, h7]
  have hp : 0 < tot G (posL p) := by
    refine List.sum_pos _ (fun c hc => ?_) (by simpa using h3)
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    obtain ⟨q, hq, hd⟩ := List.mem_flatMap.1 hd
    obtain ⟨-, rfl⟩ := List.mem_replicate.1 hd
    obtain ⟨⟨hx, hy, hb⟩, hz⟩ := h2 q hq
    have hp : bs q.1 < n := by show q.1 / 3 < n; omega
    have hq' : bs q.2.1 < n := by show q.2.1 / 3 < n; omega
    have h5 := en_spec W hE hp hq' hb (SevenFrames.st_lt q.1) (SevenFrames.st_lt q.2.1) false true false
    rw [show ry (bs q.1) (st q.1) = q.1 from SevenFrames.ray _, show ry (bs q.2.1) (st q.2.1) = q.2.1 from SevenFrames.ray _] at h5
    unfold nzB at hz
    show 0 < cost (gv G _)
    rw [(gv_idn W (by omega) (by omega)).1]
    refine cost_pos ?_ (W.small _ _ hx hy hb)
    rcases h5 with h5 | h5 | h5
    · rw [hz] at h5; simp at h5
    · exact h5.2
    · rw [hz] at h5; simp at h5
  rw [tot_app, tot_app, tot_app, hA, hB, hs] at key
  linarith

theorem bad_of_comp {X : (ℕ → ℕ → ℕ) → Prop} (hX : Cls n X) (hn : n ≤ 9) {h : ℕ} {its : List Item} {V m w : ℕ} {p : List (ℕ × ℕ × ℕ)}
    (hc : compOK n t its V m w p = true) : Bad X n h t := by
  intro sl hx _ hE
  obtain ⟨G, W⟩ := world_of_real (hX.real sl hx)
  exact compOK_sound hn W hE hc

end AlmostAllContacts
