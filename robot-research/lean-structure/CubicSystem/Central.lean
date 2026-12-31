import CubicSystem.System
import CubicSystem.Boundary

/-!
# The theorems of 056b applied to the 39 rays

* `central_rows`: after deleting the three axes exactly the 24 blocked rows of `O, Z, D` occur.
* `all_essential`: the row `ZZZ` occurs at every one of the sixteen bases.
-/

open scoped InnerProductSpace
open TriangleRules CosineField RealEmbeddings Boundary

namespace CubicSystem

/-- The sixteen bases as sets. -/
def baseSets : Set (Set Ray) := {a | ∃ b ∈ bases, a = Set.range b}

theorem frame {b : Fin 3 → Ray} (hb : b ∈ bases) : Frame (orthGraph ray) baseSets b := by
  have ax : ∀ b ∈ bases, IsAxes (ray ∘ b) := fun b hb => minimal_list.axes b (List.mem_toFinset.2 hb)
  exact frame_of_rays not_parallel (fun _ ⟨b', hb', e⟩ => ⟨b', e, ax b' hb'⟩) ⟨b, hb, rfl⟩ (ax b hb)

theorem uncol : Uncol (orthGraph ray) baseSets := fun c hc => no_colouring c
  ⟨fun v hv w hw h => hc.indep v hv w hw (orthGraph_adj_iff.2 h), fun b hb => by
    obtain ⟨_, ⟨i, rfl⟩, h⟩ := hc.hit _ ⟨b, hb, rfl⟩
    exact ⟨i, h⟩⟩

/-- **Every base is essential**, so at every base the row `ZZZ` occurs. -/
theorem all_essential {b : Fin 3 → Ray} (hb : b ∈ bases) : Essential (orthGraph ray) baseSets b ∧
    (fun _ => St.Z) ∈ rows (orthGraph ray) baseSets b := by
  have h : Essential (orthGraph ray) baseSets b := by
    obtain ⟨c, h1, h2⟩ := base_needed hb
    refine ⟨c, fun v hv w hw h => h1 v hv w hw (orthGraph_adj_iff.1 h), ?_⟩
    rintro _ ⟨⟨b', hb', rfl⟩, ne⟩
    obtain ⟨i, hi⟩ := h2 b' hb' (by rintro rfl; exact ne rfl)
    exact ⟨_, ⟨i, rfl⟩, hi⟩
  exact ⟨h, (essential_iff uncol).1 h⟩

/-! ### The central base -/

/-- The three axes. -/
abbrev axes : Fin 3 → Ray := ![e 0, e 1, e 2]

theorem axes_eq (i : Fin 3) : axes i = e i := by fin_cases i <;> rfl

theorem axes_mem : axes ∈ bases := List.mem_cons_self

theorem code_e (i : Fin 3) : code (e i) = i.val := by simp [code]

/-- The state of axis number `i` for the set with bits `m`. -/
def stBits (m i : ℕ) : St :=
  if nb m i ≠ 0 then (if ∀ b ∈ baseBits, b.testBit i = true → b ≠ 7 → b &&& m ≠ 0 then .Z else .D) else .O

theorem hit_iff_and {b : Fin 3 → Ray} {m : ℕ} : bmask b &&& m ≠ 0 ↔ ∃ i, b i ∈ ofBits m := by
  refine ⟨hit_of_and, fun ⟨i, hi⟩ h => ?_⟩
  have : (bmask b &&& m).testBit (code (b i)) = true := by
    rw [Nat.testBit_and, (bmask_bit b _).2 ⟨i, rfl⟩]; exact hi
  rw [h] at this; simp at this

theorem range_eq {b b' : Fin 3 → Ray} (h : bmask b = bmask b') : Set.range b = Set.range b' := by
  ext v; rw [Set.mem_range, Set.mem_range, ← bmask_bit, ← bmask_bit, h]

theorem bmask_congr {b b' : Fin 3 → Ray} (h : Set.range b = Set.range b') (hb : b ∈ bases) (hb' : b' ∈ bases) : bmask b = bmask b' := by
  have : ∀ x ∈ baseBits, ∀ y ∈ baseBits, (∀ a < 39, x.testBit a = y.testBit a) → x = y := by decide +kernel
  refine this _ (bmask_mem hb) _ (bmask_mem hb') fun a ha => ?_
  obtain ⟨v, rfl⟩ : ∃ v, code v = a :=
    ⟨(⟨a / 3, by omega⟩, ⟨a % 3, by omega⟩), by simp only [code]; omega⟩
  rw [Bool.eq_iff_iff, bmask_bit, bmask_bit, ← Set.mem_range, ← Set.mem_range, h]

theorem shared_axis (i : Fin 3) : Shared baseSets axes i := by
  have h : ∀ i : Fin 3, ![e i, p i, P i] ∈ bases := by decide +kernel
  refine ⟨_, ⟨_, h i, rfl⟩, ⟨0, (axes_eq i).symm⟩, fun e => ?_⟩
  have : p i ∈ Set.range axes := e ▸ ⟨1, rfl⟩
  obtain ⟨j, hj⟩ := this
  rw [axes_eq] at hj
  exact absurd (congrArg (fun v : Ray => v.1) hj) (by show ¬((0 : Fin 13) = 6); decide)

theorem state_bits {m : ℕ} (hm : m < 2 ^ 39) (i : Fin 3) : state (orthGraph ray) baseSets axes (ofBits m) i = stBits m i := by
  have s1 : Sel (orthGraph ray) axes (ofBits m) i ↔ nb m i ≠ 0 := by
    rw [← code_e i]
    constructor
    · rintro ⟨v, hv, h⟩ z
      have := (nb_bit m (e i) v).2 ⟨orthGraph_adj_iff.1 (axes_eq i ▸ h), hv⟩
      rw [z] at this; simp at this
    · intro z
      obtain ⟨n, hn⟩ := Nat.exists_testBit_of_ne_zero z
      have lt : n < 39 := by
        by_contra k
        rw [nb, Nat.testBit_and, Bool.and_eq_true] at hn
        have := Nat.ge_two_pow_of_testBit hn.2
        have := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.1 k)
        omega
      obtain ⟨v, rfl⟩ : ∃ v, code v = n :=
        ⟨(⟨n / 3, by omega⟩, ⟨n % 3, by omega⟩), by simp only [code]; omega⟩
      obtain ⟨a, b⟩ := (nb_bit m (e i) v).1 hn
      exact ⟨v, b, axes_eq i ▸ orthGraph_adj_iff.2 a⟩
  have s2 : Hit baseSets axes (ofBits m) i ↔ ∀ b ∈ baseBits, b.testBit i = true → b ≠ 7 → b &&& m ≠ 0 := by
    have seven : bmask axes = 7 := by decide +kernel
    constructor
    · intro h x hx ti n7
      rw [← baseBits_eq] at hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      rw [← code_e i, bmask_bit] at ti
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h _ ⟨b, hb, rfl⟩ (axes_eq i ▸ ti) fun e => n7 (seven ▸ bmask_congr e hb axes_mem)
      exact hit_iff_and.2 ⟨j, hj⟩
    · rintro h _ ⟨b, hb, rfl⟩ hi ne
      obtain ⟨j, hj⟩ := hit_iff_and.1 (h _ (bmask_mem hb) (by rw [← code_e i, bmask_bit]; exact axes_eq i ▸ hi)
        fun e => ne (range_eq (e.trans seven.symm)))
      exact ⟨_, ⟨j, rfl⟩, hj⟩
  unfold state stBits
  simp only [s1, s2, shared_axis i, ite_true]

/-- For every blocked row of `O, Z, D` a colouring of the 36 other rays. -/
def rowCert : List ℕ := [939552824, 402681912, 8330043448, 671117368, 134246456, 5914124344, 7923118136, 3628150840, 77053698104, 805335096, 268464184, 7256301624, 536899640, 28728, 4840382520, 6715158584, 2420191288, 3894464568, 3357593656, 145636769848, 1746980920, 1210110008, 278508146744, 489506734136]

set_option maxRecDepth 100000 in
theorem row_check : (∀ m ∈ rowCert, m < 2 ^ 39 ∧ Free m ∧ (∀ a < 3, m.testBit a = false) ∧ ∀ b ∈ baseBits, b &&& 7 = 0 → b &&& m ≠ 0) ∧
    ∀ x y z : St, x ≠ .F → y ≠ .F → z ≠ .F → (x = .D ∨ y = .D ∨ z = .D) ∨
      (x = .O ∧ y = .O ∨ x = .O ∧ z = .O ∨ y = .O ∧ z = .O) ∨ (x = .Z ∧ y = .Z ∧ z = .Z) →
      ∃ m ∈ rowCert, stBits m 0 = x ∧ stBits m 1 = y ∧ stBits m 2 = z := by decide +kernel

/-- **Deleting the three axes**: exactly the blocked rows without `F` occur. -/
theorem central_rows : rows (orthGraph ray) baseSets axes = {r | Blocked r ∧ ∀ i, r i ≠ .F} := by
  ext r
  constructor
  · intro h
    exact ⟨(uncol_iff (frame axes_mem)).1 uncol r h, fun i => (rows_sub h i).1 (shared_axis i)⟩
  · rintro ⟨h, nF⟩
    have er : r = ![r 0, r 1, r 2] := by ext i; fin_cases i <;> rfl
    rw [er, blocked3] at h
    obtain ⟨m, hm, h0, h1, h2⟩ := row_check.2 _ _ _ (nF 0) (nF 1) (nF 2) h
    obtain ⟨lt, f, n, hh⟩ := row_check.1 m hm
    have off : ∀ i, e i ∉ ofBits m := fun i hi => by
      have h' : m.testBit (code (e i)) = true := hi
      rw [code_e, n _ i.isLt] at h'; simp at h'
    refine ⟨ofBits m, ⟨?_, fun v hv w hw a => f.indep v hv w hw (orthGraph_adj_iff.1 a), ?_⟩, ?_⟩
    · rintro v hv ⟨i, rfl⟩; exact off i (axes_eq i ▸ hv)
    · rintro _ ⟨b, hb, rfl⟩ o
      obtain ⟨j, hj⟩ := hit_iff_and.1 (hh _ (bmask_mem hb) (by
        by_contra z
        have seven : bmask axes = 7 := by decide +kernel
        rw [← seven] at z
        obtain ⟨k, hk⟩ := hit_iff_and.1 z
        obtain ⟨l, hl⟩ := (bmask_bit axes (b k)).1 hk
        exact o _ ⟨k, rfl⟩ ⟨l, hl⟩))
      exact ⟨_, ⟨j, rfl⟩, hj⟩
    · funext i
      rw [state_bits lt]
      fin_cases i
      exacts [h0.symm, h1.symm, h2.symm]

/-- There are 24 of them. -/
theorem central_count : (rows (orthGraph ray) baseSets axes).ncard = 24 := by
  classical
  rw [central_rows]
  have e : {r : Fin 3 → St | Blocked r ∧ ∀ i, r i ≠ .F} = ((Finset.univ.filter fun x : St × St × St =>
      ((x.1 = .D ∨ x.2.1 = .D ∨ x.2.2 = .D) ∨ (x.1 = .O ∧ x.2.1 = .O ∨ x.1 = .O ∧ x.2.2 = .O ∨ x.2.1 = .O ∧ x.2.2 = .O) ∨
        (x.1 = .Z ∧ x.2.1 = .Z ∧ x.2.2 = .Z)) ∧ x.1 ≠ .F ∧ x.2.1 ≠ .F ∧ x.2.2 ≠ .F).image
      (fun x => ![x.1, x.2.1, x.2.2]) : Finset (Fin 3 → St)) := by
    ext r
    have er : r = ![r 0, r 1, r 2] := by ext i; fin_cases i <;> rfl
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, n⟩
      rw [er, blocked3] at h
      exact ⟨(r 0, r 1, r 2), ⟨h, n 0, n 1, n 2⟩, er.symm⟩
    · rintro ⟨⟨x, y, z⟩, ⟨h, n1, n2, n3⟩, rfl⟩
      exact ⟨(blocked3 x y z).2 h, fun i => by fin_cases i; exacts [n1, n2, n3]⟩
  rw [e, Set.ncard_coe_finset, Finset.card_image_of_injective]
  · rfl
  · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp at h0 h1 h2
    rw [h0, h1, h2]

/-- Six bases remain. -/
theorem six_left : (bases.filter fun b => decide (∀ i j, b i ≠ e j)).length = 6 := by decide +kernel

end CubicSystem
