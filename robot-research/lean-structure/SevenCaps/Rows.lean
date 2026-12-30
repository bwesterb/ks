import SevenCaps.Vertex
import SevenCaps.Chord

/-!
# One base, one row of the certificate

Half widths of the table and the plans at three vertices give a bound for the measure of a gap (`gap_measure`) and pieces for
the transport lemma (`row_pieces`), both with the weighted average of the values at the vertices.
-/

open MeasureTheory Metric Set Real CapCircles

namespace SevenCaps

variable {X : ℕ → ℝ} {u : ℝ → AddCircle Per} {loc : AddCircle Per → ℝ} {z : ℕ → ℝ}
  {gap : ℝ → ℝ → Set (AddCircle Per)}

theorem Per_pos : (0 : ℝ) < Per := by unfold Per; norm_num
theorem W_cast : ((W : ℕ) : ℝ) = Per := by unfold W Per; norm_num

/-- The gap on circle number `h`. -/
def gapAt (gap : ℝ → ℝ → Set (AddCircle Per)) (h : ℕ) : Set (AddCircle Per) := gap (latCos h) (latSin h)

namespace Config
variable (H : Config X u loc z gap)
include H

theorem far {i j : ℕ} (hij : i < j) (hj : j ≤ 3) : Per / 4 ≤ z j - z i := by
  have h0 := H.step 0 (by norm_num); have h1 := H.step 1 (by norm_num); have h2 := H.step 2 (by norm_num)
  norm_num at h0 h1 h2
  have := Per_pos
  interval_cases j <;> interval_cases i <;> linarith [h0.1, h1.1, h2.1]

/-- Two half widths used together do not overlap. -/
theorem sum_le {h i j : ℕ} (hij : i < j) (hj : j ≤ 3) (hne : j ≠ i + 3) {a b : ℝ} (ha : HalfOK h (X i) a)
    (hb : HalfOK h (X j) b) (hs : (0 < a ∧ 0 < b) ∨ (4 * a ≤ Per ∧ 4 * b ≤ Per)) : a + b ≤ z j - z i := by
  have hD := H.far hij hj
  have hs' : (0 < a ∧ 0 < b) ∨ a + b ≤ Per / 4 := by
    rcases hs with h | ⟨h1, h2⟩
    · exact Or.inl h
    · rcases ha.1.eq_or_lt with h | h
      · right; linarith
      · rcases hb.1.eq_or_lt with h' | h'
        · right; linarith
        · exact Or.inl ⟨h, h'⟩
  rcases hs' with ⟨h1, h2⟩ | h1
  · by_contra hcon
    push Not at hcon
    have hP := Per_pos
    set r := max (z i) (z j - b) with hr
    have n1 : |r - z i| ≤ a := by
      rw [abs_of_nonneg (by linarith [le_max_left (z i) (z j - b)])]
      rw [sub_le_iff_le_add]; exact max_le (by linarith) (by linarith)
    have n2 : |r - z j| ≤ b := by
      rw [abs_sub_comm, abs_of_nonneg (by
        have : r ≤ z j := max_le (by linarith) (by linarith)
        linarith)]
      linarith [le_max_right (z i) (z j - b)]
    exact H.excl _ _ r (lat_sq h) i j hij hj hne (ha.near h1 n1) (hb.near h2 n2)
  · linarith

/-- The gap keeps its distance from the rays. -/
theorem gap_far {h k : ℕ} (hk : k ≤ 3) {a : ℝ} (ha : HalfOK h (X k) a) {y : AddCircle Per} (hy : y ∈ gapAt gap h) :
    a ≤ |loc y - z k| := by
  by_contra hcon
  push Not at hcon
  exact H.gap_sub _ _ (lat_sq h) y hy k hk (ha.near (lt_of_le_of_lt (abs_nonneg _) hcon) hcon.le)

theorem gap_Icc {h i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3) {a b : ℝ} (ha : HalfOK h (X i) a) (hb : HalfOK h (X j) b)
    {y : AddCircle Per} (hy : y ∈ gapAt gap h) (hz : loc y ∈ Icc (z i) (z j)) : loc y ∈ Icc (z i + a) (z j - b) := by
  have h1 := H.gap_far hi ha hy
  have h2 := H.gap_far hj hb hy
  rw [abs_of_nonneg (by linarith [hz.1])] at h1
  rw [abs_sub_comm, abs_of_nonneg (by linarith [hz.2])] at h2
  exact ⟨by linarith, by linarith⟩

theorem same_place {r : ℝ} {y : AddCircle Per} (h : u r = y) : ∃ n : ℤ, r = loc y + n * Per := by
  have hper : ∀ (n : ℤ) (r : ℝ), u (r + n * Per) = u r := by
    intro n r
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [← ih, ← H.chart.period (r + ((n : ℤ) : ℝ) * Per)]; congr 1; push_cast; ring
    | pred n ih => rw [← ih, ← H.chart.period (r + ((-n - 1 : ℤ) : ℝ) * Per)]; congr 1; push_cast; ring
  refine ⟨toIocDiv Per_pos 0 r, ?_⟩
  have e := toIocMod_add_toIocDiv_zsmul Per_pos 0 r
  rw [zsmul_eq_mul] at e
  have hm := toIocMod_mem_Ioc Per_pos 0 r
  rw [zero_add] at hm
  have h2 : u (toIocMod Per_pos 0 r) = y := by rw [← h, ← hper (toIocDiv Per_pos 0 r), e]
  rw [← h2, H.chart.right _ hm, e]

/-- **Single circles.**  The gap has measure at most `Per - 2 (a₀ + a₁ + a₂)`. -/
theorem gap_measure {h : ℕ} {a : ℕ → ℝ} (ha : ∀ k < 3, HalfOK h (X k) (a k)) :
    volume.real (gapAt gap h) ≤ Per - 2 * (a 0 + a 1 + a 2) := by
  classical
  let B : ℕ → Set (AddCircle Per) := fun k => if 0 < a k then closedBall (u (z k)) (a k) else ∅
  have mB : ∀ k, MeasurableSet (B k) := fun k => by
    simp only [B]; split_ifs
    exacts [measurableSet_closedBall, .empty]
  have vB : ∀ k < 3, volume.real (B k) = 2 * a k := fun k hk => by
    obtain ⟨h1, h2, _⟩ := ha k hk
    simp only [B]; split_ifs with h
    · rw [measureReal_def, AddCircle.volume_closedBall, min_eq_right h2, ENNReal.toReal_ofReal (by linarith)]
    · have : a k = 0 := le_antisymm (not_lt.1 h) h1
      rw [this]; simp
  have near : ∀ k < 3, ∀ y ∈ B k, 1 < 2 * scal (latCos h) (latSin h) (X k) (loc y) (z k) ^ 2 := fun k hk y hy => by
    simp only [B] at hy; split_ifs at hy with hpos
    · obtain ⟨r, hr, hd⟩ := H.chart.lift (z k) y (a k) (by rw [dist_comm]; exact hy)
      have := (ha k hk).near hpos (r := r) (z := z k) (by rwa [abs_sub_comm])
      obtain ⟨n, hn⟩ := H.same_place hr
      have e : scal (latCos h) (latSin h) (X k) r (z k) = scal (latCos h) (latSin h) (X k) (loc y) (z k) := by
        unfold scal
        rw [hn, show rad (loc y + n * Per - z k) = rad (loc y - z k) + n * (2 * π) by
          unfold rad Per; field_simp; ring, Real.cos_add_int_mul_two_pi]
      rwa [e] at this
    · exact hy.elim
  have disj : ∀ i j, i < j → j < 3 → Disjoint (B i) (B j) := fun i j hij hj => by
    rw [Set.disjoint_left]
    intro y h1 h2
    exact H.excl _ _ _ (lat_sq h) i j hij (by omega) (by omega) (near i (by omega) y h1) (near j hj y h2)
  have hU : volume.real (B 0 ∪ B 1 ∪ B 2) = 2 * (a 0 + a 1 + a 2) := by
    rw [measureReal_union (Set.disjoint_union_left.2 ⟨disj 0 2 (by norm_num) (by norm_num), disj 1 2 (by norm_num) (by norm_num)⟩)
      (mB 2), measureReal_union (disj 0 1 (by norm_num) (by norm_num)) (mB 1), vB 0 (by norm_num), vB 1 (by norm_num),
      vB 2 (by norm_num)]
    ring
  have hc := measureReal_add_measureReal_compl (μ := (volume : Measure (AddCircle Per))) (((mB 0).union (mB 1)).union (mB 2))
  have hT : volume.real (univ : Set (AddCircle Per)) = Per := by
    rw [measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal Per_pos.le]
  rw [hT, hU] at hc
  have hsub : gapAt gap h ⊆ (B 0 ∪ B 1 ∪ B 2)ᶜ := by
    rintro y hy ((hb | hb) | hb)
    · exact H.gap_sub _ _ (lat_sq h) y hy 0 (by norm_num) (near 0 (by norm_num) y hb)
    · exact H.gap_sub _ _ (lat_sq h) y hy 1 (by norm_num) (near 1 (by norm_num) y hb)
    · exact H.gap_sub _ _ (lat_sq h) y hy 2 (by norm_num) (near 2 (by norm_num) y hb)
  have := measureReal_mono (μ := (volume : Measure (AddCircle Per))) hsub (measure_ne_top _ _)
  linarith

end Config

/-! ### Averages over the vertices -/

section Avg
variable {l : Fin 3 → ℝ} (hl : IsWeight l)
include hl

theorem sep_avg {a b : Fin 3 → ℕ} (h : ∀ v, sep (a v) (b v) = true) :
    (0 < avg l (fun v => a v) ∧ 0 < avg l (fun v => b v)) ∨
      (4 * avg l (fun v => a v) ≤ Per ∧ 4 * avg l (fun v => b v) ≤ Per) := by
  have hs : ∀ v, (1 ≤ a v ∧ 1 ≤ b v) ∨ (4 * a v ≤ W ∧ 4 * b v ≤ W) := fun v => by
    have := h v
    unfold sep at this
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at this
    rcases this with h | h
    · exact Or.inl ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩
    · exact Or.inr ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩
  have pos : ∀ (f : Fin 3 → ℕ) (v : Fin 3), 0 < l v → 1 ≤ f v → 0 < avg l (fun v => f v) := by
    intro f v hv hf
    have hf' : (0 : ℝ) < f v := by exact_mod_cast hf
    have h1 := mul_pos hv hf'
    have h2 : ∀ w, 0 ≤ l w * f w := fun w => mul_nonneg (hl.nonneg w) (Nat.cast_nonneg _)
    have a0 := h2 0; have a1 := h2 1; have a2 := h2 2
    unfold avg
    fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h1 <;> linarith
  by_cases hc : ∃ v, 0 < l v ∧ 1 ≤ a v ∧ 1 ≤ b v
  · obtain ⟨v, h1, h2, h3⟩ := hc
    exact Or.inl ⟨pos a v h1 h2, pos b v h1 h3⟩
  · push Not at hc
    have q : ∀ v, l v * (4 * a v) ≤ l v * Per ∧ l v * (4 * b v) ≤ l v * Per := fun v => by
      rcases (hl.nonneg v).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · rcases hs v with h1 | h1
        · exact absurd h1.2 (by have := hc v h0 h1.1; omega)
        · rw [← W_cast]
          exact ⟨mul_le_mul_of_nonneg_left (by exact_mod_cast h1.1) h0.le,
            mul_le_mul_of_nonneg_left (by exact_mod_cast h1.2) h0.le⟩
    have e : Per = l 0 * Per + l 1 * Per + l 2 * Per := by rw [← add_mul, ← add_mul, hl.sum, one_mul]
    right
    unfold avg
    constructor
    · rw [e]; linarith [(q 0).1, (q 1).1, (q 2).1]
    · rw [e]; linarith [(q 0).2, (q 1).2, (q 2).2]

theorem spacing_avg {X : ℕ → ℝ} {u loc z gap} (H : Config X u loc z gap) {r s i j q : ℕ} (hij : i < j) (hj : j ≤ 3)
    (hne : j ≠ i + 3) {oi oj hi hj' Lc : Fin 3 → ℕ} (h1 : HalfOK r (X i) (avg l fun v => oi v))
    (h2 : HalfOK r (X j) (avg l fun v => oj v)) (h3 : HalfOK s (X i) (avg l fun v => hi v))
    (h4 : HalfOK s (X j) (avg l fun v => hj' v)) (hL : avg l (fun v => Lc v) ≤ z j - z i)
    (hq : ∀ v, spacingOK q (oi v) (oj v) (hi v) (hj' v) = true) :
    avg l (fun v => (spacing q (oi v) (oj v) (hi v) (hj' v) (Lc v) : ℕ)) ≤ z j - z i := by
  match q, hq with
  | 0, _ => exact hL
  | 1, hq =>
    have := H.sum_le hij hj hne h1 h2 (sep_avg hl hq)
    rw [← avg_add] at this
    simpa only [spacing, Nat.cast_add] using this
  | q + 2, hq =>
    have := H.sum_le hij hj hne h3 h4 (sep_avg hl hq)
    rw [← avg_add] at this
    simpa only [spacing, Nat.cast_add] using this

open Classical in
/-- **One interval, averaged.** -/
theorem slot_avg {d m f c : ℕ} (hm : 4 ≤ m) {oi oj hi hj Lc : Fin 3 → ℕ} {D : ℝ}
    (h : ∀ v, comp d m f (oi v) (oj v) (hi v) (hj v) (Lc v) c < 2 * LIM)
    (hD : (∀ v, spacingOK (c % 3) (oi v) (oj v) (hi v) (hj v) = true) →
      avg l (fun v => (spacing (c % 3) (oi v) (oj v) (hi v) (hj v) (Lc v) : ℕ)) ≤ D) :
    ∃ L C : ℝ, L ≤ D ∧ (∃ s e p q g g', Slot (d : ℝ) (m / 4) (c / 3 % 4 < 2) (c / 12 % 3) (c / 36)
      (avg l fun v => oi v) (avg l fun v => oj v) (avg l fun v => hi v) (avg l fun v => hj v) L s e p q g g' C) ∧
      4 * m * (C + if c / 3 % 4 < 2 then D - L else 0) + 3 * OFF ≤
        avg l (fun v => (comp d m f (oi v) (oj v) (hi v) (hj v) (Lc v) c : ℕ)) + 4 * m * D * f := by
  have h' := fun v => comp_sound hm (h v)
  have hD := hD fun v => (h' v).1
  choose h1 s e p q g g' C h2 h3 h4 using h'
  set L := avg l (fun v => (spacing (c % 3) (oi v) (oj v) (hi v) (hj v) (Lc v) : ℕ)) with hL
  refine ⟨L, avg l C, hD, ⟨_, _, _, _, _, _, Slot.comb hl h2⟩, ?_⟩
  have h5 := avg_mono hl h3
  have e1 : avg l (fun v => 4 * (m : ℝ) * C v - 4 * m * (spacing (c % 3) (oi v) (oj v) (hi v) (hj v) (Lc v) : ℕ) * f +
      3 * OFF) = 4 * m * avg l C - 4 * m * L * f + 3 * OFF := by
    rw [hL]; unfold avg; linear_combination (3 * (OFF : ℝ)) * hl.sum
  rw [e1] at h5
  have hm0 : (0 : ℝ) ≤ 4 * m := by positivity
  have h6 : 4 * (m : ℝ) * (if c / 3 % 4 < 2 then D - L else 0) ≤ 4 * m * ((D - L) * f) := by
    apply mul_le_mul_of_nonneg_left _ hm0
    split_ifs with hf
    · rw [h4 0 hf]; simp
    · exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  linarith

end Avg

/-- Three values of a function on numbers. -/
def pick {α : Type*} (a b c : α) : ℕ → α
  | 0 => a
  | 1 => b
  | _ => c

theorem joinOK_iff {c c' : ℕ} (h : joinOK c c' = true) : c / 36 = 2 ↔ c' / 12 % 3 = 2 := by
  unfold joinOK at h
  have h := eq_of_beq h
  constructor
  · intro h1
    rw [h1] at h
    exact Nat.eq_of_beq_eq_true (h.symm.trans rfl)
  · intro h1
    rw [h1] at h
    exact Nat.eq_of_beq_eq_true (h.trans rfl)

theorem endsOK_iff {c c' : ℕ} (h : endsOK c c' = true) : c / 12 % 3 ≠ 2 ∧ c' / 36 ≠ 2 := by
  unfold endsOK at h
  rw [Bool.and_eq_true] at h
  exact ⟨fun h1 => by rw [h1] at h; exact absurd h.1 (by decide), fun h1 => by rw [h1] at h; exact absurd h.2 (by decide)⟩

theorem Trim.zero {δ o m g : ℝ} {t : ℕ} (h : Trim δ t o m g) (ht : t = 2) : o = 0 := by
  rcases h with h | h | h
  · omega
  · omega
  · exact h.2.1

/-- What a row needs to know about one circle: safe half widths of the three rays. -/
structure Arcs (X : ℕ → ℝ) (h : ℕ) (a₀ a₁ a₂ : ℝ) : Prop where
  h₀ : HalfOK h (X 0) a₀
  h₁ : HalfOK h (X 1) a₁
  h₂ : HalfOK h (X 2) a₂

section Row
variable {l : Fin 3 → ℝ} (hl : IsWeight l) (H : Config X u loc z gap) {r s d m : ℕ} (hm : 4 ≤ m)
  {o₀ o₁ o₂ h₀ h₁ h₂ L₀ L₁ L₂ : Fin 3 → ℕ}
  (ho : Arcs X r (avg l fun v => o₀ v) (avg l fun v => o₁ v) (avg l fun v => o₂ v))
  (hh : Arcs X s (avg l fun v => h₀ v) (avg l fun v => h₁ v) (avg l fun v => h₂ v))
include hl H hm ho hh

/-- The old gap cut at the first ray only, the new gap discarded. -/
theorem val₀_pieces : HasPieces volume (d : ℝ) (m / 4) (gapAt gap r) (gapAt gap s)
    (avg l (fun v => (val₀ m (o₀ v) (h₀ v + h₁ v + h₂ v) : ℕ)) / m ^ 2) := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hP := Per_pos
  obtain ⟨p1, p2, _⟩ := ho.h₀
  set O := avg l fun v => (o₀ v : ℝ) with hO
  have hG := H.gap_measure (h := s) (a := pick (avg l fun v => (h₀ v : ℝ)) (avg l fun v => (h₁ v : ℝ)) (avg l fun v => (h₂ v : ℝ))) (fun k hk => by
    interval_cases k
    exacts [hh.h₀, hh.h₁, hh.h₂])
  simp only [pick] at hG
  have pc := H.chart.isPiece_interval (a := O) (b := Per - O) (c := Per) (e := Per) (s := Per) (s' := Per) (m := O)
    (m' := O) (x := 0) (x' := 0) (δ := d) (lam := m / 4) (g := 0) (g' := 0) (t := 0) (t' := 0) (by linarith)
    (Nat.cast_nonneg d) p1 (by linarith) le_rfl le_rfl (by linarith) le_rfl le_rfl le_rfl
    (fun h => absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _)) le_rfl le_rfl
    (by simp) (by simp)
  have pd := isPiece_discard (μ := (volume : Measure (AddCircle Per))) (δ := (d : ℝ)) (lam := m / 4) (gapAt gap s)
  refine ⟨2, pick (loc ⁻¹' Icc O (Per - O)) ∅ ∅, pick (loc ⁻¹' Icc Per Per) (gapAt gap s) ∅,
    pick (Chart.freeEnd loc 0 O (O) ∪ Chart.freeEnd loc 0 (O) (Per - O)) ∅ ∅,
    pick (Chart.trimEnd loc 0 (O + 0) (O - d) ∪ Chart.trimEnd loc 0 (O + d) (Per - O - 0)) ∅ ∅,
    pick (Per - O - O + (Per - Per - (Per - Per) - (0 + 0)) / ((m : ℝ) / 4)) (volume.real (gapAt gap s) / ((m : ℝ) / 4)) 0,
    ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · intro y hy
    refine ⟨0, by norm_num, ?_⟩
    have a1 := H.gap_Icc (i := 0) (j := 3) (by norm_num) (by norm_num) ho.h₀ (by rw [H.X_three]; exact ho.h₀) hy
      (by rw [H.z_zero, H.z_three]; exact ⟨(H.chart.mem y).1.le, (H.chart.mem y).2⟩)
    rw [H.z_zero, H.z_three, zero_add] at a1
    exact a1
  · intro y hy
    exact ⟨1, by norm_num, hy⟩
  · intro k hk y hy
    interval_cases k
    · exact absurd hy (by simp [pick, Chart.trimEnd])
    · exact absurd hy (by simp [pick])
  rotate_left
  · intro k hk
    interval_cases k
    · exact pc
    · exact pd
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pick]
    have h1 : ∀ v, (m : ℝ) ^ 2 * (Per - 2 * o₀ v) + 4 * m * (Per - 2 * (h₀ v + h₁ v + h₂ v)) ≤
        (val₀ m (o₀ v) (h₀ v + h₁ v + h₂ v) : ℕ) := fun v => by
      unfold val₀
      have a1 := cast_sub_ge W (2 * o₀ v)
      have a2 := cast_sub_ge W (2 * (h₀ v + h₁ v + h₂ v))
      rw [W_cast] at a1 a2
      push_cast at a1 a2 ⊢
      have := mul_le_mul_of_nonneg_left a1 (mul_nonneg hm0.le hm0.le)
      have := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 4 * m)
      linarith
    have h2 := avg_mono hl h1
    have e : avg l (fun v => (m : ℝ) ^ 2 * (Per - 2 * o₀ v) + 4 * m * (Per - 2 * (h₀ v + h₁ v + h₂ v))) =
        m ^ 2 * (Per - 2 * O) + 4 * m * (Per - 2 * (avg l (fun v => (h₀ v : ℝ)) + avg l (fun v => (h₁ v : ℝ)) +
          avg l (fun v => (h₂ v : ℝ)))) := by
      rw [hO]; unfold avg; linear_combination ((m : ℝ) ^ 2 * Per + 4 * m * Per) * hl.sum
    rw [e] at h2
    rw [le_div_iff₀ (by positivity)]
    have e2 : (Per - O - O + (Per - Per - (Per - Per) - (0 + 0)) / ((m : ℝ) / 4) +
        volume.real (gapAt gap s) / ((m : ℝ) / 4)) * m ^ 2 =
        m ^ 2 * (Per - 2 * O) + 4 * m * volume.real (gapAt gap s) := by field_simp; ring
    rw [e2]
    have := mul_le_mul_of_nonneg_left hG (by linarith : (0 : ℝ) ≤ 4 * m)
    linarith

theorem val₁_pieces (hv : ∀ v, val₁ d m (o₀ v) (h₀ v + h₁ v + h₂ v) < 2 * LIM) :
    HasPieces volume (d : ℝ) (m / 4) (gapAt gap r) (gapAt gap s)
      (avg l (fun v => (val₁ d m (o₀ v) (h₀ v + h₁ v + h₂ v) : ℕ)) / m ^ 2) := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hP := Per_pos
  obtain ⟨p1, p2, _⟩ := ho.h₀
  set O := avg l fun v => (o₀ v : ℝ) with hO
  have hG := H.gap_measure (h := s) (a := pick (avg l fun v => (h₀ v : ℝ)) (avg l fun v => (h₁ v : ℝ)) (avg l fun v => (h₂ v : ℝ))) (fun k hk => by
    interval_cases k
    exacts [hh.h₀, hh.h₁, hh.h₂])
  simp only [pick] at hG
  have ok := fun v => cond_ok (hv v)
  have hd : 2 * O + 2 * d ≤ Per := by
    have h1 : ∀ v, 2 * (o₀ v : ℝ) + 2 * d ≤ Per := fun v => by
      rw [← W_cast]; exact_mod_cast Nat.le_of_ble_eq_true (ok v).1
    have h2 := avg_mono hl h1
    rw [avg_const hl] at h2
    have e : avg l (fun v => 2 * (o₀ v : ℝ) + 2 * d) = 2 * O + 2 * d := by
      rw [hO]; unfold avg; linear_combination (2 * (d : ℝ)) * hl.sum
    rwa [e] at h2
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have pc := H.chart.isPiece_interval (a := O) (b := Per - O) (c := Per) (e := Per) (s := Per) (s' := Per)
    (m := Per - O) (m' := Per - O) (x := d) (x' := 0) (δ := d) (lam := m / 4) (g := Per - 2 * O - 2 * d) (g' := 0)
    (t := 1) (t' := 0) (by linarith)
    (Nat.cast_nonneg d) p1 (by linarith) (by linarith) le_rfl le_rfl le_rfl le_rfl le_rfl
    (fun h => absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _)) hd0 le_rfl
    (by norm_num; constructor <;> linarith) (by simp)
  have pd := isPiece_discard (μ := (volume : Measure (AddCircle Per))) (δ := (d : ℝ)) (lam := m / 4) (gapAt gap s)
  refine ⟨2, pick (loc ⁻¹' Icc O (Per - O)) ∅ ∅, pick (loc ⁻¹' Icc Per Per) (gapAt gap s) ∅,
    pick (Chart.freeEnd loc 1 O (Per - O) ∪ Chart.freeEnd loc 0 (Per - O) (Per - O)) ∅ ∅,
    pick (Chart.trimEnd loc 1 (O + d) (Per - O - d) ∪ Chart.trimEnd loc 0 (Per - O + d) (Per - O - 0)) ∅ ∅,
    pick (Per - O - O + (Per - Per - (Per - Per) - ((Per - 2 * O - 2 * d) + 0)) / ((m : ℝ) / 4)) (volume.real (gapAt gap s) / ((m : ℝ) / 4)) 0,
    ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · intro y hy
    refine ⟨0, by norm_num, ?_⟩
    have a1 := H.gap_Icc (i := 0) (j := 3) (by norm_num) (by norm_num) ho.h₀ (by rw [H.X_three]; exact ho.h₀) hy
      (by rw [H.z_zero, H.z_three]; exact ⟨(H.chart.mem y).1.le, (H.chart.mem y).2⟩)
    rw [H.z_zero, H.z_three, zero_add] at a1
    exact a1
  · intro y hy
    exact ⟨1, by norm_num, hy⟩
  · intro k hk y hy y' hy'
    interval_cases k
    · refine ⟨0, by norm_num, Or.inl ?_⟩
      rcases hy with hy | hy
      · have hy : O + d < loc y ∧ loc y ≤ Per - O - d := hy
        have hdd : dist y y' ≤ d := by rw [dist_comm]; exact hy'
        have := abs_le.1 (H.chart.loc_near hdd (by linarith) (by linarith))
        change O ≤ loc y' ∧ loc y' ≤ Per - O
        exact ⟨by linarith, by linarith⟩
      · exact absurd hy (by simp [Chart.trimEnd])
    · exact absurd hy (by simp [pick])
  rotate_left
  · intro k hk
    interval_cases k
    · exact pc
    · exact pd
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pick]
    have h1 : ∀ v, (m : ℝ) ^ 2 * (Per - 2 * o₀ v) + 4 * m * (Per - 2 * (h₀ v + h₁ v + h₂ v)) -
        4 * m * (Per - 2 * o₀ v - 2 * d) ≤
        (val₁ d m (o₀ v) (h₀ v + h₁ v + h₂ v) : ℕ) := fun v => by
      have e0 : val₁ d m (o₀ v) (h₀ v + h₁ v + h₂ v) = _ := (ok v).2
      rw [e0]
      have a0 := cast_sub_ge (val₀ m (o₀ v) (h₀ v + h₁ v + h₂ v)) (4 * m * (W - 2 * o₀ v - 2 * d))
      have a1 := cast_sub_ge W (2 * o₀ v)
      have a2 := cast_sub_ge W (2 * (h₀ v + h₁ v + h₂ v))
      have hw := Nat.le_of_ble_eq_true (ok v).1
      have a3 : ((W - 2 * o₀ v - 2 * d : ℕ) : ℝ) = Per - 2 * o₀ v - 2 * d := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), W_cast]; push_cast; ring
      unfold val₀ at a0 ⊢
      rw [W_cast] at a1 a2
      push_cast at a0 a1 a2 ⊢
      rw [a3] at a0
      have := mul_le_mul_of_nonneg_left a1 (mul_nonneg hm0.le hm0.le)
      have := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 4 * m)
      linarith
    have h2 := avg_mono hl h1
    have e : avg l (fun v => (m : ℝ) ^ 2 * (Per - 2 * o₀ v) + 4 * m * (Per - 2 * (h₀ v + h₁ v + h₂ v)) -
        4 * m * (Per - 2 * o₀ v - 2 * d)) =
        m ^ 2 * (Per - 2 * O) + 4 * m * (Per - 2 * (avg l (fun v => (h₀ v : ℝ)) + avg l (fun v => (h₁ v : ℝ)) +
          avg l (fun v => (h₂ v : ℝ)))) - 4 * m * (Per - 2 * O - 2 * d) := by
      rw [hO]; unfold avg; linear_combination ((m : ℝ) ^ 2 * Per + 4 * m * Per - 4 * m * (Per - 2 * d)) * hl.sum
    rw [e] at h2
    rw [le_div_iff₀ (by positivity)]
    have e2 : (Per - O - O + (Per - Per - (Per - Per) - (Per - 2 * O - 2 * d + 0)) / ((m : ℝ) / 4) +
        volume.real (gapAt gap s) / ((m : ℝ) / 4)) * m ^ 2 =
        m ^ 2 * (Per - 2 * O) + 4 * m * volume.real (gapAt gap s) - 4 * m * (Per - 2 * O - 2 * d) := by
      field_simp; ring
    rw [e2]
    have := mul_le_mul_of_nonneg_left hG (by linarith : (0 : ℝ) ≤ 4 * m)
    linarith

theorem val₂_pieces {f c₀ c₁ : ℕ} (hL₀ : avg l (fun v => (L₀ v : ℝ)) ≤ z 1 - z 0)
    (hL₁ : avg l (fun v => (L₁ v : ℝ)) ≤ z 3 - z 1)
    (hv : ∀ v, val₂ d m (o₀ v) (o₁ v) (h₀ v) (h₁ v) (L₀ v) (L₁ v) c₀ c₁ f < LIM) :
    HasPieces volume (d : ℝ) (m / 4) (gapAt gap r) (gapAt gap s)
      (avg l (fun v => (val₂ d m (o₀ v) (o₁ v) (h₀ v) (h₁ v) (L₀ v) (L₁ v) c₀ c₁ f : ℕ)) / m ^ 2) := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hP := Per_pos
  have ok := fun v => cond_ok (lt_of_lt_of_le (hv v) (by omega))
  have ok1 := (ok 0).1
  rw [Bool.and_eq_true] at ok1
  have sm : ∀ v, _ < LIM := fun v => by
    have := hv v
    unfold val₂ at this
    rw [(ok v).2] at this
    exact this
  have hO : OFF * 100 < LIM := by unfold OFF LIM; norm_num
  have x3 : HalfOK r (X 3) (avg l fun v => (o₀ v : ℝ)) := by rw [H.X_three]; exact ho.h₀
  have x3' : HalfOK s (X 3) (avg l fun v => (h₀ v : ℝ)) := by rw [H.X_three]; exact hh.h₀
  obtain ⟨M₀, C₀, k1, k2, k3⟩ := slot_avg hl hm (d := d) (f := f) (c := c₀) (oi := o₀) (oj := o₁) (hi := h₀) (hj := h₁)
    (Lc := L₀) (D := z 1 - z 0) (fun v => by have := sm v; omega)
    (spacing_avg hl H (by norm_num) (by norm_num) (by norm_num) ho.h₀ ho.h₁ hh.h₀ hh.h₁ hL₀)
  obtain ⟨M₁, C₁, n1, n2, n3⟩ := slot_avg hl hm (d := d) (f := f) (c := c₁) (oi := o₁) (oj := o₀) (hi := h₁) (hj := h₀)
    (Lc := L₁) (D := z 3 - z 1) (fun v => by have := sm v; omega)
    (spacing_avg hl H (by norm_num) (by norm_num) (by norm_num) ho.h₁ x3 hh.h₁ x3' hL₁)
  have hj := joinOK_iff ok1.1
  have he := endsOK_iff ok1.2
  classical
  have ch := chain H.chart (δ := d) (lam := m / 4) (Nat.cast_nonneg d) (by linarith) 2 (z := pick (z 0) (z 1) (z 3))
    H.z_zero H.z_three (fun k hk => by
      interval_cases k
      · have := H.far (i := 0) (j := 1) (by norm_num) (by norm_num); change z 0 ≤ z 1; linarith
      · have := H.far (i := 1) (j := 3) (by norm_num) (by norm_num); change z 1 ≤ z 3; linarith)
    (free := pick (c₀ / 3 % 4 < 2) (c₁ / 3 % 4 < 2) False) (bl := pick (c₀ / 12 % 3) (c₁ / 12 % 3) 0)
    (br := pick (c₀ / 36) (c₁ / 36) 0)
    (oi := pick (avg l fun v => (o₀ v : ℝ)) (avg l fun v => (o₁ v : ℝ)) 0)
    (oj := pick (avg l fun v => (o₁ v : ℝ)) (avg l fun v => (o₀ v : ℝ)) 0)
    (hi := pick (avg l fun v => (h₀ v : ℝ)) (avg l fun v => (h₁ v : ℝ)) 0)
    (hj := pick (avg l fun v => (h₁ v : ℝ)) (avg l fun v => (h₀ v : ℝ)) 0)
    (L := pick M₀ M₁ 0) (c := pick C₀ C₁ 0)
    (fun k hk => by interval_cases k; exacts [k2, n2])
    (fun k hk => by interval_cases k; exacts [k1, n1])
    (fun k hk => by interval_cases k; exacts [ho.h₀.1, ho.h₁.1])
    (fun k hk => by interval_cases k; exacts [ho.h₁.1, ho.h₀.1])
    (fun k hk => by
      obtain ⟨_, _, _, _, _, _, k2⟩ := k2
      obtain ⟨_, _, _, _, _, _, n2⟩ := n2
      interval_cases k
      exacts [⟨k2.trimL.zero, k2.trimR.zero⟩, ⟨n2.trimL.zero, n2.trimR.zero⟩])
    (fun k hk => by obtain rfl : k = 0 := by omega
                    exact hj)
    he.1 he.2 (G := gapAt gap r) (G' := gapAt gap s)
    (fun y hy k hk => by
      interval_cases k
      · exact H.gap_Icc (i := 0) (j := 1) (by norm_num) (by norm_num) ho.h₀ ho.h₁ hy
      · exact H.gap_Icc (i := 1) (j := 3) (by norm_num) (by norm_num) ho.h₁ x3 hy)
    (fun y hy k hk => by
      interval_cases k
      · exact H.gap_Icc (i := 0) (j := 1) (by norm_num) (by norm_num) hh.h₀ hh.h₁ hy
      · exact H.gap_Icc (i := 1) (j := 3) (by norm_num) (by norm_num) hh.h₁ x3' hy)
  refine ch.mono ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pick]
  set K₀ := (C₀ + if c₀ / 3 % 4 < 2 then z 1 - z 0 - M₀ else 0) with hK₀
  set K₁ := (C₁ + if c₁ / 3 % 4 < 2 then z 3 - z 1 - M₁ else 0) with hK₁
  have h1 : ∀ v, (m : ℝ) ^ 2 * (Per - 2 * (o₀ v + o₁ v)) + 4 * m * Per * f +
      ((comp d m f (o₀ v) (o₁ v) (h₀ v) (h₁ v) (L₀ v) c₀ : ℕ) + (comp d m f (o₁ v) (o₀ v) (h₁ v) (h₀ v) (L₁ v) c₁ : ℕ)) -
      6 * OFF ≤ (val₂ d m (o₀ v) (o₁ v) (h₀ v) (h₁ v) (L₀ v) (L₁ v) c₀ c₁ f : ℕ) := fun v => by
    have e0 : val₂ d m (o₀ v) (o₁ v) (h₀ v) (h₁ v) (L₀ v) (L₁ v) c₀ c₁ f = _ := (ok v).2
    rw [e0]
    refine le_trans ?_ (cast_sub_ge _ _)
    have a1 := cast_sub_ge W (2 * (o₀ v + o₁ v))
    rw [W_cast] at a1
    push_cast at a1 ⊢
    rw [W_cast]
    have := mul_le_mul_of_nonneg_left a1 (mul_nonneg hm0.le hm0.le)
    linarith
  have h2 := avg_mono hl h1
  have e : avg l (fun v => (m : ℝ) ^ 2 * (Per - 2 * (o₀ v + o₁ v)) + 4 * m * Per * f +
      ((comp d m f (o₀ v) (o₁ v) (h₀ v) (h₁ v) (L₀ v) c₀ : ℕ) + (comp d m f (o₁ v) (o₀ v) (h₁ v) (h₀ v) (L₁ v) c₁ : ℕ)) -
      6 * OFF) = m ^ 2 * (Per - 2 * (avg l (fun v => (o₀ v : ℝ)) + avg l (fun v => (o₁ v : ℝ)))) + 4 * m * Per * f +
      (avg l (fun v => ((comp d m f (o₀ v) (o₁ v) (h₀ v) (h₁ v) (L₀ v) c₀ : ℕ) : ℝ)) +
        avg l (fun v => ((comp d m f (o₁ v) (o₀ v) (h₁ v) (h₀ v) (L₁ v) c₁ : ℕ) : ℝ))) - 6 * OFF := by
    unfold avg; linear_combination ((m : ℝ) ^ 2 * Per + 4 * m * Per * f - 6 * OFF) * hl.sum
  rw [e] at h2
  rw [le_div_iff₀ (by positivity)]
  have e2 : ∀ a b a' b' : ℝ, (a - b - a' - b' + K₀ / ((m : ℝ) / 4)) * m ^ 2 = m ^ 2 * (a - b - a' - b') + 4 * m * K₀ :=
    fun a b a' b' => by field_simp
  have e3 : ∀ a b a' b' : ℝ, (a - b - a' - b' + K₁ / ((m : ℝ) / 4)) * m ^ 2 = m ^ 2 * (a - b - a' - b') + 4 * m * K₁ :=
    fun a b a' b' => by field_simp
  rw [add_mul, e2, e3]
  have hz : z 3 - z 0 = Per := by rw [H.z_three, H.z_zero, sub_zero]
  have e4 : 4 * (m : ℝ) * Per * f = 4 * m * (z 1 - z 0) * f + 4 * m * (z 3 - z 1) * f := by rw [← hz]; ring
  have e5 : (m : ℝ) ^ 2 * Per = m ^ 2 * (z 3 - z 0) := by rw [hz]
  linarith

theorem val₃_pieces {f c₀ c₁ c₂ : ℕ} (hL₀ : avg l (fun v => (L₀ v : ℝ)) ≤ z 1 - z 0)
    (hL₁ : avg l (fun v => (L₁ v : ℝ)) ≤ z 2 - z 1) (hL₂ : avg l (fun v => (L₂ v : ℝ)) ≤ z 3 - z 2)
    (hv : ∀ v, val₃ d m (o₀ v) (o₁ v) (o₂ v) (h₀ v) (h₁ v) (h₂ v) (L₀ v) (L₁ v) (L₂ v) c₀ c₁ c₂ f < LIM) :
    HasPieces volume (d : ℝ) (m / 4) (gapAt gap r) (gapAt gap s)
      (avg l (fun v => (val₃ d m (o₀ v) (o₁ v) (o₂ v) (h₀ v) (h₁ v) (h₂ v) (L₀ v) (L₁ v) (L₂ v) c₀ c₁ c₂ f : ℕ)) /
        m ^ 2) := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hP := Per_pos
  have ok := fun v => cond_ok (lt_of_lt_of_le (hv v) (by omega))
  have ok1 := (ok 0).1
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok1
  have sm : ∀ v, _ < LIM := fun v => by
    have := hv v
    unfold val₃ at this
    rw [(ok v).2] at this
    exact this
  have hO : OFF * 100 < LIM := by unfold OFF LIM; norm_num
  have x3 : HalfOK r (X 3) (avg l fun v => (o₀ v : ℝ)) := by rw [H.X_three]; exact ho.h₀
  have x3' : HalfOK s (X 3) (avg l fun v => (h₀ v : ℝ)) := by rw [H.X_three]; exact hh.h₀
  obtain ⟨M₀, C₀, k1, k2, k3⟩ := slot_avg hl hm (d := d) (f := f) (c := c₀) (oi := o₀) (oj := o₁) (hi := h₀) (hj := h₁)
    (Lc := L₀) (D := z 1 - z 0) (fun v => by have := sm v; omega)
    (spacing_avg hl H (by norm_num) (by norm_num) (by norm_num) ho.h₀ ho.h₁ hh.h₀ hh.h₁ hL₀)
  obtain ⟨M₁, C₁, n1, n2, n3⟩ := slot_avg hl hm (d := d) (f := f) (c := c₁) (oi := o₁) (oj := o₂) (hi := h₁) (hj := h₂)
    (Lc := L₁) (D := z 2 - z 1) (fun v => by have := sm v; omega)
    (spacing_avg hl H (by norm_num) (by norm_num) (by norm_num) ho.h₁ ho.h₂ hh.h₁ hh.h₂ hL₁)
  obtain ⟨M₂, C₂, p1, p2, p3⟩ := slot_avg hl hm (d := d) (f := f) (c := c₂) (oi := o₂) (oj := o₀) (hi := h₂) (hj := h₀)
    (Lc := L₂) (D := z 3 - z 2) (fun v => by have := sm v; omega)
    (spacing_avg hl H (by norm_num) (by norm_num) (by norm_num) ho.h₂ x3 hh.h₂ x3' hL₂)
  have hj := joinOK_iff ok1.1.1
  have hj' := joinOK_iff ok1.1.2
  have he := endsOK_iff ok1.2
  classical
  have ch := chain H.chart (δ := d) (lam := m / 4) (Nat.cast_nonneg d) (by linarith) 3 (z := z)
    H.z_zero H.z_three (fun k hk => by
      have := H.far (i := k) (j := k + 1) (by omega) (by omega); linarith)
    (free := pick (c₀ / 3 % 4 < 2) (c₁ / 3 % 4 < 2) (c₂ / 3 % 4 < 2))
    (bl := pick (c₀ / 12 % 3) (c₁ / 12 % 3) (c₂ / 12 % 3)) (br := pick (c₀ / 36) (c₁ / 36) (c₂ / 36))
    (oi := pick (avg l fun v => (o₀ v : ℝ)) (avg l fun v => (o₁ v : ℝ)) (avg l fun v => (o₂ v : ℝ)))
    (oj := pick (avg l fun v => (o₁ v : ℝ)) (avg l fun v => (o₂ v : ℝ)) (avg l fun v => (o₀ v : ℝ)))
    (hi := pick (avg l fun v => (h₀ v : ℝ)) (avg l fun v => (h₁ v : ℝ)) (avg l fun v => (h₂ v : ℝ)))
    (hj := pick (avg l fun v => (h₁ v : ℝ)) (avg l fun v => (h₂ v : ℝ)) (avg l fun v => (h₀ v : ℝ)))
    (L := pick M₀ M₁ M₂) (c := pick C₀ C₁ C₂)
    (fun k hk => by interval_cases k; exacts [k2, n2, p2])
    (fun k hk => by interval_cases k; exacts [k1, n1, p1])
    (fun k hk => by interval_cases k; exacts [ho.h₀.1, ho.h₁.1, ho.h₂.1])
    (fun k hk => by interval_cases k; exacts [ho.h₁.1, ho.h₂.1, ho.h₀.1])
    (fun k hk => by
      obtain ⟨_, _, _, _, _, _, k2⟩ := k2
      obtain ⟨_, _, _, _, _, _, n2⟩ := n2
      obtain ⟨_, _, _, _, _, _, p2⟩ := p2
      interval_cases k
      exacts [⟨k2.trimL.zero, k2.trimR.zero⟩, ⟨n2.trimL.zero, n2.trimR.zero⟩, ⟨p2.trimL.zero, p2.trimR.zero⟩])
    (fun k hk => by
      have : k < 2 := by omega
      interval_cases k
      exacts [hj, hj'])
    he.1 he.2 (G := gapAt gap r) (G' := gapAt gap s)
    (fun y hy k hk => by
      interval_cases k
      · exact H.gap_Icc (i := 0) (j := 1) (by norm_num) (by norm_num) ho.h₀ ho.h₁ hy
      · exact H.gap_Icc (i := 1) (j := 2) (by norm_num) (by norm_num) ho.h₁ ho.h₂ hy
      · exact H.gap_Icc (i := 2) (j := 3) (by norm_num) (by norm_num) ho.h₂ x3 hy)
    (fun y hy k hk => by
      interval_cases k
      · exact H.gap_Icc (i := 0) (j := 1) (by norm_num) (by norm_num) hh.h₀ hh.h₁ hy
      · exact H.gap_Icc (i := 1) (j := 2) (by norm_num) (by norm_num) hh.h₁ hh.h₂ hy
      · exact H.gap_Icc (i := 2) (j := 3) (by norm_num) (by norm_num) hh.h₂ x3' hy)
  refine ch.mono ?_
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pick]
  norm_num only [zero_add, Nat.reduceAdd]
  set K₀ := (C₀ + if c₀ / 3 % 4 < 2 then z 1 - z 0 - M₀ else 0) with hK₀
  set K₁ := (C₁ + if c₁ / 3 % 4 < 2 then z 2 - z 1 - M₁ else 0) with hK₁
  set K₂ := (C₂ + if c₂ / 3 % 4 < 2 then z 3 - z 2 - M₂ else 0) with hK₂
  have h1 : ∀ v, (m : ℝ) ^ 2 * (Per - 2 * (o₀ v + o₁ v + o₂ v)) + 4 * m * Per * f +
      ((comp d m f (o₀ v) (o₁ v) (h₀ v) (h₁ v) (L₀ v) c₀ : ℕ) + (comp d m f (o₁ v) (o₂ v) (h₁ v) (h₂ v) (L₁ v) c₁ : ℕ) +
        (comp d m f (o₂ v) (o₀ v) (h₂ v) (h₀ v) (L₂ v) c₂ : ℕ)) -
      9 * OFF ≤ (val₃ d m (o₀ v) (o₁ v) (o₂ v) (h₀ v) (h₁ v) (h₂ v) (L₀ v) (L₁ v) (L₂ v) c₀ c₁ c₂ f : ℕ) := fun v => by
    have e0 : val₃ d m (o₀ v) (o₁ v) (o₂ v) (h₀ v) (h₁ v) (h₂ v) (L₀ v) (L₁ v) (L₂ v) c₀ c₁ c₂ f = _ := (ok v).2
    rw [e0]
    refine le_trans ?_ (cast_sub_ge _ _)
    have a1 := cast_sub_ge W (2 * (o₀ v + o₁ v + o₂ v))
    rw [W_cast] at a1
    push_cast at a1 ⊢
    rw [W_cast]
    have := mul_le_mul_of_nonneg_left a1 (mul_nonneg hm0.le hm0.le)
    linarith
  have h2 := avg_mono hl h1
  have e : avg l (fun v => (m : ℝ) ^ 2 * (Per - 2 * (o₀ v + o₁ v + o₂ v)) + 4 * m * Per * f +
      ((comp d m f (o₀ v) (o₁ v) (h₀ v) (h₁ v) (L₀ v) c₀ : ℕ) + (comp d m f (o₁ v) (o₂ v) (h₁ v) (h₂ v) (L₁ v) c₁ : ℕ) +
        (comp d m f (o₂ v) (o₀ v) (h₂ v) (h₀ v) (L₂ v) c₂ : ℕ)) -
      9 * OFF) = m ^ 2 * (Per - 2 * (avg l (fun v => (o₀ v : ℝ)) + avg l (fun v => (o₁ v : ℝ)) +
        avg l (fun v => (o₂ v : ℝ)))) + 4 * m * Per * f +
      (avg l (fun v => ((comp d m f (o₀ v) (o₁ v) (h₀ v) (h₁ v) (L₀ v) c₀ : ℕ) : ℝ)) +
        avg l (fun v => ((comp d m f (o₁ v) (o₂ v) (h₁ v) (h₂ v) (L₁ v) c₁ : ℕ) : ℝ)) +
        avg l (fun v => ((comp d m f (o₂ v) (o₀ v) (h₂ v) (h₀ v) (L₂ v) c₂ : ℕ) : ℝ))) - 9 * OFF := by
    unfold avg; linear_combination ((m : ℝ) ^ 2 * Per + 4 * m * Per * f - 9 * OFF) * hl.sum
  rw [e] at h2
  rw [le_div_iff₀ (by positivity)]
  have e2 : ∀ K a b a' b' : ℝ, (a - b - a' - b' + K / ((m : ℝ) / 4)) * m ^ 2 = m ^ 2 * (a - b - a' - b') + 4 * m * K :=
    fun K a b a' b' => by field_simp
  rw [add_mul, add_mul, e2, e2, e2]
  have hz : z 3 - z 0 = Per := by rw [H.z_three, H.z_zero, sub_zero]
  have e4 : 4 * (m : ℝ) * Per * f = 4 * m * (z 1 - z 0) * f + 4 * m * (z 2 - z 1) * f + 4 * m * (z 3 - z 2) * f := by
    rw [← hz]; ring
  have e5 : (m : ℝ) ^ 2 * Per = m ^ 2 * (z 3 - z 0) := by rw [hz]
  linarith

end Row

/-- **One row.** -/
theorem row_pieces {l : Fin 3 → ℝ} (hl : IsWeight l) (H : Config X u loc z gap) {R : Row} (hm : 4 ≤ R.l) {r s : ℕ}
    {x y w L₀ L₁ L₂ : Fin 3 → ℕ} {c : ℕ}
    (ho : Arcs X r (avg l fun v => arc (x v) R.r) (avg l fun v => arc (y v) R.r) (avg l fun v => arc (w v) R.r))
    (hh : Arcs X s (avg l fun v => arc (x v) R.s) (avg l fun v => arc (y v) R.s) (avg l fun v => arc (w v) R.s))
    (hL₀ : avg l (fun v => (L₀ v : ℝ)) ≤ z 1 - z 0)
    (hL₁ : avg l (fun v => (L₁ v : ℝ)) ≤ z 2 - z 1) (hL₂ : avg l (fun v => (L₂ v : ℝ)) ≤ z 3 - z 2)
    (hv : ∀ v, rowVal R (x v) (y v) (w v) (L₀ v) (L₁ v) (L₂ v) c < LIM) :
    HasPieces volume (R.d : ℝ) (R.l / 4) (gapAt gap r) (gapAt gap s)
      (avg l (fun v => (rowVal R (x v) (y v) (w v) (L₀ v) (L₁ v) (L₂ v) c : ℕ)) / R.l ^ 2) := by
  obtain hc | hc | hc | hc : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  · have e : ∀ x y w L₀ L₁ L₂, rowVal R x y w L₀ L₁ L₂ c = val₀ R.l (arc x R.r) (arc x R.s + arc y R.s + arc w R.s) :=
      fun _ _ _ _ _ _ => by unfold rowVal; rw [hc]; rfl
    simp only [e] at hv ⊢
    exact val₀_pieces hl H hm ho hh
  · have e : ∀ x y w L₀ L₁ L₂, rowVal R x y w L₀ L₁ L₂ c = val₁ R.d R.l (arc x R.r) (arc x R.s + arc y R.s + arc w R.s) :=
      fun _ _ _ _ _ _ => by unfold rowVal; rw [hc]; rfl
    simp only [e] at hv ⊢
    exact val₁_pieces hl H hm ho hh fun v => lt_of_lt_of_le (hv v) (by omega)
  · have e : ∀ x y w L₀ L₁ L₂, rowVal R x y w L₀ L₁ L₂ c = val₂ R.d R.l (arc x R.r) (arc y R.r) (arc x R.s) (arc y R.s)
        L₀ (L₁ + L₂) (c / 4 % 128) (c / 512 % 128) (c / 65536 % 2) :=
      fun _ _ _ _ _ _ => by unfold rowVal; rw [hc]; rfl
    simp only [e] at hv ⊢
    refine val₂_pieces hl H hm ho hh hL₀ (L₁ := fun v => L₁ v + L₂ v) ?_ hv
    simp only [Nat.cast_add]
    rw [avg_add]; linarith
  · have e : ∀ x y w L₀ L₁ L₂, rowVal R x y w L₀ L₁ L₂ c = val₃ R.d R.l (arc x R.r) (arc y R.r) (arc w R.r)
        (arc x R.s) (arc y R.s) (arc w R.s) L₀ L₁ L₂
        (c / 4 % 128) (c / 512 % 128) (c / 65536 % 128) (c / 8388608) :=
      fun _ _ _ _ _ _ => by unfold rowVal; rw [hc]; rfl
    simp only [e] at hv ⊢
    exact val₃_pieces hl H hm ho hh hL₀ hL₁ hL₂ hv

end SevenCaps
