import TwoPartitions.PlaceData
import TwoPartitions.Graph

/-!
# The placements of the patterns I, II, III (057zzas, section 3)

READ THIS.  `placements`: for a root `c` of the given equation in the given interval there are 30 real rays with the seeds of the text and with everything in `Exact` for `m = 10`, in particular exactly
60 right angles and exactly two partitions.  Nothing is assumed.  A right angle is an identity `m * dot = equation * h`; that a dot is not zero follows from bounds: the root is in an interval of length
`10^-30`, and `iv` bounds a polynomial on this interval with integer arithmetic (the text uses coprime polynomials).
-/

open scoped InnerProductSpace
open TriangleRules
open SevenAndThree (RealRays)

namespace TwoPartitions

/-- The value of a polynomial, constant term first. -/
noncomputable def ev (c : ℝ) (l : List ℤ) : ℝ := l.foldr (fun (a : ℤ) (r : ℝ) => (a : ℝ) + c * r) 0

def addP : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addP p q
def scale (a : ℤ) (p : List ℤ) : List ℤ := p.map (a * ·)
def mulP : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => addP (scale a q) (0 :: mulP p q)

section
variable (c : ℝ)
theorem ev_cons (a : ℤ) (p : List ℤ) : ev c (a :: p) = a + c * ev c p := rfl
theorem ev_nil : ev c [] = 0 := rfl
theorem ev_add : ∀ p q, ev c (addP p q) = ev c p + ev c q
  | [], q => by simp [addP, ev_nil]
  | a :: p, [] => by simp [addP, ev_nil]
  | a :: p, b :: q => by rw [addP, ev_cons, ev_cons, ev_cons, ev_add p q]; push_cast; ring
theorem ev_scale (a : ℤ) : ∀ p, ev c (scale a p) = a * ev c p
  | [] => by simp [scale, ev_nil]
  | b :: p => by have := ev_scale a p; simp only [scale, List.map_cons, ev_cons] at this ⊢; rw [this]; push_cast; ring
theorem ev_mul : ∀ p q, ev c (mulP p q) = ev c p * ev c q
  | [], q => by simp [mulP, ev_nil]
  | a :: p, q => by rw [mulP, ev_add, ev_scale, ev_cons, ev_cons, ev_mul p q]; push_cast; ring
end

/-- Bounds `(lo, hi, den)` for a polynomial on `[a/D, b/D]`. -/
def iv (D a b : ℤ) : List ℤ → ℤ × ℤ × ℤ
  | [] => (0, 0, 1)
  | x :: p => match iv D a b p with
    | (lo, hi, n) => (x * (D * n) + min (a * lo) (b * lo), x * (D * n) + max (a * hi) (b * hi), D * n)

theorem iv_spec {D a b : ℤ} {c : ℝ} (D0 : 0 < D) (a0 : 0 ≤ a) (h1 : (a : ℝ) ≤ c * D) (h2 : c * D ≤ b) : ∀ p, 0 < (iv D a b p).2.2 ∧
    ((iv D a b p).1 : ℝ) ≤ ev c p * (iv D a b p).2.2 ∧ ev c p * (iv D a b p).2.2 ≤ (iv D a b p).2.1
  | [] => by simp [iv, ev_nil]
  | x :: p => by
    obtain ⟨n0, l, h⟩ := iv_spec D0 a0 h1 h2 p
    obtain ⟨lo, hi, n, e⟩ : ∃ lo hi n, iv D a b p = (lo, hi, n) := ⟨_, _, _, rfl⟩
    rw [e] at n0 l h
    simp only [iv, e, ev_cons]
    have a0' : (0 : ℝ) ≤ a := by exact_mod_cast a0
    refine ⟨mul_pos D0 n0, ?_, ?_⟩
    · push_cast
      have : min ((a : ℝ) * lo) (b * lo) ≤ c * D * (ev c p * n) := by
        rcases le_total 0 (lo : ℝ) with k | k
        · exact (min_le_left _ _).trans (mul_le_mul h1 l k (a0'.trans h1))
        · exact (min_le_right _ _).trans ((mul_le_mul_of_nonpos_right h2 k).trans (mul_le_mul_of_nonneg_left l (a0'.trans h1)))
      linarith
    · push_cast
      have : c * D * (ev c p * n) ≤ max ((a : ℝ) * hi) (b * hi) := by
        rcases le_total 0 (hi : ℝ) with k | k
        · exact ((mul_le_mul_of_nonneg_left h (a0'.trans h1)).trans (mul_le_mul_of_nonneg_right h2 k)).trans (le_max_right _ _)
        · exact ((mul_le_mul_of_nonneg_left h (a0'.trans h1)).trans (mul_le_mul_of_nonpos_right h1 k)).trans (le_max_left _ _)
      linarith

/-- The polynomial has no zero on the interval. -/
def away (D a b : ℤ) (p : List ℤ) : Bool := match iv D a b p with
  | (lo, hi, _) => decide (0 < lo) || decide (hi < 0)

theorem away_spec {D a b : ℤ} {c : ℝ} (D0 : 0 < D) (a0 : 0 ≤ a) (h1 : (a : ℝ) ≤ c * D) (h2 : c * D ≤ b) {p : List ℤ} (h : away D a b p = true) : ev c p ≠ 0 := fun e => by
  obtain ⟨-, l, u⟩ := iv_spec D0 a0 h1 h2 p
  rw [e, zero_mul] at l u
  simp only [away, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd (by exact_mod_cast l : (iv D a b p).1 ≤ 0) (not_le.2 h)
  · exact absurd (by exact_mod_cast u : 0 ≤ (iv D a b p).2.1) (not_le.2 h)

/-- The dot of two rays as a polynomial. -/
def dotP (u v : Fin 3 → List ℤ) : List ℤ := addP (mulP (u 0) (v 0)) (addP (mulP (u 1) (v 1)) (mulP (u 2) (v 2)))

def scaleD : ℤ := 10 ^ 30

/-- Everything that is computed for one placement. -/
structure Checked (k : Fin 6) (f : List ℤ) (a b : ℤ) (r : Fin 30 → Fin 3 → List ℤ) (z : List (Fin 30 × Fin 30 × ℤ × List ℤ)) (up : Fin 20 → Fin 20) (col : Fin 30 → Fin 3) : Prop where
  pos : 0 ≤ a
  zero : ∀ e ∈ z, e.2.2.1 ≠ 0 ∧ ∀ y ∈ addP (scale (-e.2.2.1) (dotP (r e.1) (r e.2.1))) (mulP f e.2.2.2), y = 0
  listed : ∀ s i a b, a < b → ∃ e ∈ z, (e.1, e.2.1) = (six k s i a, six k s i b)
  off : ∀ v w : Fin 30, v < w → (∃ s i, (∃ a, six k s i a = v) ∧ ∃ b, six k s i b = w) ∨ away scaleD a b (dotP (r v) (r w)) = true
  own : ∀ v, away scaleD a b (dotP (r v) (r v)) = true
  once : ∀ s v, ∃ i, (∃ a, six k s i a = v) ∧ ∀ j, (∃ a, six k s j a = v) → j = i
  inj : ∀ s i a b, six k s i a = six k s i b → a = b
  apart : ∀ v w : Fin 30, v ≠ w → ∃ s i, ∃ a b, six k s i a = v ∧ a ≠ b ∧ six k s i b ≠ w ∧ ∀ s' j, ¬ ((∃ a, six k s' j a = w) ∧ ∃ a', six k s' j a' = six k s i b)
  mixed : ∀ i j, ∃ a, ∀ b, six k 0 i a ≠ six k 1 j b
  root : ∀ n, up^[20] n = 0
  step : ∀ n : Fin 20, up n = n ∨ ∃ a b, six k (n.divNat (n := 10) (m := 2)) (n.modNat (n := 10) (m := 2)) a = six k ((up n).divNat (n := 10) (m := 2)) ((up n).modNat (n := 10) (m := 2)) b
  proper : ∀ s i a b, a ≠ b → col (six k s i a) ≠ col (six k s i b)

section
variable {k : Fin 6} {f : List ℤ} {a b : ℤ} {r : Fin 30 → Fin 3 → List ℤ} {z : List (Fin 30 × Fin 30 × ℤ × List ℤ)} {up : Fin 20 → Fin 20} {col : Fin 30 → Fin 3}

/-- The rays of the coordinates. -/
noncomputable def place (c : ℝ) (r : Fin 30 → Fin 3 → List ℤ) (v : Fin 30) : E := !₂[ev c (r v 0), ev c (r v 1), ev c (r v 2)]

theorem place_dot (c : ℝ) (v w : Fin 30) : ⟪place c r v, place c r w⟫_ℝ = ev c (dotP (r v) (r w)) := by
  simp only [place, dotP, ev_add, ev_mul, PiLp.inner_apply, Fin.sum_univ_three]
  simp; ring

/-- The base `i` of the partition `s`. -/
abbrev tri (k : Fin 6) (s : Fin 2) (i : Fin 10) : Finset (Fin 30) := Finset.univ.image (six k s i)
theorem mem_tri {s : Fin 2} {i : Fin 10} {v : Fin 30} : v ∈ tri k s i ↔ ∃ a, six k s i a = v := by simp [tri]

theorem exact_place (h : Checked k f a b r z up col) {c : ℝ} (hf : ev c f = 0) (h1 : (a : ℝ) ≤ c * scaleD) (h2 : c * scaleD ≤ b) : Exact (place c r) 10 (part k 0) (part k 1) := by
  have D0 : 0 < scaleD := by norm_num [scaleD]
  have lt0 : ∀ s i a b, a < b → ⟪place c r (six k s i a), place c r (six k s i b)⟫_ℝ = 0 := fun s i a b ab => by
    obtain ⟨e, he, k1⟩ := h.listed s i a b ab
    obtain ⟨m0, k2⟩ := h.zero e he
    rw [Prod.mk.injEq] at k1
    rw [place_dot, ← k1.1, ← k1.2]
    have zz : ∀ l : List ℤ, (∀ y ∈ l, y = 0) → ev c l = 0 := fun l => by
      induction l with
      | nil => intro _; rfl
      | cons y l ih => intro k; rw [ev_cons, ih fun y hy => k y (List.mem_cons_of_mem _ hy), k y List.mem_cons_self]; simp
    have := zz _ k2
    rw [ev_add, ev_scale, ev_mul, hf, zero_mul, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast neg_ne_zero.2 m0)
  have dot0 : ∀ s i a b, a ≠ b → ⟪place c r (six k s i a), place c r (six k s i b)⟫_ℝ = 0 := fun s i a b ab => by
    rcases lt_or_gt_of_ne ab with g | g
    · exact lt0 s i a b g
    · rw [real_inner_comm]; exact lt0 s i b a g
  have adj : ∀ s i a b, a ≠ b → (orthGraph (place c r)).Adj (six k s i a) (six k s i b) := fun s i a b ab => ⟨fun e => ab (h.inj s i a b e), dot0 s i a b ab⟩
  have com : ∀ v w, v ≠ w → ⟪place c r v, place c r w⟫_ℝ = 0 → ∃ s i, (∃ a, six k s i a = v) ∧ ∃ b, six k s i b = w := fun v w vw k0 => by
    rcases lt_or_gt_of_ne vw with g | g
    · refine (h.off v w g).resolve_right fun t => away_spec D0 h.pos h1 h2 t ?_
      rw [← place_dot]; exact k0
    · obtain ⟨s, i, p, q⟩ := (h.off w v g).resolve_right fun t => away_spec D0 h.pos h1 h2 t (by rw [← place_dot, real_inner_comm]; exact k0)
      exact ⟨s, i, q, p⟩
  have rays : RealRays (place c r) := by
    refine ⟨fun v e => away_spec D0 h.pos h1 h2 (h.own v) (by rw [← place_dot, e, inner_zero_left]), fun v w vw t e => ?_⟩
    obtain ⟨s, i, a, b, rfl, ab, bw, no⟩ := h.apart v w vw
    have : ⟪place c r w, place c r (six k s i b)⟫_ℝ = 0 := by rw [e, real_inner_smul_left, dot0 s i a b ab, mul_zero]
    exact (fun ⟨s', j, p, q⟩ => no s' j ⟨p, q⟩) (com w _ (Ne.symm bw) this)
  have mem : ∀ s i, tri k s i ∈ part k s := fun s i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have cover : ∀ s i, tri k s i ∈ part k 0 ∪ part k 1 := fun s i => by
    fin_cases s
    · exact Finset.mem_union_left _ (mem 0 i)
    · exact Finset.mem_union_right _ (mem 1 i)
  have par : ∀ s, IsPartition (orthGraph (place c r)) (part k s) := fun s => by
    refine ⟨fun t ht => ?_, fun v => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
      refine ⟨fun v hv w hw vw => ?_, by rw [Finset.card_image_of_injective _ fun a b => h.inj s i a b]; rfl⟩
      obtain ⟨p, rfl⟩ := mem_tri.1 hv; obtain ⟨q, rfl⟩ := mem_tri.1 hw
      exact adj s i p q fun e => vw (by rw [e])
    · obtain ⟨i, hi, u⟩ := h.once s v
      refine ⟨_, ⟨mem s i, mem_tri.2 hi⟩, ?_⟩
      rintro t ⟨ht, hv⟩; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
      rw [u j (mem_tri.1 hv)]
  refine exact_of rays rfl (par 0) (par 1) (Finset.disjoint_left.2 fun t h1 h2 => ?_) (fun v w vw => ?_) ?_ ⟨col, fun v w vw => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1; obtain ⟨j, -, e⟩ := Finset.mem_image.1 h2
    obtain ⟨p, hp⟩ := h.mixed i j
    obtain ⟨q, hq⟩ := mem_tri.1 (show six k 0 i p ∈ tri k 1 j by rw [tri, e]; exact mem_tri.2 ⟨p, rfl⟩)
    exact hp q hq.symm
  · obtain ⟨s, i, p, q⟩ := com v w vw.1 vw.2
    exact ⟨_, cover s i, mem_tri.2 p, mem_tri.2 q⟩
  · let N : Fin 20 → (part k 0 ∪ part k 1 : Finset (Finset (Fin 30))) := fun n => ⟨tri k (n.divNat (n := 10) (m := 2)) (n.modNat (n := 10) (m := 2)), cover _ _⟩
    have one : ∀ n, (dual (part k 0 ∪ part k 1)).Reachable (N n) (N (up n)) := fun n => by
      rcases h.step n with e | ⟨p, q, e⟩
      · rw [e]
      · by_cases g : N n = N (up n)
        · rw [g]
        · exact SimpleGraph.Adj.reachable ⟨g, _, mem_tri.2 ⟨p, rfl⟩, mem_tri.2 ⟨q, e.symm⟩⟩
    have many : ∀ m n, (dual (part k 0 ∪ part k 1)).Reachable (N n) (N (up^[m] n)) := fun m => by
      induction m with
      | zero => intro n; exact SimpleGraph.Reachable.refl _
      | succ m ih => intro n; rw [Function.iterate_succ_apply]; exact (one n).trans (ih _)
    have to0 : ∀ t, (dual (part k 0 ∪ part k 1)).Reachable t (N 0) := fun ⟨t, ht⟩ => by
      have : ∃ s i, t = tri k s i := by
        rcases Finset.mem_union.1 ht with g | g <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 g
        · exact ⟨0, i, rfl⟩
        · exact ⟨1, i, rfl⟩
      obtain ⟨s, i, rfl⟩ := this
      obtain ⟨n, n1, n2⟩ : ∃ n : Fin 20, n.divNat (n := 10) (m := 2) = s ∧ n.modNat (n := 10) (m := 2) = i := by
        clear ht; revert s i; decide
      have := many 20 n; rw [h.root n] at this
      have e : N n = ⟨tri k s i, ht⟩ := Subtype.ext (by simp only [N, n1, n2])
      rwa [e] at this
    exact (SimpleGraph.connected_iff _).2 ⟨fun s t => (to0 s).trans (to0 t).symm, ⟨N 0⟩⟩
  · obtain ⟨s, i, ⟨p, rfl⟩, ⟨q, rfl⟩⟩ := com v w vw.1 vw.2
    exact h.proper s i p q fun e => vw.1 (by rw [e])

end

set_option maxRecDepth 100000
theorem checkedI : Checked 2 eqI lowI highI rayI zeroI upI colI :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem checkedII : Checked 4 eqII lowII highII rayII zeroII upII colII :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem checkedIII : Checked 5 eqIII lowIII highIII rayIII zeroIII upIII colIII :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A root in the short interval. -/
theorem root_in {f : List ℤ} {a b : ℤ} (ab : a ≤ b) (h : ev (a / scaleD) f * ev (b / scaleD) f ≤ 0) : ∃ c : ℝ, (a : ℝ) ≤ c * scaleD ∧ c * scaleD ≤ b ∧ ev c f = 0 := by
  have D0 : (0 : ℝ) < scaleD := by norm_num [scaleD]
  have cont : ∀ l : List ℤ, Continuous fun c : ℝ => ev c l := fun l => by
    induction l with
    | nil => exact continuous_const
    | cons y l ih => simp only [ev_cons]; fun_prop
  have le : (a : ℝ) / scaleD ≤ b / scaleD := div_le_div_of_nonneg_right (by exact_mod_cast ab) D0.le
  have : (0 : ℝ) ∈ (fun c => ev c f) '' Set.Icc ((a : ℝ) / scaleD) (b / scaleD) := by
    rcases mul_nonpos_iff.1 h with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact intermediate_value_Icc' le (cont f).continuousOn ⟨g2, g1⟩
    · exact intermediate_value_Icc le (cont f).continuousOn ⟨g1, g2⟩
  obtain ⟨c, ⟨c1, c2⟩, e⟩ := this
  exact ⟨c, (div_le_iff₀ D0).1 c1, (le_div_iff₀ D0).1 c2, e⟩

/-- **057zzas, section 3.** -/
theorem placements : Placements := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, h1, h2, e⟩ := root_in (f := eqI) (a := lowI) (b := highI) (by decide) (by norm_num [ev, eqI, lowI, highI, scaleD])
    have x := exact_place checkedI e h1 h2
    norm_num [lowI, highI, scaleD] at h1 h2
    refine ⟨c, by linarith, by linarith, ?_, place c rayI, x, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ev, eqI, List.foldr] at e; push_cast at e; linarith
    all_goals simp only [place]; congr 1; ext i; fin_cases i <;> simp [rayI, ev] <;> ring
  · obtain ⟨c, h1, h2, e⟩ := root_in (f := eqII) (a := lowII) (b := highII) (by decide) (by norm_num [ev, eqII, lowII, highII, scaleD])
    have x := exact_place checkedII e h1 h2
    norm_num [lowII, highII, scaleD] at h1 h2
    refine ⟨c, by linarith, by linarith, ?_, place c rayII, x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ev, eqII, List.foldr] at e; push_cast at e; linarith
    all_goals simp only [place]; congr 1; ext i; fin_cases i <;> simp [rayII, ev] <;> ring
  · obtain ⟨c, h1, h2, e⟩ := root_in (f := eqIII) (a := lowIII) (b := highIII) (by decide) (by norm_num [ev, eqIII, lowIII, highIII, scaleD])
    have x := exact_place checkedIII e h1 h2
    norm_num [lowIII, highIII, scaleD] at h1 h2
    refine ⟨c, by linarith, by linarith, ?_, place c rayIII, x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ev, eqIII, List.foldr] at e; push_cast at e; linarith
    all_goals simp only [place]; congr 1; ext i; fin_cases i <;> simp [rayIII, ev] <;> ring
end TwoPartitions
