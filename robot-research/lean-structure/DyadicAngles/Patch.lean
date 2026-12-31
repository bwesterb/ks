import DyadicAngles.Frames

/-! # Patching the local colourings -/

open scoped InnerProductSpace
open TriangleRules

namespace DyadicAngles

variable {V : Type} {x : V → E}

/-- The unit vector on the ray `v`, in coordinates. -/
noncomputable def U (x : V → E) (v : V) : R3 := fun i => x v i / ‖x v‖

theorem U_dot (v w : V) : U x v ⬝ᵥ U x w = ⟪x v, x w⟫_ℝ / (‖x v‖ * ‖x w‖) := by
  rw [dot3, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [U, RCLike.inner_apply, conj_trivial]; ring

theorem U_sq (v w : V) : (U x v ⬝ᵥ U x w) ^ 2 = sqCos (x v) (x w) := by
  rw [U_dot, sqCos, div_pow, mul_pow]

theorem U_orth {v w : V} (h : ⟪x v, x w⟫_ℝ = 0) : U x v ⬝ᵥ U x w = 0 := by rw [U_dot, h, zero_div]

theorem U_unit (h0 : ∀ v, x v ≠ 0) (v : V) : U x v ⬝ᵥ U x v = 1 := by
  have := norm_ne_zero_iff.2 (h0 v)
  rw [U_dot, real_inner_self_eq_norm_mul_norm]; field_simp

/-- The frame of an edge with a direction. -/
noncomputable def df (e : (orthGraph x).Dart) : Fin 3 → R3 := fr (U x e.fst) (U x e.snd)

section
variable (h0 : ∀ v, x v ≠ 0) (R : Subring ℝ)
include h0

theorem df_frame (e : (orthGraph x).Dart) : Frame (df e) :=
  frame_fr (U_unit h0 _) (U_unit h0 _) (U_orth e.adj.2)

/-- Edges are in one class if the transition between their frames has entries in `R`. -/
def cls : Setoid (orthGraph x).Dart where
  r e f := Rel R (df e) (df f)
  iseqv := by
    refine ⟨fun e => ?_, fun h => h.symm, fun {_ f _} h k => h.trans (df_frame h0 f) k⟩
    have h := rel_swap (R := R) (U_unit h0 e.fst) (U_unit h0 e.snd) (U_orth e.adj.2)
    exact h.trans (df_frame h0 e.symm) h.symm

/-- The class of an edge. -/
def mk (e : (orthGraph x).Dart) : Quotient (cls h0 R) := Quotient.mk _ e

theorem mk_eq {e f : (orthGraph x).Dart} : mk h0 R e = mk h0 R f ↔ Rel R (df e) (df f) :=
  Quotient.eq (r := cls h0 R)

theorem mk_swap (e : (orthGraph x).Dart) : mk h0 R e = mk h0 R e.symm :=
  (mk_eq h0 R).2 (rel_swap (U_unit h0 e.fst) (U_unit h0 e.snd) (U_orth e.adj.2))

/-- The reference frame of a class. -/
noncomputable def ref (C : Quotient (cls h0 R)) : Fin 3 → R3 := df C.out

theorem ref_frame (C : Quotient (cls h0 R)) : Frame (ref h0 R C) := df_frame h0 _

theorem ref_rel (e : (orthGraph x).Dart) : Rel R (ref h0 R (mk h0 R e)) (df e) :=
  (mk_eq h0 R).1 (Quotient.out_eq _)

/-- The start of an edge is integral in the reference frame of its class. -/
theorem int_ref (e : (orthGraph x).Dart) (i : Fin 3) : co (ref h0 R (mk h0 R e)) (U x e.fst) i ∈ R :=
  ref_rel h0 R e i 0
end

/-- Pivots with an angle whose squared cosine is not in `R`. -/
def exc (x : V → E) (R : Subring ℝ) : Set V :=
  {v | ∃ a b, (orthGraph x).Adj v a ∧ (orthGraph x).Adj v b ∧ a ≠ b ∧ sqCos (x a) (x b) ∉ R}

section
variable (h0 : ∀ v, x v ≠ 0) {R : Subring ℝ} (hroot : ∀ t : ℝ, t ^ 2 ∈ R → t ∈ R)
include h0 hroot

/-- At a pivot that is not exceptional all edges are in one class. -/
theorem mk_pivot {e f : (orthGraph x).Dart} (h : e.fst = f.fst) (hv : e.fst ∉ exc x R) :
    mk h0 R e = mk h0 R f := by
  rw [mk_eq]
  obtain ⟨⟨a, b⟩, hab⟩ := e
  obtain ⟨⟨a', c⟩, hac⟩ := f
  obtain rfl : a = a' := h
  refine rel_pivot hroot (U_unit h0 _) (U_unit h0 _) (U_unit h0 _) (U_orth hab.2) (U_orth hac.2) ?_
  by_cases hbc : b = c
  · subst hbc; change (U x b ⬝ᵥ U x b) ^ 2 ∈ R; rw [U_unit h0, one_pow]; exact R.one_mem
  · change (U x b ⬝ᵥ U x c) ^ 2 ∈ R
    rw [U_sq]; by_contra hn; exact hv ⟨b, c, hab, hac, hbc, hn⟩

/-- All edges of a triangle are in one class. -/
theorem mk_tri {a b c : V} (hab : (orthGraph x).Adj a b) (hac : (orthGraph x).Adj a c)
    (hbc : (orthGraph x).Adj b c) : mk h0 R ⟨(a, b), hab⟩ = mk h0 R ⟨(a, c), hac⟩ := by
  rw [mk_eq]
  refine rel_pivot hroot (U_unit h0 _) (U_unit h0 _) (U_unit h0 _) (U_orth hab.2) (U_orth hac.2) ?_
  change (U x b ⬝ᵥ U x c) ^ 2 ∈ R
  rw [U_orth hbc.2]; norm_num

variable {κ : Type*} [CommRing κ] (φ : R →+* κ)
include φ

/-- **Patching.**  If the exceptional pivots can be given values `want` such that every class has a colouring with
these values, then the rays have a colouring. -/
theorem glue (hun : Uncolourable x) (want : V → Prop)
    (H : ∀ C : Quotient (cls h0 R), ∃ S, SphereColouring κ S ∧ ∀ v ∈ exc x R, ∀ e : (orthGraph x).Dart,
      mk h0 R e = C → e.fst = v → (red φ (ref h0 R C) (U x v) ∈ S ↔ want v)) : False := by
  choose S hS hw using H
  have indep : ∀ e f : (orthGraph x).Dart, e.fst = f.fst →
      red φ (ref h0 R (mk h0 R e)) (U x e.fst) ∈ S (mk h0 R e) →
      red φ (ref h0 R (mk h0 R f)) (U x f.fst) ∈ S (mk h0 R f) := by
    intro e f hef h
    by_cases hv : e.fst ∈ exc x R
    · exact (hw _ _ (hef ▸ hv) f rfl rfl).2 (hef ▸ (hw _ _ hv e rfl rfl).1 h)
    · rw [← mk_pivot h0 hroot hef hv, ← hef]; exact h
  let c : Set V := {v | ∃ e : (orthGraph x).Dart, e.fst = v ∧ red φ (ref h0 R (mk h0 R e)) (U x e.fst) ∈ S (mk h0 R e)}
  have mem : ∀ e : (orthGraph x).Dart, e.fst ∈ c ↔ red φ (ref h0 R (mk h0 R e)) (U x e.fst) ∈ S (mk h0 R e) :=
    fun e => ⟨fun ⟨f, hf, h⟩ => indep f e hf h, fun h => ⟨e, rfl, h⟩⟩
  have un : ∀ e : (orthGraph x).Dart, red φ (ref h0 R (mk h0 R e)) (U x e.fst) ⬝ᵥ
      red φ (ref h0 R (mk h0 R e)) (U x e.fst) = 1 := fun e => by
    rw [red_dot φ (ref_frame h0 R _) (int_ref h0 R e) (int_ref h0 R e), U_unit h0, ext_one]
  have or : ∀ e f : (orthGraph x).Dart, mk h0 R e = mk h0 R f → ⟪x e.fst, x f.fst⟫_ℝ = 0 →
      red φ (ref h0 R (mk h0 R e)) (U x e.fst) ⬝ᵥ red φ (ref h0 R (mk h0 R e)) (U x f.fst) = 0 := fun e f h ho => by
    rw [red_dot φ (ref_frame h0 R _) (int_ref h0 R e) (h ▸ int_ref h0 R f), U_orth ho, ext_zero]
  obtain ⟨a, b, d, hab, had, hbd, oab, oad, obd, ha, hb, hd⟩ := hun c (by
    intro v hv w hw' hne ho
    let e : (orthGraph x).Dart := ⟨(v, w), hne, ho⟩
    have k := mk_swap h0 R e
    have h1 := (mem e).1 hv
    have h2 := (mem e.symm).1 hw'
    have h3 := un e.symm
    rw [← k] at h2 h3
    exact (hS _).pair _ _ (un e) h3 (or e e.symm k ho) h1 h2)
  let e : (orthGraph x).Dart := ⟨(a, b), hab, oab⟩
  let f : (orthGraph x).Dart := ⟨(a, d), had, oad⟩
  have k1 := mk_swap h0 R e
  have k2 : mk h0 R e = mk h0 R f.symm := (mk_tri h0 hroot ⟨hab, oab⟩ ⟨had, oad⟩ ⟨hbd, obd⟩).trans (mk_swap h0 R f)
  have ub := un e.symm
  have ud := un f.symm
  have obd' := or e.symm f.symm (k1.symm.trans k2) obd
  have nb := mt (mem e.symm).2 hb
  have nd := mt (mem f.symm).2 hd
  rw [← k1] at ub nb obd'
  rw [← k2] at ud nd
  rcases (hS (mk h0 R e)).base _ _ _ (un e) ub ud (or e e.symm k1 oab) (or e f.symm k2 oad) obd' with h | h | h
  · exact ha ((mem e).2 h)
  · exact nb h
  · exact nd h

/-- **General form of the bound**: if any `m` vectors can be 0 together over `κ`, more than `m` pivots are
exceptional. -/
theorem bound (hun : Uncolourable x) {m : ℕ} (hm : Avoids κ m) : (m : ℕ∞) + 1 ≤ (exc x R).encard := by
  by_contra hlt
  have hle : (exc x R).encard ≤ m := Order.le_of_lt_add_one (not_le.1 hlt)
  have hfin : (exc x R).Finite := Set.finite_of_encard_le_coe hle
  refine glue h0 hroot φ hun (fun _ => False) fun C => ?_
  classical
  obtain ⟨S, hS, h⟩ := hm (hfin.toFinset.image fun v => red φ (ref h0 R C) (U x v)) (by
    refine Finset.card_image_le.trans ?_
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    rw [← hfin.cast_ncard_eq] at hle
    exact_mod_cast hle)
  exact ⟨S, hS, fun v hv e _ _ => iff_false_intro (h _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hv)))⟩

omit hroot in
/-- **One frame for all rays**: if all rays that have a neighbour are integral in one orthonormal frame, and the unit
vectors of `κ³` have a colouring, then the rays have a colouring. -/
theorem global (hun : Uncolourable x) {S : Set (Fin 3 → κ)} (hS : SphereColouring κ S) {F : Fin 3 → R3}
    (hF : Frame F) (hi : ∀ v w, (orthGraph x).Adj v w → ∀ i, co F (U x v) i ∈ R) : False := by
  obtain ⟨a, b, d, hab, had, hbd, oab, oad, obd, ha, hb, hd⟩ := hun
    {v | (∃ w, (orthGraph x).Adj v w) ∧ red φ F (U x v) ∈ S} (by
    rintro v ⟨⟨v', hv'⟩, hv⟩ w ⟨⟨w', hw'⟩, hw⟩ hne ho
    refine hS.pair _ _ ?_ ?_ ?_ hv hw
    · rw [red_dot φ hF (hi _ _ hv') (hi _ _ hv'), U_unit h0, ext_one]
    · rw [red_dot φ hF (hi _ _ hw') (hi _ _ hw'), U_unit h0, ext_one]
    · rw [red_dot φ hF (hi _ _ hv') (hi _ _ hw'), U_orth ho, ext_zero])
  have ia := hi a b ⟨hab, oab⟩
  have ib := hi b d ⟨hbd, obd⟩
  have id := hi d b ⟨hbd.symm, by rw [real_inner_comm]; exact obd⟩
  rcases hS.base (red φ F (U x a)) (red φ F (U x b)) (red φ F (U x d))
    (by rw [red_dot φ hF ia ia, U_unit h0, ext_one]) (by rw [red_dot φ hF ib ib, U_unit h0, ext_one])
    (by rw [red_dot φ hF id id, U_unit h0, ext_one]) (by rw [red_dot φ hF ia ib, U_orth oab, ext_zero])
    (by rw [red_dot φ hF ia id, U_orth oad, ext_zero]) (by rw [red_dot φ hF ib id, U_orth obd, ext_zero])
    with h | h | h
  · exact ha ⟨⟨b, hab, oab⟩, h⟩
  · exact hb ⟨⟨d, hbd, obd⟩, h⟩
  · exact hd ⟨⟨b, hbd.symm, by rw [real_inner_comm]; exact obd⟩, h⟩

/-- **No dominating component**: a set `K` of vertices that are not exceptional, connected in the graph, does not
dominate it. -/
theorem no_dominating (hun : Uncolourable x) {S : Set (Fin 3 → κ)} (hS : SphereColouring κ S) {K : Set V}
    (hK : ∀ v ∈ K, v ∉ exc x R) (hc : ((orthGraph x).induce K).Preconnected) : ¬Dominates (orthGraph x) K := by
  intro hd
  -- all edges that start in `K` are in one class
  have one : ∀ (a b : K), ((orthGraph x).induce K).Reachable a b → ∀ e f : (orthGraph x).Dart,
      e.fst = a → f.fst = b → mk h0 R e = mk h0 R f := by
    rintro a b ⟨p⟩
    induction p with
    | nil => intro e f he hf; exact mk_pivot h0 hroot (he.trans hf.symm) (he ▸ hK _ (Subtype.prop _))
    | @cons a c b hac p ih =>
      intro e f he hf
      let g : (orthGraph x).Dart := ⟨(a.1, c.1), hac⟩
      exact (mk_pivot h0 hroot (f := g) he (he ▸ hK _ a.2)).trans ((mk_swap h0 R g).trans (ih g.symm f rfl hf))
  by_cases hE : ∃ e : (orthGraph x).Dart, e.fst ∈ K
  · obtain ⟨e, he⟩ := hE
    refine global h0 φ hun hS (ref_frame h0 R (mk h0 R e)) fun v w hvw => ?_
    rcases hd v with hv | ⟨u, hu, hvu⟩
    · let f : (orthGraph x).Dart := ⟨(v, w), hvw⟩
      rw [one ⟨_, he⟩ ⟨v, hv⟩ (hc _ _) e f rfl rfl]; exact int_ref h0 R f
    · let f : (orthGraph x).Dart := ⟨(v, u), hvu⟩
      rw [one ⟨_, he⟩ ⟨u, hu⟩ (hc _ _) e f.symm rfl rfl, ← mk_swap h0 R f]; exact int_ref h0 R f
  · push Not at hE
    obtain ⟨a, b, d, hab, -, -, oab, -⟩ := hun ∅ (by simp)
    rcases hd a with h | ⟨u, hu, hau⟩
    · exact hE ⟨(a, b), hab, oab⟩ h
    · exact hE ⟨(u, a), hau.symm⟩ hu
end

/-! ### Two elements -/

section Two
variable (h0 : ∀ v, x v ≠ 0) {R : Subring ℝ} (hroot : ∀ t : ℝ, t ^ 2 ∈ R → t ∈ R)
  (φ : R →+* ZMod 2) (hinv : ∀ t : R, φ t ≠ 0 → (t : ℝ)⁻¹ ∈ R)
include h0 hroot hinv

/-- Two classes share only rays of one colour. -/
theorem shared_colour {C D : Quotient (cls h0 R)} (hCD : C ≠ D) {e e' f f' : (orthGraph x).Dart}
    (he : mk h0 R e = C) (he' : mk h0 R e' = D) (hf : mk h0 R f = C) (hf' : mk h0 R f' = D)
    (h1 : e.fst = e'.fst) (h2 : f.fst = f'.fst) {i j : Fin 3}
    (hi : red φ (ref h0 R C) (U x e.fst) = F2.ax i) (hj : red φ (ref h0 R C) (U x f.fst) = F2.ax j) : i = j := by
  by_contra hij
  have a1 := int_ref h0 R e
  have a2 := int_ref h0 R e'
  have b1 := int_ref h0 R f
  have b2 := int_ref h0 R f'
  rw [he] at a1; rw [he', ← h1] at a2; rw [hf] at b1; rw [hf', ← h2] at b2
  have hg : U x e.fst ⬝ᵥ U x f.fst ∈ R := by rw [← (ref_frame h0 R C).dot]; exact dot_mem a1 b1
  have h := red_dot φ (ref_frame h0 R C) a1 b1
  rw [hi, hj, F2.ax_dot _ _ hij, ext_of φ hg] at h
  let t : R := 1 - ⟨_, hg⟩ ^ 2
  have ht : φ t ≠ 0 := by rw [map_sub, map_one, map_pow, ← h]; decide
  have ht0 : (t : ℝ) ≠ 0 := fun h' => ht (by rw [show t = 0 from Subtype.ext h', map_zero])
  apply hCD
  rw [← Quotient.out_eq C, ← Quotient.out_eq D]
  exact (mk_eq h0 R).2 (rel_shared hroot (ref_frame h0 R C) (ref_frame h0 R D) (U_unit h0 _) (U_unit h0 _)
    a1 b1 a2 b2 ht0 (hinv t ht))

/-- **At least four exceptional pivots over two elements.** -/
theorem bound_two (hun : Uncolourable x) : 4 ≤ (exc x R).encard := by
  by_contra hlt
  have hle : (exc x R).encard ≤ (3 : ℕ) := Order.le_of_lt_add_one (by
    have := not_le.1 hlt; exact lt_of_lt_of_eq this (by norm_num))
  have hfin : (exc x R).Finite := Set.finite_of_encard_le_coe hle
  have hle3 : (exc x R).ncard ≤ 3 := by rw [← hfin.cast_ncard_eq] at hle; exact_mod_cast hle
  -- the colour of a ray in a class
  have col : ∀ (C : Quotient (cls h0 R)) (e : (orthGraph x).Dart), mk h0 R e = C →
      ∃ i, red φ (ref h0 R C) (U x e.fst) = F2.ax i := by
    rintro _ e rfl
    have i1 := int_ref h0 R e
    have i2 : ∀ i, co (ref h0 R (mk h0 R e.symm)) (U x e.snd) i ∈ R := int_ref h0 R e.symm
    rw [← mk_swap] at i2
    refine F2.is_ax _ (red φ (ref h0 R (mk h0 R e)) (U x e.snd)) ?_ ?_ ?_
    · rw [red_dot φ (ref_frame h0 R _) i1 i1, U_unit h0, ext_one]
    · rw [red_dot φ (ref_frame h0 R _) i2 i2, U_unit h0, ext_one]
    · rw [red_dot φ (ref_frame h0 R _) i1 i2, U_orth e.adj.2, ext_zero]
  by_cases A : ∃ C : Quotient (cls h0 R), ∀ i, ∃ e : (orthGraph x).Dart, e.fst ∈ exc x R ∧ mk h0 R e = C ∧
      red φ (ref h0 R C) (U x e.fst) = F2.ax i
  · -- one class sees all three colours
    obtain ⟨C, hC⟩ := A
    choose p hp hpC hpc using hC
    have inj : Function.Injective fun i => (p i).fst := fun i j h => F2.ax_inj (by
      rw [← hpc i, ← hpc j]; exact congrArg _ (congrArg _ h))
    have all : ∀ v ∈ exc x R, ∃ i, v = (p i).fst := by
      have hsub : Set.range (fun i => (p i).fst) ⊆ exc x R := by rintro _ ⟨i, rfl⟩; exact hp i
      have hc : (Set.range fun i => (p i).fst).ncard = 3 := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ]; simp
      have := Set.eq_of_subset_of_ncard_le hsub (by rw [hc]; exact hle3) hfin
      intro v hv
      rw [← this] at hv
      obtain ⟨i, hi⟩ := hv; exact ⟨i, hi.symm⟩
    refine glue h0 hroot φ hun (fun v => v = (p 0).fst) fun D => ?_
    by_cases hCD : C = D
    · subst hCD
      refine ⟨_, F2.colouring 0, fun v hv e _ _ => ?_⟩
      obtain ⟨i, rfl⟩ := all v hv
      rw [Set.mem_ofPred_eq, hpc i, F2.ax_inj.eq_iff]
      exact ⟨fun h => by rw [h], fun h => inj h⟩
    · -- another class meets at most one exceptional pivot
      have uniq : ∀ e f : (orthGraph x).Dart, e.fst ∈ exc x R → f.fst ∈ exc x R → mk h0 R e = D → mk h0 R f = D →
          e.fst = f.fst := by
        intro e f he hf heD hfD
        obtain ⟨i, hi⟩ := all _ he
        obtain ⟨j, hj⟩ := all _ hf
        have : i = j := shared_colour h0 hroot φ hinv hCD (hpC i) heD (hpC j) hfD hi.symm hj.symm (hpc i) (hpc j)
        rw [hi, hj, this]
      by_cases hex : ∃ e : (orthGraph x).Dart, e.fst ∈ exc x R ∧ mk h0 R e = D
      · obtain ⟨e, he, heD⟩ := hex
        obtain ⟨i, hi⟩ := col D e heD
        by_cases hw : e.fst = (p 0).fst
        · refine ⟨_, F2.colouring i, ?_⟩
          rintro v hv f hf rfl
          rw [← uniq e f he hv heD hf]
          exact ⟨fun _ => hw, fun _ => hi⟩
        · refine ⟨_, F2.colouring (i + 1), ?_⟩
          rintro v hv f hf rfl
          rw [← uniq e f he hv heD hf]
          refine ⟨fun h => ?_, fun h => absurd h hw⟩
          rw [Set.mem_ofPred_eq, hi] at h
          exact absurd (F2.ax_inj h) ((by decide : ∀ i : Fin 3, i ≠ i + 1) i)
      · exact ⟨_, F2.colouring 0, fun v hv e he hev => absurd ⟨e, hev ▸ hv, he⟩ hex⟩
  · -- every class misses a colour
    push Not at A
    refine glue h0 hroot φ hun (fun _ => False) fun C => ?_
    obtain ⟨i, hi⟩ := A C
    refine ⟨_, F2.colouring i, ?_⟩
    rintro v hv e he rfl
    exact iff_false_intro (hi e hv he)
end Two

end DyadicAngles
