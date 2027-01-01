import IndependentHoles.Geo
import IndependentHoles.Count

/-!
# Three independent holes through 31 rays (062f, 062g)
-/

open Finset TriangleRules SeventyTwo FrameCover MeasureTheory
open scoped InnerProductSpace
open scoped Classical
namespace IndependentHoles

/-! ### Choosing a frame -/

theorem meas_ab (u : E) (i : Fin 3) : Measurable fun e : Fin 3 → E => ab e u i := by unfold ab; fun_prop

theorem meas_top (u : E) (i : Fin 3) : MeasurableSet {e : Fin 3 → E | Top e u i} := by
  have : {e : Fin 3 → E | Top e u i} = ⋂ k, ⋂ (_ : k ≠ i), {e | ab e u k < ab e u i} := by ext e; simp [Top]
  rw [this]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_lt (meas_ab u k) (meas_ab u i)

theorem meas_same (u v : E) : MeasurableSet {e : Fin 3 → E | Same e u v} := by
  have : {e : Fin 3 → E | Same e u v} = ⋃ i, ({e | Top e u i} ∩ {e | Top e v i}) := by ext e; simp [Same]
  rw [this]
  exact MeasurableSet.iUnion fun i => (meas_top u i).inter (meas_top v i)

theorem meas_gp (u : E) : MeasurableSet {e : Fin 3 → E | Gp (ab e u)} := by
  have : {e : Fin 3 → E | Gp (ab e u)} = ⋂ i, {e | ab e u i ^ 2 < 1 / 2} := by ext e; simp [Gp]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_lt ((meas_ab u i).pow_const 2) measurable_const

theorem sum_ind {Ω ι : Type*} (s : Finset ι) (A : ι → Set Ω) (e : Ω) :
    ∑ i ∈ s, (A i).indicator (fun _ => (1 : ℝ)) e = ((s.filter fun i => e ∈ A i).card : ℝ) := by
  rw [card_filter]; push_cast; exact sum_congr rfl fun i _ => by simp [Set.indicator]

/-- If the expected number (with weights `a`, `b`) is less than `N`, it is less than `N` for some frame with an almost sure property. -/
theorem pick_frame {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Ω → Prop} (hP : ∀ᵐ e ∂μ, P e)
    (s : Finset ι) (t : Finset κ) {A : ι → Set Ω} {B : κ → Set Ω} (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i)) (a b N : ℕ)
    (h : (a : ℝ) * ∑ i ∈ s, μ.real (A i) + b * ∑ i ∈ t, μ.real (B i) < N) :
    ∃ e, P e ∧ a * (s.filter fun i => e ∈ A i).card + b * (t.filter fun i => e ∈ B i).card < N := by
  by_contra k
  push Not at k
  have iA : ∀ i, Integrable ((A i).indicator fun _ => (1 : ℝ)) μ := fun i => (integrable_const 1).indicator (hA i)
  have iB : ∀ i, Integrable ((B i).indicator fun _ => (1 : ℝ)) μ := fun i => (integrable_const 1).indicator (hB i)
  have jA := integrable_finsetSum s fun i _ => iA i
  have jB := integrable_finsetSum t fun i _ => iB i
  have e1 : ∫ e, ((a : ℝ) * ∑ i ∈ s, (A i).indicator (fun _ => (1 : ℝ)) e + b * ∑ i ∈ t, (B i).indicator (fun _ => (1 : ℝ)) e) ∂μ =
      (a : ℝ) * ∑ i ∈ s, μ.real (A i) + b * ∑ i ∈ t, μ.real (B i) := by
    rw [integral_add (jA.const_mul _) (jB.const_mul _), integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => iA i,
      integral_finsetSum _ fun i _ => iB i]
    simp only [integral_indicator_const _ (hA _), integral_indicator_const _ (hB _), smul_eq_mul, mul_one]
  have e2 : ∫ _, (N : ℝ) ∂μ = N := by simp
  rw [← e1, ← e2] at h
  refine absurd h (not_lt.2 (integral_mono_ae (integrable_const _) ((jA.const_mul _).add (jB.const_mul _)) ?_))
  filter_upwards [hP] with e he
  have := k e he
  rw [sum_ind, sum_ind]
  exact_mod_cast this

/-! ### The labelling by a frame -/

variable {V : Type} [Fintype V] {x : V → E} {e : Fin 3 → E}

/-- What almost every frame satisfies. -/
structure Fine (x : V → E) (e : Fin 3 → E) : Prop where
  on : Orthonormal ℝ e
  top : ∀ v, ∃ i, Top e (x v) i
  half : ∀ v i, ab e (x v) i ^ 2 ≠ 1 / 2

theorem ae_fine {μ : Measure (Fin 3 → E)} (hμ : Uniform μ) (hx : Rays x) : ∀ᵐ e ∂μ, Fine x e := by
  have h1 : ∀ᵐ e ∂μ, ∀ v, HoleLimits.Gen (HoleLimits.coo e (x v)) := ae_all_iff.2 fun v => HoleLimits.ae_gen_frame hμ (hx.ne_zero v)
  have h2 := FrameCover.Uniform.generic (x := x) (T := {univ}) hμ hx.ne_zero
  filter_upwards [hμ.orthonormal, h1, h2] with e a b c
  refine ⟨a, fun v => ?_, fun v i => c v (by simp [rays]) i⟩
  obtain ⟨j, -, hj⟩ := exists_max_image (univ : Finset (Fin 3)) (fun i => |⟪x v, e i⟫_ℝ|) univ_nonempty
  refine ⟨j, (top_iff (hx.ne_zero v)).2 fun k hk => lt_of_le_of_ne (hj k (mem_univ k)) ((b v).2 k j hk)⟩

/-- The label of a ray: the index of its largest coordinate. -/
noncomputable def lb (x : V → E) (e : Fin 3 → E) (v : V) : Fin 3 := if h : ∃ i, Top e (x v) i then h.choose else 0

theorem lb_top (F : Fine x e) (v : V) : Top e (x v) (lb x e v) := by
  unfold lb; rw [dif_pos (F.top v)]; exact (F.top v).choose_spec

theorem same_iff (F : Fine x e) {v w : V} : Same e (x v) (x w) ↔ lb x e v = lb x e w := by
  constructor
  · rintro ⟨i, h1, h2⟩; rw [(lb_top F v).uniq h1, (lb_top F w).uniq h2]
  · intro h; exact ⟨_, lb_top F v, h ▸ lb_top F w⟩

theorem Same.symm {u v : E} (h : Same e u v) : Same e v u := by obtain ⟨i, a, b⟩ := h; exact ⟨i, b, a⟩

/-- Two rays have at most one common perpendicular. -/
theorem uniq (hx : Rays x) {a b c d : V} (hab : a ≠ b) (ca : (orthGraph x).Adj c a) (cb : (orthGraph x).Adj c b)
    (da : (orthGraph x).Adj d a) (db : (orthGraph x).Adj d b) : c = d := by
  have z : ∀ {v w : V}, (orthGraph x).Adj v w → D (co x v) (co x w) = 0 := fun h => by rw [D_co]; exact h.2
  obtain ⟨r, hr⟩ := par_of_two (co_X hx hab) (co_ne hx c) (z ca.symm) (z cb.symm) (z da.symm) (z db.symm)
  exact (co_par hx hr).symm

theorem nice (hx : Rays x) (F : Fine x e) : Nice (orthGraph x) (lb x e) where
  uniq a b c d h1 h2 h3 h4 h5 := uniq hx h1 h2 h3 h4 h5
  tri a b c h1 h2 h3 := no_mono F.on (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero c) h1.1.2 h3.2 h2.1.2 (lb_top F a) (h1.2 ▸ lb_top F b)
    ((h1.2.trans h2.2) ▸ lb_top F c)

theorem threeHoles (h : Ind3 (orthGraph x)) : ThreeHoles x := h

/-- The event that the edge `s` is a conflict. -/
def Ev (x : V → E) (s : Sym2 V) : Set (Fin 3 → E) := {e | Same e (x s.out.1) (x s.out.2)}

theorem ev_iff {v w : V} : e ∈ Ev x s(v, w) ↔ Same e (x v) (x w) := by
  have h : s(s(v, w).out.1, s(v, w).out.2) = s(v, w) := Quot.out_eq _
  rcases Sym2.eq_iff.1 h with k | k
  · unfold Ev; rw [Set.mem_ofPred_eq, k.1, k.2]
  · unfold Ev; rw [Set.mem_ofPred_eq, k.1, k.2]; exact ⟨Same.symm, Same.symm⟩

theorem out_adj {s : Sym2 V} (hs : s ∈ (orthGraph x).edgeFinset) : (orthGraph x).Adj s.out.1 s.out.2 := by
  have h : s(s.out.1, s.out.2) = s := Quot.out_eq _
  rw [← h, SimpleGraph.mem_edgeFinset] at hs; exact hs

theorem cs_eq (F : Fine x e) : Cs (orthGraph x) (lb x e) = (orthGraph x).edgeFinset.filter fun s => e ∈ Ev x s := by
  ext s
  refine Sym2.ind (fun v w => ?_) s
  rw [mem_Cs, mem_filter, ev_iff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, same_iff F]; rfl

theorem sum_ev (H1 : EdgeChance) {μ : Measure (Fin 3 → E)} (hμ : Uniform μ) (hx : Rays x) :
    ∑ s ∈ (orthGraph x).edgeFinset, μ.real (Ev x s) ≤ angles x * 0.05018771 := by
  rw [angles, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun s hs => H1 μ hμ _ _ (hx.ne_zero _) (hx.ne_zero _) (out_adj hs).2

/-! ### 062f -/

/-- The event that the edge `s` is a flagged conflict. -/
def Fl (x : V → E) (s : Sym2 V) : Set (Fin 3 → E) :=
  {e | Same e (x s.out.1) (x s.out.2) ∧ ∃ w, (orthGraph x).Adj w s.out.1 ∧ (orthGraph x).Adj w s.out.2 ∧ Gp (ab e (x w))}

theorem meas_fl (s : Sym2 V) : MeasurableSet (Fl x s) := by
  have : Fl x s = {e | Same e (x s.out.1) (x s.out.2)} ∩ ⋃ w, ⋃ (_ : (orthGraph x).Adj w s.out.1 ∧ (orthGraph x).Adj w s.out.2), {e | Gp (ab e (x w))} := by
    ext e; simp [Fl, and_assoc]
  rw [this]
  exact (meas_same _ _).inter (MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun _ => meas_gp _)

theorem fl_le (H2 : FlagChance) {μ : Measure (Fin 3 → E)} (hμ : Uniform μ) (hx : Rays x) {s : Sym2 V} (hs : s ∈ (orthGraph x).edgeFinset) :
    μ.real (Fl x s) ≤ 0.001753 := by
  have := hμ.prob
  have a := out_adj hs
  by_cases h : ∃ w, (orthGraph x).Adj w s.out.1 ∧ (orthGraph x).Adj w s.out.2
  · obtain ⟨w, w1, w2⟩ := h
    refine le_trans (measureReal_mono ?_) (H2 μ hμ _ _ _ (hx.ne_zero s.out.1) (hx.ne_zero s.out.2) (hx.ne_zero w) a.2 w1.2 w2.2)
    rintro e ⟨h1, u, u1, u2, u3⟩
    obtain rfl := uniq hx a.1 u1 u2 w1 w2
    exact ⟨h1, u3⟩
  · have : Fl x s = ∅ := Set.eq_empty_of_forall_notMem fun e he => h ⟨he.2.choose, he.2.choose_spec.1, he.2.choose_spec.2.1⟩
    rw [this, measureReal_empty]; norm_num

/-- A bridge has a flagged conflict. -/
theorem flagged (hx : Rays x) (F : Fine x e) {a b f g h j : V} (B : Bridge (orthGraph x) (lb x e) a b f g h j) :
    ∃ s ∈ (orthGraph x).edgeFinset, e ∈ Fl x s := by
  have key : ∀ {a f g : V}, (orthGraph x).Adj a f → (orthGraph x).Adj a g → Cf (orthGraph x) (lb x e) f g → Gp (ab e (x a)) →
      ∃ s ∈ (orthGraph x).edgeFinset, e ∈ Fl x s := fun {a f g} h1 h2 h3 h4 => by
    refine ⟨s(f, g), by rw [SimpleGraph.mem_edgeFinset]; exact h3.1, ev_iff.2 ((same_iff F).2 h3.2), a, ?_⟩
    have h : s(s(f, g).out.1, s(f, g).out.2) = s(f, g) := Quot.out_eq _
    rcases Sym2.eq_iff.1 h with k | k <;> rw [k.1, k.2]
    exacts [⟨h1, h2, h4⟩, ⟨h2, h1, h4⟩]
  rcases one_small F.on (hx.ne_zero a) (hx.ne_zero b) B.xy.1.2 (lb_top F a) (B.xy.2 ▸ lb_top F b) (F.half a) (F.half b) with k | k
  · exact key B.xf B.xg B.fg k
  · exact key B.yh B.yj B.hj k

theorem through77 (H1 : EdgeChance) (H2 : FlagChance) : Through77 := by
  intro V _ x hx hm
  obtain ⟨μ, hμ⟩ := exists_uniform
  have := hμ.prob
  have s1 := sum_ev H1 hμ hx
  have s2 : ∑ s ∈ (orthGraph x).edgeFinset, μ.real (Fl x s) ≤ angles x * 0.001753 := by
    rw [angles, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun s hs => fl_le H2 hμ hx hs
  have hm' : (angles x : ℝ) ≤ 77 := by exact_mod_cast hm
  obtain ⟨e, F, he⟩ := pick_frame (ae_fine hμ hx) (orthGraph x).edgeFinset (orthGraph x).edgeFinset (A := Ev x) (B := Fl x)
    (fun s => meas_same _ _) meas_fl 1 1 4 (by push_cast; norm_num at s1 s2 ⊢; linarith)
  rw [← cs_eq F] at he
  rcases ind3_or_bridge (nice hx F) (by omega) with h | ⟨a, b, f, g, h, j, B⟩
  · exact threeHoles h
  exfalso
  have c : (Cs (orthGraph x) (lb x e)).card = 3 := by
    have all := B.all (nice hx F) (by omega)
    obtain ⟨n1, n2, n3, n4, n5, n6, -⟩ := B.ne (nice hx F)
    obtain ⟨m1, m2, -⟩ := B.symm.ne (nice hx F)
    rw [all, card_insert_of_notMem, card_pair]
    · intro k; rcases Sym2.eq_iff.1 k with k | k
      exacts [n3 k.1, n4 k.1]
    · simp only [mem_insert, mem_singleton, Sym2.eq_iff]
      rintro ((k | k) | (k | k))
      exacts [n2 k.2, n1 k.2, m1 k.1, m2 k.1]
  obtain ⟨s, hs, hs'⟩ := flagged hx F B
  have : 0 < ((orthGraph x).edgeFinset.filter fun s => e ∈ Fl x s).card := card_pos.2 ⟨s, mem_filter.2 ⟨hs, hs'⟩⟩
  omega

theorem angles_30 (hx : Rays x) (hn : Fintype.card V ≤ 30) : angles x ≤ 75 := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
  · have := cauchy hx
    rw [h] at this
    have : (2 * angles x : ℤ) ^ 2 ≤ 0 := by simpa using this
    have : (angles x : ℤ) = 0 := by nlinarith [sq_nonneg (angles x : ℤ)]
    omega
  · have b := SeventyFive.bound_pos V x hx h
    have h1 : (1 : ℤ) ≤ Fintype.card V := by exact_mod_cast h
    have h2 : (Fintype.card V : ℤ) ≤ 30 := by exact_mod_cast hn
    have : (336 * angles x : ℤ) ≤ 11 * 30 ^ 2 + 529 * 30 - 250 := b.trans (by nlinarith)
    omega

theorem through30 (H1 : EdgeChance) (H2 : FlagChance) : Through30 := fun V _ x hx hn =>
  through77 H1 H2 V x hx ((angles_30 hx hn).trans (by norm_num))

/-! ### 062g -/

/-- The event of a possible bridge. -/
def Bv (x : V → E) (q : (V × V) × (Sym2 V × Sym2 V)) : Set (Fin 3 → E) := {e | Same e (x q.1.1) (x q.1.2)} ∩ (Ev x q.2.1 ∩ Ev x q.2.2)

theorem bv_le (H3 : BridgeChance) {μ : Measure (Fin 3 → E)} (hμ : Uniform μ) (hx : Rays x) {q : (V × V) × (Sym2 V × Sym2 V)}
    (hq : q ∈ brs (orthGraph x)) : μ.real (Bv x q) ≤ 0.000289 := by
  obtain ⟨⟨a, b⟩, t, u⟩ := q
  simp only [brs, mem_filter, mem_univ, true_and] at hq
  obtain ⟨h1, -, -, ⟨h2, -⟩, h3, -⟩ := hq
  have ot : s(t.out.1, t.out.2) = t := Quot.out_eq _
  have ou : s(u.out.1, u.out.2) = u := Quot.out_eq _
  rw [← ot, mem_ba] at h2
  rw [← ou, mem_ba] at h3
  exact H3 μ hμ _ _ _ _ _ _ (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero t.out.1) (hx.ne_zero t.out.2) (hx.ne_zero u.out.1) (hx.ne_zero u.out.2)
    h1.2 h2.1.2 h3.1.2 h2.2.1.2 h2.2.2.2 h3.2.1.2 h3.2.2.2

/-- **062g section 3**: on 31 rays with 78 or 79 right angles: `2K ≤ 428` and `2K ≤ 232`. -/
theorem bridges_31 (hx : Rays x) (hn : Fintype.card V = 31) (hm : 78 ≤ angles x) (N : Nice (orthGraph x) (lb x e)) :
    angles x ≤ 79 ∧ 121 * ((brs (orthGraph x)).card : ℤ) ≤ 11 * (11 * 93 + 99 * (2 * angles x - 155)) + 77 * (26720 - 336 * angles x) := by
  have h79 : angles x ≤ 79 := SeventyFive.table.2.2.2.2.2 V x hx hn
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have h3 : ∀ v, 3 ≤ deg x v := fun v => by
    have hd := drop (x := x) v
    have hcard : Fintype.card ({v}ᶜ : Set V) = 30 := by rw [Fintype.card_compl_set, hn]; simp
    have := angles_30 (x := fun w : ({v}ᶜ : Set V) => x w)
      ⟨fun w => hx.ne_zero w, fun a b hab => hx.not_parallel a b fun e => hab (Subtype.ext e)⟩ hcard.le
    omega
  have w := SeventyFive.weightedBound V x hx h3
  rw [hn] at w
  have w' : ∑ v, SeventyFive.wt (deg x v) ≤ 26720 - 336 * angles x := by push_cast at w; linarith
  have h12 : ∀ v, deg x v ≤ 12 := fun v => by
    by_contra k
    have one := single_le_sum (f := fun v => SeventyFive.wt (deg x v)) (fun v _ => SeventyFive.wt_nonneg _) (mem_univ v)
    have big : 616 ≤ SeventyFive.wt (deg x v) := by
      have : (13 : ℤ) ≤ deg x v := by exact_mod_cast (by omega : 13 ≤ deg x v)
      unfold SeventyFive.wt
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; nlinarith
    have : (78 : ℤ) ≤ angles x := by exact_mod_cast hm
    have one' : SeventyFive.wt (deg x v) ≤ ∑ v, SeventyFive.wt (deg x v) := one
    linarith
  have b := brs_bound N (fun v => h3 v) fun v => h12 v
  have hs : (∑ v, (deg x v : ℤ)) = 2 * angles x := by exact_mod_cast sum_deg
  have e1 : ∑ v, (33 + 99 * (((orthGraph x).degree v : ℤ) - 5) + 7 * SeventyFive.wt ((orthGraph x).degree v)) =
      31 * 33 + 99 * (2 * angles x - 155) + 7 * ∑ v, SeventyFive.wt (deg x v) := by
    have : ∀ v, (33 + 99 * (((orthGraph x).degree v : ℤ) - 5) + 7 * SeventyFive.wt ((orthGraph x).degree v)) =
      -462 + 99 * (deg x v : ℤ) + 7 * SeventyFive.wt (deg x v) := fun v => by unfold deg; ring
    rw [sum_congr rfl fun v _ => this v, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hs, sum_const, card_univ, hn]
    norm_num; ring
  rw [e1] at b
  refine ⟨h79, ?_⟩
  linarith

theorem through31 (H1 : EdgeChance) (H2 : FlagChance) (H3 : BridgeChance) : Through31 := by
  intro V _ x hx hn
  rcases Nat.lt_or_ge (Fintype.card V) 31 with h | h
  · exact through30 H1 H2 V x hx (by omega)
  have hn : Fintype.card V = 31 := le_antisymm hn h
  rcases Nat.lt_or_ge (angles x) 78 with hm | hm
  · exact through77 H1 H2 V x hx (by omega)
  obtain ⟨μ, hμ⟩ := exists_uniform
  have := hμ.prob
  obtain ⟨e0, F0⟩ : ∃ e, Fine x e := (ae_fine hμ hx).exists
  obtain ⟨h79, K⟩ := bridges_31 hx hn hm (nice hx F0)
  have s1 := sum_ev H1 hμ hx
  have s2 : ∑ q ∈ brs (orthGraph x), μ.real (Bv x q) ≤ (brs (orthGraph x)).card * 0.000289 := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun s hs => bv_le H3 hμ hx hs
  have mean : (2 : ℝ) * (angles x * 0.05018771) + (brs (orthGraph x)).card * 0.000289 < 8 := by
    rcases (by omega : angles x = 78 ∨ angles x = 79) with k | k <;> rw [k] at K ⊢
    · have : (brs (orthGraph x)).card ≤ 428 := by omega
      have : ((brs (orthGraph x)).card : ℝ) ≤ 428 := by exact_mod_cast this
      push_cast; linarith
    · have : (brs (orthGraph x)).card ≤ 232 := by omega
      have : ((brs (orthGraph x)).card : ℝ) ≤ 232 := by exact_mod_cast this
      push_cast; linarith
  obtain ⟨e, F, he⟩ := pick_frame (ae_fine hμ hx) (orthGraph x).edgeFinset (brs (orthGraph x)) (A := Ev x) (B := Bv x)
    (fun s => meas_same _ _) (fun q => (meas_same _ _).inter ((meas_same _ _).inter (meas_same _ _))) 2 1 8 (by push_cast; linarith)
  rw [← cs_eq F] at he
  have N := nice hx F
  have c3 : (Cs (orthGraph x) (lb x e)).card ≤ 3 := by omega
  rcases ind3_or_bridge N c3 with h | ⟨a, b, f, g, h, j, B⟩
  · exact threeHoles h
  have z := fun v => hx.ne_zero v
  have lab : ∀ {a b f g h j}, Bridge (orthGraph x) (lb x e) a b f g h j → lb x e f = lb x e h ∧
      ∀ z, (orthGraph x).Adj a z → (orthGraph x).Adj b z → lb x e z = lb x e f := fun {a b f g h j} B => by
    obtain ⟨l1, l2⟩ := bridge_labels F.on (z a) (z b) (z f) (z g) (z h) (z j) B.xy.1.2 B.fg.1.2 B.hj.1.2 B.xf.2 B.xg.2 B.yh.2 B.yj.2
      (lb_top F a) (B.xy.2 ▸ lb_top F b) (lb_top F f) (B.fg.2 ▸ lb_top F g) (lb_top F h) (B.hj.2 ▸ lb_top F j)
    exact ⟨l1, fun w w1 w2 => (lb_top F w).uniq (l2 _ (z w) w1.2 w2.2)⟩
  by_cases ea : El (orthGraph x) a
  swap
  · exact threeHoles (relabel N B c3 (lab B).2 (lab B).1 (by unfold El at ea; omega))
  by_cases eb : El (orthGraph x) b
  swap
  · exact threeHoles (relabel N B.symm c3 (lab B.symm).2 (lab B.symm).1 (by unfold El at eb; omega))
  exfalso
  obtain ⟨n1, n2, n3, n4, n5, n6, -⟩ := B.ne N
  obtain ⟨m1, m2, -⟩ := B.symm.ne N
  have c : (Cs (orthGraph x) (lb x e)).card = 3 := by
    rw [B.all N c3, card_insert_of_notMem, card_pair]
    · intro k; rcases Sym2.eq_iff.1 k with k | k
      exacts [n3 k.1, n4 k.1]
    · simp only [mem_insert, mem_singleton, Sym2.eq_iff]
      rintro ((k | k) | (k | k))
      exacts [n2 k.2, n1 k.2, m1 k.1, m2 k.1]
  have two : 2 ≤ ((brs (orthGraph x)).filter fun q => e ∈ Bv x q).card := by
    have sm : ∀ {v w}, Cf (orthGraph x) (lb x e) v w → Same e (x v) (x w) := fun h => (same_iff F).2 h.2
    rw [← card_pair (show ((a, b), (s(f, g), s(h, j))) ≠ ((b, a), (s(h, j), s(f, g))) from fun k => B.xy.1.ne (by simpa using congrArg (fun q => q.1.1) k))]
    refine card_le_card fun q hq => ?_
    rcases mem_insert.1 hq with rfl | hq
    · refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, B.xy.1, ea, eb, ⟨mem_ba.2 ⟨B.fg.1, B.xf, B.xg⟩, ?_⟩, mem_ba.2 ⟨B.hj.1, B.yh, B.yj⟩, ?_⟩,
        sm B.xy, ev_iff.2 (sm B.fg), ev_iff.2 (sm B.hj)⟩
      · simp [n1, n2]
      · simp [m1, m2]
    · rw [mem_singleton.1 hq]
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, B.xy.1.symm, eb, ea, ⟨mem_ba.2 ⟨B.hj.1, B.yh, B.yj⟩, ?_⟩, mem_ba.2 ⟨B.fg.1, B.xf, B.xg⟩, ?_⟩,
        (sm B.xy).symm, ev_iff.2 (sm B.hj), ev_iff.2 (sm B.fg)⟩
      · simp [m1, m2]
      · simp [n1, n2]
  omega

/-- The holes as a fourth label. -/
theorem fourLabels (h : ThreeHoles x) : FourLabels x := by
  obtain ⟨H, h1, h2, c, hc⟩ := h
  refine ⟨fun v => if v ∈ H then 3 else (c v).castSucc, fun v w hvw => ?_, ?_⟩
  · dsimp only
    have l : ∀ i : Fin 3, i.castSucc ≠ (3 : Fin 4) := by decide
    split_ifs with a b b
    · exact fun _ => h2 v a w b hvw
    · exact (l _).symm
    · exact l _
    · exact fun k => hc v w a b hvw (Fin.castSucc_injective _ k)
  · have l : ∀ i : Fin 3, i.castSucc ≠ (3 : Fin 4) := by decide
    have : {v | (if v ∈ H then (3 : Fin 4) else (c v).castSucc) = 3} = (H : Set V) := by
      ext v; by_cases a : v ∈ H <;> simp [a, l]
    rw [this, Set.ncard_coe_finset]; exact h1

end IndependentHoles
