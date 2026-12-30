import ThreeOnAPlane.Cores
import ThreeOnAPlane.Merge

/-! # The classification: a plane of rays that cannot all be 0, on at most twenty rays (math-model 053, sections 1 to 3) -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive EighteenActive TwoZeros

namespace ThreeOnAPlane

variable {Y : Type} {y : Y → E}

/-! ### One ray: never forced to 1 -/

/-- On at most twenty rays there is a colouring, and every ray is 0 in some colouring. -/
theorem some_zero (h : Searches) [Fintype Y] (hy : IsRays y) (hc : Fintype.card Y ≤ 20) :
    (∃ c, IsColouring y Set.univ c) ∧ ∀ a, ∃ c, IsColouring y Set.univ c ∧ a ∉ c := by
  classical
  -- a forced 0 leaves two of its side rays free
  have key : ∀ v, Forced y v → ∀ a, Orth y v a → ∃ c, IsColouring y Set.univ c ∧ a ∉ c := fun v hv a ha => by
    obtain ⟨c, h1, h2, -⟩ := (forced_unique h hy hc hv).2.zero_zero hy ha ha
    exact ⟨c, h1, h2⟩
  have ex : ∃ c, IsColouring y Set.univ c := by
    by_contra hno
    push Not at hno
    by_cases he : IsEmpty Y
    · exact hno ∅ ⟨fun _ _ => trivial, fun v => (he.false v).elim, fun T => (he.false (T 0)).elim⟩
    · obtain ⟨v⟩ := not_isEmpty_iff.1 he
      have hv : Forced y v := fun c hc' => (hno c hc').elim
      have h4 := (forced_no_base h hy hc hv).2
      obtain ⟨a, ha⟩ : {w | Orth y v w}.Nonempty := by
        rw [Set.nonempty_iff_ne_empty]; intro e; rw [e] at h4; simp at h4
      obtain ⟨c, h1, -⟩ := key v hv a ha
      exact hno c h1
  refine ⟨ex, fun a => ?_⟩
  by_contra hno
  push Not at hno
  by_cases hn : ∃ v, Orth y v a
  · obtain ⟨v, hv⟩ := hn
    obtain ⟨c, h1, h2⟩ := key v (fun c hc' hvc => hc'.not_orth v hvc a (hno c hc') (hy.ne_of_orth hv) hv) a hv
    exact h2 (hno c h1)
  · push Not at hn
    obtain ⟨c, h1⟩ := ex
    refine hno (c \ {a}) ⟨fun _ _ => trivial, fun v hv w hw => h1.not_orth v hv.1 w hw.1, fun T hT _ => ?_⟩ |>.2 rfl
    obtain ⟨i, hi⟩ := h1.meets T hT fun _ => trivial
    refine ⟨i, hi, fun e => ?_⟩
    have e : T i = a := e
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := by fin_cases i <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    exact hn (T j) (e ▸ hT j i hj)

/-! ### The normal -/

/-- **Cutting at the normal** (section 1).  If the plane at a right angle to `n` cannot be 0, then `n` is forced to 0:
it is a ray `v` of the set already, or is added as one more ray `v`. -/
theorem adjoin [Fintype Y] (hy : IsRays y) {n : E} (hn : n ≠ 0) (hz : ¬CanBeZero y (plane y n)) :
    ∃ (Z : Type) (_ : Fintype Z) (z : Z → E) (v : Z) (f : Y → Z), IsRays z ∧ Function.Injective f ∧
      (∀ w, z (f w) = y w) ∧ Dir (z v) n ∧ Forced z v ∧ (∀ u, u = v ∨ ∃ w, f w = u) ∧
      Fintype.card Z ≤ Fintype.card Y + 1 := by
  classical
  by_cases hp : ∃ j, ∃ r : ℝ, y j = r • n
  · obtain ⟨j, r, hj⟩ := hp
    have hd : Dir (y j) n := ⟨r, by rintro rfl; exact hy.ne_zero j (by rw [hj, zero_smul]), hj⟩
    refine ⟨Y, inferInstance, y, j, id, hy, Function.injective_id, fun _ => rfl, hd, fun c hc hjc => hz ⟨c, hc,
      fun w hw hwc => ?_⟩, fun u => Or.inr ⟨u, rfl⟩, Nat.le_succ _⟩
    have o : Orth y j w := (hd.zero_iff _).2 hw
    exact hc.not_orth j hjc w hwc (hy.ne_of_orth o) o
  · push Not at hp
    refine ⟨Option Y, inferInstance, fun o => o.elim n y, none, some, ⟨fun o => ?_, fun o o' hne r => ?_⟩,
      Option.some_injective _, fun _ => rfl, Dir.refl _, fun c hc hpc => hz ⟨_, add_perp.isColouring_some hc,
      fun w hw hwc => hc.not_orth none hpc (some w) hwc (by simp) hw⟩, fun u => ?_, by rw [Fintype.card_option]⟩
    · cases o
      exacts [hn, hy.ne_zero _]
    · cases o <;> cases o'
      · exact absurd rfl hne
      · exact hp _ r
      · rename_i j
        intro e
        have e : n = r • y j := e
        have r0 : r ≠ 0 := by rintro rfl; exact hn (by rw [e, zero_smul])
        exact hp j r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
      · exact hy.not_parallel _ _ (fun e => hne (congrArg some e)) r
    · cases u
      exacts [Or.inl rfl, Or.inr ⟨_, rfl⟩]

/-! ### Fifteen active rays -/

/-- Nineteen rays of the pointed fifteen among at most twenty rays: the four marked rays are the core of their plane. -/
theorem four_of [Fintype Y] (hy : IsRays y) (hc : Fintype.card Y ≤ 20) {l : ℕ → Y} (hl : Set.InjOn l (Set.Iio 19))
    {L : E ≃ₗᵢ[ℝ] E} (hL : ∀ i < 19, Dir (y (l i)) (L (ex i))) :
    Core y (L (ex 19)) (l '' ({8, 10, 15, 18} : Finset ℕ)) := by
  classical
  refine coreFour hy hL fun w w' hw hw' => ?_
  by_contra hne
  have h1 : ((Finset.range 19).image l).card = 19 := by
    rw [Finset.card_image_of_injOn (by simpa using hl), Finset.card_range]
  have h2 : w' ∉ (Finset.range 19).image l := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]; exact hw'
  have h3 : w ∉ insert w' ((Finset.range 19).image l) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and]; exact ⟨hne, hw⟩
  have := Finset.card_le_univ (insert w (insert w' ((Finset.range 19).image l)))
  rw [Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2, h1] at this
  omega

/-- The same from the twenty rays with the pole in a larger set. -/
theorem four_back [Fintype Y] (hy : IsRays y) (hc : Fintype.card Y ≤ 20) {n : E} {Z : Type} {z : Z → E} {v : Z}
    {f : Y → Z} (hf : ∀ w, z (f w) = y w) (hv : Dir (z v) n) (hu : ∀ u, u = v ∨ ∃ w, f w = u) {l : ℕ → Z}
    (hl : Set.InjOn l (Set.Iio 20)) (h19 : l 19 = v) {L : E ≃ₗᵢ[ℝ] E} (hL : ∀ i < 20, Dir (z (l i)) (L (ex i))) :
    ∃ l' : ℕ → Y, HasCopy y 19 ex l' ∧ Core y n (l' '' ({8, 10, 15, 18} : Finset ℕ)) := by
  have hex : ∀ i < 19, ∃ w, f w = l i := fun i hi => (hu (l i)).resolve_left fun e => by
    have := hl (show i ∈ Set.Iio 20 from by simp; omega) (show 19 ∈ Set.Iio 20 from by simp) (e.trans h19.symm)
    omega
  choose l0 hl0 using hex
  let l' : ℕ → Y := fun i => if hi : i < 19 then l0 i hi else l0 0 (by norm_num)
  have hl' : ∀ i < 19, f (l' i) = l i := fun i hi => by simp only [l', hi, dite_true]; exact hl0 i hi
  have hd : ∀ i < 19, Dir (y (l' i)) (L (ex i)) := fun i hi => by
    rw [← hf, hl' i hi]; exact hL i (by omega)
  have hi : Set.InjOn l' (Set.Iio 19) := fun i hi j hj e => by
    have hi : i < 19 := hi
    have hj : j < 19 := hj
    exact hl (show i ∈ Set.Iio 20 from by simp; omega) (show j ∈ Set.Iio 20 from by simp; omega)
      (by rw [← hl' i hi, ← hl' j hj, e])
  have hn : Dir n (L (ex 19)) := hv.symm.trans (by rw [← h19]; exact hL 19 (by norm_num))
  have hC := four_of hy hc hi hd
  refine ⟨l', ⟨hi, L, hd⟩, ⟨?_, hC.blocks, ?_⟩⟩
  · rw [plane_dir hn]; exact hC.sub
  · rw [plane_dir hn]; exact hC.single

/-! ### The classification -/

/-- **The four possibilities** for at most twenty rays whose rays at a right angle to `n` cannot all be 0; `S` is the
least set of these rays that cannot be 0.
* `pair`: exactly two rays in the plane, twenty rays in all;
* `caseA`: the example of 051c with its three rays 17, 18, 19 in the plane, `S = {17, 18}`;
* `caseB`: the example B, `S = {17, 18, 19}`;
* `four`: the pointed fifteen with its four normals, `S = {8, 10, 15, 18}`, and at most one more ray. -/
inductive Kind [Fintype Y] (y : Y → E) (n : E) (S : Set Y) : Prop
  | pair (h : S = plane y n) (h2 : S.ncard = 2) (h20 : Fintype.card Y = 20)
  | caseA (l : ℕ → Y) (h : IsCopy y 20 vec20 l) (hS : S = l '' ({17, 18} : Finset ℕ)) (h3 : (plane y n).ncard = 3)
  | caseB (l : ℕ → Y) (h : IsCopy y 20 exB l) (hS : S = l '' ({17, 18, 19} : Finset ℕ)) (h3 : (plane y n).ncard = 3)
  | four (l : ℕ → Y) (h : HasCopy y 19 ex l) (hS : S = l '' ({8, 10, 15, 18} : Finset ℕ))

/-- **Classification** (sections 1 to 5).  At most twenty rays; the rays at a right angle to `n` cannot all be 0.  Then
they contain a least set `S` that cannot be 0, and it is one of the four of `Kind`. -/
theorem classification (h : Searches) [Fintype Y] (hy : IsRays y) (hc : Fintype.card Y ≤ 20) {n : E} (hn : n ≠ 0)
    (hz : ¬CanBeZero y (plane y n)) : ∃ S, Core y n S ∧ Kind y n S := by
  classical
  obtain ⟨⟨c0, hc0⟩, sz⟩ := some_zero h hy hc
  by_cases h2 : (plane y n).ncard ≤ 2
  · -- at most two rays in the plane
    interval_cases hk : (plane y n).ncard
    · rw [Set.ncard_eq_zero] at hk
      exact absurd ⟨c0, hc0, fun w hw => by rw [hk] at hw; exact hw.elim⟩ hz
    · obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hk
      obtain ⟨c, hc1, hc2⟩ := sz a
      exact absurd ⟨c, hc1, fun w hw => by rw [ha] at hw; rw [Set.mem_singleton_iff.1 hw]; exact hc2⟩ hz
    · obtain ⟨a, b, hab, ha⟩ := Set.ncard_eq_two.1 hk
      have hf : ∀ c, IsColouring y Set.univ c → a ∈ c ∨ b ∈ c := fun c hc => by
        by_contra hno
        push Not at hno
        refine hz ⟨c, hc, fun w hw => ?_⟩
        rw [ha] at hw
        rcases hw with rfl | hw
        exacts [hno.1, by rw [Set.mem_singleton_iff.1 hw]; exact hno.2]
      have h20 := zeroZeroNeeds_twenty h.1 h.2.1 h.2.2 Y y a b hy hab hf
      refine ⟨plane y n, ⟨subset_rfl, hz, fun x hx => ?_⟩, .pair rfl hk (by omega)⟩
      rw [ha] at hx ⊢
      rcases hx with rfl | hx
      · obtain ⟨c, hc1, hc2⟩ := sz b
        refine ⟨c, hc1, (hf c hc1).resolve_right hc2, fun w hw hne => ?_⟩
        rcases hw with rfl | hw
        exacts [absurd rfl hne, by rw [Set.mem_singleton_iff.1 hw]; exact hc2]
      · rw [Set.mem_singleton_iff.1 hx]
        obtain ⟨c, hc1, hc2⟩ := sz a
        refine ⟨c, hc1, (hf c hc1).resolve_left hc2, fun w hw hne => ?_⟩
        rcases hw with rfl | hw
        exacts [hc2, absurd (Set.mem_singleton_iff.1 hw) hne]
  -- at least three rays in the plane
  obtain ⟨Z, _, z, v, f, rz, fi, hf, hv, hF, hu, hZ⟩ := adjoin hy hn hz
  have hside : (sides z v).card = (plane y n).ncard := by
    rw [← Set.ncard_coe_finset, ← Set.InjOn.ncard_image (f := f) (s := plane y n) fi.injOn]
    congr 1
    ext u
    simp only [sides, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨w, rfl⟩ := (hu u).resolve_left h1
      refine ⟨w, ?_, rfl⟩
      rw [hf] at h2
      exact (hv.symm.zero_iff _).2 (sym0 h2)
    · rintro ⟨w, hw, rfl⟩
      have o : ⟪z v, z (f w)⟫_ℝ = 0 := by rw [hf]; exact (hv.zero_iff _).2 hw
      exact ⟨fun e => rz.ne_zero v (inner_self_eq_zero.1 (by rwa [e] at o)), sym0 o⟩
  have hce := card_eq rz v
  have h15 := h.1.1 _ _ _ _ (ghz_of_forced rz hF).active fun w => w.2
  have four : ∀ (w : Z) (hvw : v ≠ w), Forced (fun u : {u // u ≠ w} => z u.1) ⟨v, hvw⟩ → 4 ≤ (plane y n).ncard ∧
      ∃ S, Core y n S ∧ Kind y n S := by
    -- a ray can be left out: twenty rays with a forced 0
    intro w hvw hFw
    have hr := isRays_ne rz w
    have hcw : Fintype.card {u // u ≠ w} ≤ 20 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    obtain ⟨h20, L, l, hl, h19, hL⟩ := forced_unique h hr hcw hFw
    obtain ⟨l', hl', hC⟩ := four_back hy hc hf hv hu (l := fun i => (l i).1)
      (fun i hi j hj e => hl.injOn hi hj (Subtype.ext e)) (congrArg Subtype.val h19) hL
    refine ⟨?_, _, hC, .four l' hl' rfl⟩
    have h4 := (forced_no_base h hr hcw hFw).2
    rw [← hside, ← h4, ← Set.InjOn.ncard_image Subtype.val_injective.injOn, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
    rintro _ ⟨u, hu, rfl⟩
    have hu : ⟪z v, z u.1⟫_ℝ = 0 := hu
    simp only [sides, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun e => rz.ne_zero v (inner_self_eq_zero.1 (by rwa [e] at hu)), sym0 hu⟩
  have ne_active : ∀ w : {w // Active z (z v) w}, v ≠ w.1 := fun w e => w.2.2 1 (by rw [← e, one_smul])
  have hm : Fintype.card {w // Active z (z v) w} = 15 ∨ Fintype.card {w // Active z (z v) w} = 16 ∨
      Fintype.card {w // Active z (z v) w} = 17 := by omega
  rcases hm with hm | hm | hm
  · -- fifteen active rays
    obtain ⟨L, l, hl, h19, hL⟩ := known_of_fifteen h.1.2 rz hF hm
    obtain ⟨l', hl', hC⟩ := four_back hy hc hf hv hu hl h19 hL
    exact ⟨_, hC, .four l' hl' rfl⟩
  · -- sixteen: one can be left out, or there are five rays in the plane
    rcases two_cases h.1 h.2.1 (ghz_of_forced rz hF).active (fun w => w.2) hm (bases_active Set.subset_union_left) with
      ⟨w, hw, -⟩ | ⟨l, hP, hl⟩
    · exact (four w.1 (ne_active w) (forced_without (ne_active w) hw)).2
    · have := five_sides rz hF (l := fun i => (l i).1) hP (fun i _ => (l i).2.1) fun w hw => by
        obtain ⟨i, hi, e⟩ := hl ⟨w, hw⟩
        exact ⟨i, hi, congrArg Subtype.val e⟩
      omega
  -- seventeen active rays and three rays in the plane
  have h3 : (sides z v).card = 3 := by omega
  by_cases hmin : ∃ w, IsGHZ (fun u : {u // u ≠ w} => z u.1.1) (z v)
      (without (activeContexts z (z v) (bases z ∪ {{v}})) w)
  · obtain ⟨w, hw⟩ := hmin
    have := (four w.1 (ne_active w) (forced_without (ne_active w) hw)).1
    omega
  push Not at hmin
  obtain ⟨g, hg, l, hl, hP, hk⟩ := h.2.2 _ _ _ _
    ⟨(ghz_of_forced rz hF).active, fun w => w.2, hm, bases_active Set.subset_union_left, hmin⟩
  obtain ⟨a, b, d, hab, had, hbd, habd⟩ := Finset.card_eq_three.1 h3
  let t : ℕ → Z := fun i => if i = 0 then a else if i = 1 then b else d
  have tm : ∀ i, t i ∈ sides z v := fun i => by
    rw [habd]; simp only [t]; split_ifs <;> simp
  have tinj : ∀ i < 3, ∀ j < 3, t i = t j → i = j := by
    intro i hi j hj e
    interval_cases i <;> interval_cases j <;> simp [t, hab, had, hbd, hab.symm, had.symm, hbd.symm] at e ⊢
  have tne : ∀ i, t i ≠ v := fun i => by
    have := tm i; simp only [sides, Finset.mem_filter] at this; exact this.2.1
  have k8 := (three_clash g hg).1
  obtain ⟨π, hπ, hAB⟩ := only_two (s := fun i => z (t i)) hg hP (fun i _ => rz.ne_zero _)
    (fun i _ => by have := tm i; simp only [sides, Finset.mem_filter] at this; exact this.2.2)
    (fun i hi j hj hij r => rz.not_parallel _ _ (fun e => hij (tinj i hi j hj e)) r) (fun i hi => by
      obtain ⟨T, hT, hT'⟩ := hk i hi
      have hne : l (2 * i) ≠ l (2 * i + 1) := fun e => by
        have := hl.injOn (show 2 * i ∈ Set.Iio 17 from by simp; omega)
          (show 2 * i + 1 ∈ Set.Iio 17 from by simp; omega) e
        omega
      have eT : T = {l (2 * i), l (2 * i + 1)} := by ext w; simpa using hT' w
      obtain ⟨w, hw, hwT⟩ := third_of_context hT (by rw [eT]; exact Finset.card_pair hne)
      have h1 := hwT (l (2 * i)) (by simp [eT])
      have h2 := hwT (l (2 * i + 1)) (by simp [eT])
      rw [habd] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [⟨0, by norm_num, h1, h2⟩, ⟨1, by norm_num, h1, h2⟩, ⟨2, by norm_num, h1, h2⟩])
  -- the twenty labels in `Y`
  let lab : ℕ → Z := fun i => if i < 17 then (l i).1 else t (π.getD (i - 17) 0)
  have labv : ∀ i, lab i ≠ v := fun i => by
    simp only [lab]; split_ifs
    exacts [(ne_active _).symm, tne _]
  have jl : ∀ i < 20, joinVec (fun i => z (l i).1) (fun i => z (t (π.getD i 0))) (z v) i = z (lab i) := fun i hi => by
    simp only [joinVec, lab, hi, ite_true]; split_ifs <;> rfl
  have : ∀ i, ∃ w, f w = lab i := fun i => (hu (lab i)).resolve_left (labv i)
  choose l' hl' using this
  have h20 : Fintype.card Y = 20 := by omega
  -- both cases
  have fin : ∀ {rows : List ℕ} {X : ℕ → E} {L : E ≃ₗᵢ[ℝ] E},
      Fits rows 21 (joinVec (fun i => z (l i).1) (fun i => z (t (π.getD i 0))) (z v)) →
      (∀ i < 21, Dir (joinVec (fun i => z (l i).1) (fun i => z (t (π.getD i 0))) (z v) i) (L (X i))) →
      Set.BijOn l' (Set.Iio 20) Set.univ ∧ (∀ i < 20, Dir (y (l' i)) (L (X i))) ∧ Dir n (L (X 20)) := by
    intro rows X L hFit hX
    have hinj : Set.InjOn l' (Set.Iio 20) := by
      intro i hi j hj e
      have hi : i < 20 := hi
      have hj : j < 20 := hj
      by_contra hne
      refine hFit.not_parallel i (by omega) j (by omega) hne 1 ?_
      rw [jl i hi, jl j hj, ← hl', ← hl', e, one_smul]
    refine ⟨⟨fun _ _ => trivial, hinj, ?_⟩, fun i hi => ?_, hv.symm.trans ?_⟩
    · have hI : (Finset.range 20).image l' = Finset.univ := by
        rw [← Finset.card_eq_iff_eq_univ, Finset.card_image_of_injOn (by simpa using hinj), h20, Finset.card_range]
      intro w _
      obtain ⟨i, hi, e⟩ := Finset.mem_image.1 (hI ▸ Finset.mem_univ w)
      exact ⟨i, by simpa using hi, e⟩
    · rw [← hf, hl', ← jl i hi]; exact hX i (by omega)
    · have := hX 20 (by norm_num)
      rwa [joinVec_pole le_rfl] at this
  have h3' : (plane y n).ncard = 3 := by omega
  rcases hAB with hA | hB
  · obtain ⟨L, hL⟩ := rigidA hA
    obtain ⟨g1, g2, g3⟩ := fin hA hL
    have hC := coreA hy g1 g2
    exact ⟨_, ⟨by rw [plane_dir g3]; exact hC.sub, hC.blocks, by rw [plane_dir g3]; exact hC.single⟩,
      .caseA l' ⟨g1, L, g2⟩ rfl h3'⟩
  · obtain ⟨L, hL⟩ := rigidB hB
    obtain ⟨g1, g2, g3⟩ := fin hB hL
    have hC := coreB hy g1 g2
    exact ⟨_, ⟨by rw [plane_dir g3]; exact hC.sub, hC.blocks, by rw [plane_dir g3]; exact hC.single⟩,
      .caseB l' ⟨g1, L, g2⟩ rfl h3'⟩

end ThreeOnAPlane
