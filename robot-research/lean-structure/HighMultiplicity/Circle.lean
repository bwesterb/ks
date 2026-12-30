import HighMultiplicity.Statement
import ReflectedRepairs.Table

/-!
# Circle bounds (046f, section 2)

`LS a B U`: `a` wins one of the bases `B i` and one of the `U k` beats it.  A *circle bound* `Φ` bounds the mass of every such set by a function of
the two numbers.  `quarter`: **one blocker costs at most half of what two may cost**, for every circle bound: turn the space by a
quarter about `a`; the bases stay, the blocker goes to a second one, and `a` is never beaten by both.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighMultiplicity

open Classical TriangleRules
open StarBases PatternRule Polygon TakeOver FlatBudget
open NoFourfold (Covered Shared through)
open ReflectedRepairs (mass mass_mono mass_union vv)

/-- `Φ` bounds the mass of winning one of `|ι|` bases and losing to one of `|κ|` blockers. -/
def CircleBound (Φ : ℕ → ℕ → ℝ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [Nonempty ι] (a : E) (B : ι → E × E) (U : κ → E), Around a B U →
    mass (LS a B U) ≤ Φ (Fintype.card ι) (Fintype.card κ)

lemma share_iso (L : E ≃ₗᵢ[ℝ] E) (p v : E) : share (L p) (L v) = share p v := by
  unfold share; rw [L.inner_map_map, L.norm_map]

lemma mass_iso (L : E ≃ₗᵢ[ℝ] E) {S : Set E} (mS : MeasurableSet S) : mass (L ⁻¹' S) = mass S := by
  unfold mass Measure.real; rw [(dir_preserving L).measure_preimage mS.nullMeasurableSet]

lemma mass_union_eq {S S' : Set E} (h : Disjoint S S') (m : MeasurableSet S') : mass (S ∪ S') = mass S + mass S' := by
  unfold mass; rw [measureReal_union h m]; ring

lemma share_frame {a b c : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0)
    (p : E) : ‖p‖ ^ 2 = share p a + share p b + share p c := by
  have := Frame.norm_sq ⟨norm_un ha, norm_un hb, norm_un hc, inner_un ab, inner_un ac, inner_un bc⟩ p
  rw [Polygon.share_un, Polygon.share_un, Polygon.share_un]; exact this

/-- The quarter turn about `a`: it fixes `a` and turns every vector orthogonal to `a` into one orthogonal to both. -/
lemma turn {a u : E} (ha : a ≠ 0) (hu : u ≠ 0) (au : ⟪a, u⟫_ℝ = 0) :
    ∃ L : E ≃ₗᵢ[ℝ] E, L a = a ∧ ∀ w, ⟪a, w⟫_ℝ = 0 → ⟪a, L w⟫_ℝ = 0 ∧ ⟪w, L w⟫_ℝ = 0 := by
  -- a third vector
  obtain ⟨c, hc, ac, uc⟩ : ∃ c : E, c ≠ 0 ∧ ⟪a, c⟫_ℝ = 0 ∧ ⟪u, c⟫_ℝ = 0 := by
    have hd : Module.finrank ℝ (Submodule.span ℝ {a, u} : Submodule ℝ E) < Module.finrank ℝ E := by
      have h1 : Module.finrank ℝ (Submodule.span ℝ {a, u} : Submodule ℝ E) ≤ 2 := by
        have := finrank_span_finset_le_card (R := ℝ) ({a, u} : Finset E)
        push_cast at this
        exact this.trans Finset.card_le_two
      have h2 : Module.finrank ℝ E = 3 := by simp [E]
      omega
    have : (Submodule.span ℝ {a, u} : Submodule ℝ E)ᗮ ≠ ⊥ := by
      intro h
      rw [Submodule.orthogonal_eq_bot_iff] at h
      rw [h, finrank_top] at hd; exact lt_irrefl _ hd
    obtain ⟨c, hc, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    rw [Submodule.mem_orthogonal] at hc
    exact ⟨c, h0, hc a (Submodule.subset_span (by simp)), hc u (Submodule.subset_span (by simp))⟩
  have nu := norm_un hu
  have nc := norm_un hc
  have fr : Frame (un a) (un u) (un c) := ⟨norm_un ha, nu, nc, inner_un au, inner_un ac, inner_un uc⟩
  set e := un u
  set f := un c
  have ef : ⟪e, f⟫_ℝ = 0 := fr.bc
  have fe : ⟪f, e⟫_ℝ = 0 := by rw [real_inner_comm]; exact ef
  have ee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nu]; norm_num
  have ff : ⟪f, f⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nc]; norm_num
  have ae : ⟪a, e⟫_ℝ = 0 := by show ⟪a, un u⟫_ℝ = 0; unfold un; rw [inner_smul_right, au, mul_zero]
  have af : ⟪a, f⟫_ℝ = 0 := by show ⟪a, un c⟫_ℝ = 0; unfold un; rw [inner_smul_right, ac, mul_zero]
  have re : refl (e - f) e = f := by
    have h1 : refl (e - f) (e + f) = e + f := refl_orth (by
      simp only [inner_sub_left, inner_add_right, ee, ff, ef, fe]; ring)
    have h2 : refl (e - f) (e - f) = -(e - f) := refl_self _
    rw [map_add] at h1; rw [map_sub] at h2
    have : (2:ℝ) • refl (e - f) e = (2:ℝ) • f := by 
      have := congrArg₂ (· + ·) h1 h2
      rw [two_smul, two_smul]; calc _ = _ := by abel
        _ = _ := this
        _ = _ := by abel
    exact smul_right_injective E (two_ne_zero' ℝ) this
  have rf : refl (e - f) f = e := by have := refl_refl (e - f) e; rwa [re] at this
  refine ⟨(StarBases.refl e).trans (StarBases.refl (e - f)), ?_, fun w aw => ?_⟩
  · show refl (e - f) (refl e a) = a
    rw [refl_orth (e := e) (v := a) (by rw [real_inner_comm]; exact ae),
      refl_orth (e := e - f) (v := a) (by rw [real_inner_comm, inner_sub_right, ae, af, sub_zero])]
  · -- coordinates
    have hw : w = ⟪w, e⟫_ℝ • e + ⟪w, f⟫_ℝ • f := by
      have h := fr.norm_sq (w - (⟪w, e⟫_ℝ • e + ⟪w, f⟫_ℝ • f))
      have aw' : ⟪w, un a⟫_ℝ = 0 := by unfold un; rw [inner_smul_right, real_inner_comm, aw, mul_zero]
      have ae' : ⟪e, un a⟫_ℝ = 0 := by rw [real_inner_comm]; exact fr.ab
      have af' : ⟪f, un a⟫_ℝ = 0 := by rw [real_inner_comm]; exact fr.ac
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left, ee, ff, ef, fe, aw', ae', af'] at h
      have : ‖w - (⟪w, e⟫_ℝ • e + ⟪w, f⟫_ℝ • f)‖ ^ 2 = 0 := by rw [h]; ring
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
    have hL : refl (e - f) (refl e w) = -(⟪w, e⟫_ℝ • f) + ⟪w, f⟫_ℝ • e := by
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul, refl_self, refl_orth ef, map_add, map_smul, map_smul, map_neg, re, rf, smul_neg]
    show ⟪a, refl (e - f) (refl e w)⟫_ℝ = 0 ∧ ⟪w, refl (e - f) (refl e w)⟫_ℝ = 0
    rw [hL]
    simp only [inner_add_right, inner_neg_right, real_inner_smul_right, ae, af]
    constructor <;> ring

lemma measurable_LS {ι κ : Type} [Fintype ι] [Fintype κ] (a : E) (B : ι → E × E) (U : κ → E) : MeasurableSet (LS a B U) :=
  measurableSet_setOfPred.2 ((Measurable.exists fun _ => (ReflectedRepairs.m_lt _ _).and (ReflectedRepairs.m_lt _ _)).and
    (Measurable.exists fun _ => ReflectedRepairs.m_lt _ _))

/-- **One blocker costs half of two.** -/
theorem quarter {Φ : ℕ → ℕ → ℝ} (hΦ : CircleBound Φ) {ι κ : Type} [Fintype ι] [Unique κ] [Nonempty ι] {a : E} {B : ι → E × E}
    {U : κ → E} (h : Around a B U) : mass (LS a B U) ≤ Φ (Fintype.card ι) 2 / 2 := by
  set u := U default with hu
  have u0 : u ≠ 0 := h.neU _
  obtain ⟨L, La, Lw⟩ := turn h.ne u0 (h.aU default)
  have L0 : ∀ {w : E}, w ≠ 0 → L w ≠ 0 := fun hw e => hw (by simpa using e)
  -- the winning set is invariant
  have key : ∀ (q r p : E), q ≠ 0 → r ≠ 0 → ⟪a, q⟫_ℝ = 0 → ⟪a, r⟫_ℝ = 0 → ⟪q, r⟫_ℝ = 0 → share p (L q) = share p r := by
    intro q r p q0 r0 aq ar qr
    have h1 := share_frame h.ne q0 r0 aq ar qr p
    have h2 := share_frame h.ne q0 (L0 q0) aq (Lw q aq).1 (Lw q aq).2 p
    linarith
  have ar : Around a B ![u, L u] := ⟨h.ne, h.ne1, h.ne2, h.a1, h.a2, h.orth,
    fun k => by fin_cases k; exacts [u0, L0 u0], fun k => by fin_cases k; exacts [h.aU _, (Lw u (h.aU _)).1]⟩
  have e : L ⁻¹' (LS a B fun _ : κ => L u) = LS a B U := by
    ext p
    simp only [LS, mem_preimage, mem_ofPred_eq]
    have sa : share (L p) a = share p a := by conv_lhs => rw [← La]; exact share_iso L p a
    refine and_congr (exists_congr fun i => ?_) ⟨fun ⟨k, hk⟩ => ⟨default, ?_⟩, fun ⟨k, hk⟩ => ⟨default, ?_⟩⟩
    · have k1 : share (L p) (B i).2 = share p (B i).1 := by
        rw [← key _ _ (L p) (h.ne1 i) (h.ne2 i) (h.a1 i) (h.a2 i) (h.orth i), share_iso]
      have k2 : share (L p) (B i).1 = share p (B i).2 := by
        rw [← key _ _ (L p) (h.ne2 i) (h.ne1 i) (h.a2 i) (h.a1 i) (by rw [real_inner_comm]; exact h.orth i), share_iso]
      rw [k1, k2, sa]; tauto
    · rwa [sa, share_iso] at hk
    · rw [Unique.eq_default k] at hk; rwa [sa, share_iso]
  have m2 := measurable_LS a B (fun _ : κ => L u)
  have e1 : mass (LS a B U) = mass (LS a B fun _ : κ => L u) := by rw [← e, mass_iso L m2]
  have dis : Disjoint (LS a B U) (LS a B fun _ : κ => L u) := disjoint_left.2 fun p ⟨⟨i, h1, h2⟩, k, hk⟩ ⟨_, _, hk'⟩ => by
    rw [Unique.eq_default k] at hk
    have := share_frame h.ne (h.ne1 i) (h.ne2 i) (h.a1 i) (h.a2 i) (h.orth i) p
    have := share_frame h.ne u0 (L0 u0) (h.aU _) (Lw u (h.aU _)).1 (Lw u (h.aU _)).2 p
    change share p a < share p u at hk
    linarith
  have sub : LS a B U ∪ (LS a B fun _ : κ => L u) ⊆ LS a B ![u, L u] := by
    rintro p (⟨h1, k, hk⟩ | ⟨h1, k, hk⟩)
    · rw [Unique.eq_default k] at hk; exact ⟨h1, 0, hk⟩
    · exact ⟨h1, 1, hk⟩
  have := (mass_mono sub).trans (hΦ _ _ a B ![u, L u] ar)
  rw [mass_union_eq dis m2, ← e1, Fintype.card_fin] at this
  linarith

/-! ### Circle bounds -/

lemma LS_empty {ι κ : Type} [IsEmpty κ] (a : E) (B : ι → E × E) (U : κ → E) : LS a B U = ∅ := by
  ext p; simp [LS]

/-- **The circle bound of 019**, `10⁷ F(r,k)`. -/
theorem circ_bound : CircleBound circ := by
  intro ι κ _ _ _ a B U h
  have hπ := Real.pi_pos
  have k0 : 0 < Fintype.card ι := Fintype.card_pos
  have k1 : (0:ℝ) < Fintype.card ι := by exact_mod_cast k0
  unfold circ mass
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
  · have := Fintype.card_eq_zero_iff.1 h0
    rw [LS_empty, measureReal_empty, NoFourfold.F_eq _ _ k0, h0]
    push_cast
    rw [add_zero, div_self (by positivity)]
    linarith
  · have h1 : (0:ℝ) < Fintype.card κ := by exact_mod_cast h0
    rw [← NoFourfold.affine_eq_F k0, dir_real]
    have := NoFourfold.affine (Finset.univ : Finset ι) (Finset.univ : Finset κ) (a := un a) (b := fun i => un (B i).1)
      (c := fun i => un (B i).2) (u := fun k => un (U k)) (norm_un h.ne)
      (fun i _ => ⟨norm_un h.ne, norm_un (h.ne1 i), norm_un (h.ne2 i), inner_un (h.a1 i), inner_un (h.a2 i), inner_un (h.orth i)⟩)
      (fun k _ => norm_un (h.neU k)) (fun k _ => inner_un (h.aU k))
      (w := Real.pi * Fintype.card ι / (2 * (2 * Fintype.card ι + Fintype.card κ))) (by positivity) (by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_pos hπ k1, mul_pos hπ h1])
    rw [Finset.card_univ, Finset.card_univ] at this
    refine (StarBases.sh_mono ?_).trans this
    rintro p ⟨⟨i, h1, h2⟩, k, hk⟩
    simp only [Polygon.share_un] at h1 h2 hk
    exact ⟨⟨i, Finset.mem_univ _, h1, h2⟩, k, Finset.mem_univ _, hk⟩

/-! ### Bounds for one ray -/

variable {V : Type} {G : SimpleGraph V} {x : V → E} {Φ : ℕ → ℕ → ℝ}

lemma lf_bound (hΦ : CircleBound Φ) (hx : TakeOver.Position G x) {v : V} {S : Finset (Finset V)} {U : Finset V}
    (hS : ∀ t ∈ S, G.IsNClique 3 t ∧ v ∈ t) (hU : ∀ u ∈ U, G.Adj v u) (hn : S.Nonempty) :
    mass (LF x v S U) ≤ Φ S.card U.card := by
  obtain ⟨B, h, hs⟩ := lf_around hx hS hU
  have : Nonempty S := hn.to_subtype
  have := (mass_mono hs).trans (hΦ S U _ _ _ h)
  simpa using this

lemma lf_single (hΦ : CircleBound Φ) (hx : TakeOver.Position G x) {v u : V} {S : Finset (Finset V)}
    (hS : ∀ t ∈ S, G.IsNClique 3 t ∧ v ∈ t) (hU : G.Adj v u) (hn : S.Nonempty) :
    mass (LF x v S {u}) ≤ Φ S.card 2 / 2 := by
  obtain ⟨B, h, hs⟩ := lf_around hx hS (U := {u}) (by simpa using hU)
  have : Nonempty S := hn.to_subtype
  have := (mass_mono hs).trans (quarter hΦ h)
  simpa using this

/-- `V(k)` of 046f, with the cap: `v` wins the base `s` and is beaten. -/
theorem lf_capped (hx : TakeOver.Position G x) {v : V} {s : Finset V} (hs : G.IsNClique 3 s) (vs : v ∈ s) {U : Finset V}
    (hU : ∀ u ∈ U, G.Adj v u) : mass (LF x v {s} U) ≤ capped U.card := by
  have hV : mass (LF x v {s} U) ≤ vv U.card := by have := ReflectedRepairs.lf_vv hx hs vs hU; unfold mass; linarith
  unfold capped; rw [Nat.cast_min]
  refine le_min ?_ hV
  obtain ⟨q, r, h1, h2, h3, h4⟩ := TakeOver.others hs vs
  have fr : Frame (un (x v)) (un (x q)) (un (x r)) := ⟨norm_un (hx.ne_zero _), norm_un (hx.ne_zero _),
    norm_un (hx.ne_zero _), inner_un (hx.orth _ _ h1), inner_un (hx.orth _ _ h2), inner_un (hx.orth _ _ h3)⟩
  set C : Set E := {p | 1 / 2 * ‖p‖ ^ 2 < ⟪p, un (x v)⟫_ℝ ^ 2} with hC
  have mC : MeasurableSet C := measurableSet_lt (by fun_prop) (by fun_prop)
  have dis : Disjoint (LF x v {s} U) C := disjoint_left.2 fun p ⟨_, u, hu, hb⟩ hp => by
    have := ReflectedRepairs.share_two_le (hx.ne_zero v) (hx.ne_zero u) (hx.orth _ _ (hU u hu)) p
    rw [hC, mem_ofPred_eq, ← Polygon.share_un] at hp
    linarith
  have sub : LF x v {s} U ∪ C ⊆ NoFourfold.Win (un (x v)) (un (x q)) (un (x r)) := by
    rintro p (⟨⟨t, ht, hw⟩, -⟩ | hp)
    · rw [Finset.mem_singleton] at ht; subst ht
      have a1 := hw q (by rw [h4]; simp) h1.ne'
      have a2 := hw r (by rw [h4]; simp) h2.ne'
      rw [Polygon.share_un, Polygon.share_un] at a1 a2
      exact ⟨a1, a2⟩
    · have := fr.norm_sq p
      rw [hC, mem_ofPred_eq] at hp
      constructor <;> nlinarith [sq_nonneg ⟪p, un (x q)⟫_ℝ, sq_nonneg ⟪p, un (x r)⟫_ℝ]
  have m := mass_mono sub
  rw [mass_union_eq dis mC] at m
  have e1 : mass (NoFourfold.Win (un (x v)) (un (x q)) (un (x r))) = 10 ^ 7 * (1 / 3) := by
    unfold mass; rw [dir_real, NoFourfold.sh_Win fr]
  have e2 : mass C = 10 ^ 7 * (1 - √(1 / 2)) := by
    unfold mass; rw [dir_real, sh_cone _ (by norm_num) (by norm_num) _ (norm_un (hx.ne_zero v))]
  have e3 : √(1 / 2 : ℝ) ≤ 0.70710679 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [e1, e2] at m
  push_cast; linarith

end HighMultiplicity
