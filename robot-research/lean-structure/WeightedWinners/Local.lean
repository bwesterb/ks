import WeightedWinners.Angular
import WeightedWinners.Single
import WeightedWinners.Select
import FlatBudget.Budget
import TwoStars.Numbers

/-!
# The share of one ray in a graph

`HitW T x s v u`: `v` wins some base and `u`, with its strength multiplied by `s`, beats `v`.
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules

namespace WeightedWinners

open TakeOver (share Position)
open SharedWinner StarBases PatternRule Polygon Mates

/-- The squared cosine of the angle between two lines. -/
noncomputable def cosq (a b : E) : ℝ := ⟪a, b⟫_ℝ ^ 2 / (‖a‖ ^ 2 * ‖b‖ ^ 2)

/-- `F = cos² (2 β)`, `β` the angle between the lines `a`, `b`: 1 if they are equal or orthogonal, 0 at 45 degrees. -/
noncomputable def Fd (a b : E) : ℝ := (1 - 2 * cosq a b) ^ 2

section
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

def HitW (T : Finset (Finset V)) (x : V → E) (s : ℝ) (v u : V) : Set E :=
  {p | (∃ t ∈ T, Wins x p t v) ∧ share p (x v) < s ^ 2 * share p (x u)}

lemma beatenW_sub {ω : V → V → ℝ} (hω : ∀ v u, 0 < ω v u) {v : V} {p : E} (h : p ∈ BeatenW G T x ω v) :
    ∃ u, Extra G T v u ∧ p ∈ HitW T x (ω u v / ω v u) v u := by
  obtain ⟨hw, u, hu, hlt⟩ := h
  refine ⟨u, hu, hw, ?_⟩
  rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos (hω v u) 2)]; linarith

/-- The base of a private ray, one mate given. -/
lemma base_with (hc : ∀ t ∈ T, G.IsNClique 3 t) {t : Finset V} (ht : t ∈ T) {v e : V} (hv : v ∈ t) (he : e ∈ t)
    (hne : e ≠ v) : ∃ f, G.Adj v e ∧ G.Adj v f ∧ G.Adj e f ∧ t = {v, e, f} := by
  obtain ⟨q, r, h1, h2, h3, h4⟩ := TakeOver.others (hc t ht) hv
  rw [h4] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨r, h1, h2, h3, h4⟩
  · exact ⟨q, h2, h1, h3.symm, by rw [h4]; congr 1; exact Finset.pair_comm _ _⟩

variable (hx : Position G x) (hc : ∀ t ∈ T, G.IsNClique 3 t)
include hx

lemma frame_of {v e f : V} (h1 : G.Adj v e) (h2 : G.Adj v f) (h3 : G.Adj e f) :
    Frame (un (x v)) (un (x e)) (un (x f)) :=
  ⟨norm_un (hx.ne_zero _), norm_un (hx.ne_zero _), norm_un (hx.ne_zero _), inner_un (hx.orth _ _ h1),
    inner_un (hx.orth _ _ h2), inner_un (hx.orth _ _ h3)⟩

omit hx in
lemma inner_un_un (a b : E) : ⟪un a, un b⟫_ℝ = ⟪a, b⟫_ℝ / (‖a‖ * ‖b‖) := by
  rw [un, un, real_inner_smul_left, inner_smul_right]; field_simp

omit hx in
lemma cosq_un (a b : E) : ⟪un a, un b⟫_ℝ ^ 2 = cosq a b := by
  rw [inner_un_un, div_pow, mul_pow]; rfl

/-- What `HitW` means for a private ray. -/
lemma hit_priv {t : Finset V} (ht : t ∈ T) {v e f : V} (hv : ¬Shared T v) (h1 : G.Adj v e) (h2 : G.Adj v f)
    (htd : t = {v, e, f}) {s : ℝ} {u : V} {p : E} (h : p ∈ HitW T x s v u) :
    p ∈ One (un (x v)) (un (x e)) (un (x f)) (un (x u)) s := by
  obtain ⟨⟨t', ht', hw⟩, hlt⟩ := h
  obtain rfl := eq_of_not_shared hv ht' ht hw.1 (by rw [htd]; simp)
  have n := hx.ne_zero
  have a1 := hw.2 e (by rw [htd]; simp) h1.ne'
  have a2 := hw.2 f (by rw [htd]; simp) h2.ne'
  rw [share_un p (n _), share_un p (n _)] at a1 a2 hlt
  exact ⟨a1, a2, hlt⟩

lemma coords {v e f u : V} (h1 : G.Adj v e) (h2 : G.Adj v f) (h3 : G.Adj e f) (hu : G.Adj v u) :
    un (x u) = ⟪un (x u), un (x e)⟫_ℝ • un (x e) + ⟪un (x u), un (x f)⟫_ℝ • un (x f) ∧
      ⟪un (x u), un (x e)⟫_ℝ ^ 2 + ⟪un (x u), un (x f)⟫_ℝ ^ 2 = 1 := by
  have fr := frame_of hx h1 h2 h3
  have ex := expand fr (un (x u)) (inner_un (hx.orth _ _ hu))
  refine ⟨ex, ?_⟩
  have nu := inner_self_one (norm_un (hx.ne_zero u))
  have e2 : ⟪un (x u), un (x u)⟫_ℝ = ⟪un (x u), un (x e)⟫_ℝ ^ 2 + ⟪un (x u), un (x f)⟫_ℝ ^ 2 := by
    conv_lhs => rw [ex]
    generalize ⟪un (x u), un (x e)⟫_ℝ = C
    generalize ⟪un (x u), un (x f)⟫_ℝ = S
    have a1 := inner_self_one fr.nb
    have a2 := inner_self_one fr.nc
    have a3 := fr.bc
    have a4 : ⟪un (x f), un (x e)⟫_ℝ = 0 := by rw [real_inner_comm]; exact a3
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right, a1, a2, a3, a4]; ring
  rw [← e2]; exact nu

include hc

/-- **One blocker** of a private ray; `e` is one of its two mates. -/
theorem hit_single {t : Finset V} (ht : t ∈ T) {v e u : V} (hvt : v ∈ t) (het : e ∈ t) (hne : e ≠ v)
    (hv : ¬Shared T v) (hu : G.Adj v u) {s S K : ℝ} (ok : SingleOK s S K) :
    dir.real (HitW T x s v u) ≤ (S - K * Fd (x u) (x e)) / 10 ^ 7 := by
  obtain ⟨f, h1, h2, h3, htd⟩ := base_with hc ht hvt het hne
  obtain ⟨c1, c2⟩ := coords hx h1 h2 h3 hu
  have := sh_one (frame_of hx h1 h2 h3) ok c2
  rw [← c1, cosq_un] at this
  exact (measureReal_mono fun p hp => hit_priv hx ht hv h1 h2 htd hp).trans this

omit hx hc in
/-- `B` bounds the share for two blockers with the factors `s₁`, `s₂` in a closed quarter. -/
def PairOK (s₁ s₂ B : ℝ) : Prop :=
  ∀ {a b c : E}, Frame a b c → ∀ (φ : ℝ) (Θ : Fin 2 → ℝ), (∀ k, 0 ≤ Θ k - φ) → (∀ k, Θ k - φ ≤ Real.pi / 2) →
    dir.real (WLoss a b c (fun _ : Fin 1 => φ) Θ ![s₁, s₂]) ≤ B / 10 ^ 7

omit hx hc in
theorem pair_one : PairOK 1 1 182032 := fun h => share_pair_one h
omit hx hc in
theorem pair_mixed : PairOK (1037 / 1000) 1 210757 := fun h => share_pair_mixed h
omit hx hc in
theorem pair_strong : PairOK (40 / 39) (40 / 39) 213907 := fun h => share_pair_strong h

omit hx hc in
/-- An angle in the first quarter. -/
lemma quarter_angle {b c w : E} {C S : ℝ} (hw : w = C • b + S • c) (sq : C ^ 2 + S ^ 2 = 1) (h : 0 ≤ C * S) :
    ∃ θ : ℝ, 0 ≤ θ - 0 ∧ θ - 0 ≤ Real.pi / 2 ∧ ∀ p : E, ⟪p, w⟫_ℝ ^ 2 = ⟪p, at' b c θ⟫_ℝ ^ 2 := by
  have C1 : |C| ≤ 1 := by rw [abs_le_one_iff_mul_self_le_one]; nlinarith
  refine ⟨Real.arccos |C|, by simpa using Real.arccos_nonneg _, by
    simpa using Real.arccos_le_pi_div_two.2 (abs_nonneg C), fun p => ?_⟩
  rw [inner_at, Real.cos_arccos (by linarith [abs_nonneg C]) C1, Real.sin_arccos, sq_abs,
    show 1 - C ^ 2 = S ^ 2 by linarith, Real.sqrt_sq_eq_abs, hw, inner_add_right, inner_smul_right, inner_smul_right]
  have m : |C| * |S| = C * S := by rw [← abs_mul, abs_of_nonneg h]
  have e : (|C| * ⟪p, b⟫_ℝ + |S| * ⟪p, c⟫_ℝ) ^ 2 =
      |C| ^ 2 * ⟪p, b⟫_ℝ ^ 2 + 2 * (|C| * |S|) * ⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ + |S| ^ 2 * ⟪p, c⟫_ℝ ^ 2 := by ring
  rw [e, m, sq_abs, sq_abs]; ring

omit hc hx in
/-- The sign of the quarter of `u` between `e` and `f`. -/
noncomputable def quart (x : V → E) (e f u : V) : ℝ := ⟪un (x u), un (x e)⟫_ℝ * ⟪un (x u), un (x f)⟫_ℝ

omit hc in
/-- **Two blockers in the same quarter.** -/
theorem hit_pair {t : Finset V} (ht : t ∈ T) {v e f u₁ u₂ : V} (h1 : G.Adj v e) (h2 : G.Adj v f)
    (h3 : G.Adj e f) (htd : t = {v, e, f}) (hv : ¬Shared T v) (hu₁ : G.Adj v u₁) (hu₂ : G.Adj v u₂)
    (hq : 0 ≤ quart x e f u₁ * quart x e f u₂) {s₁ s₂ B : ℝ} (ok : PairOK s₁ s₂ B) :
    dir.real (HitW T x s₁ v u₁ ∪ HitW T x s₂ v u₂) ≤ B / 10 ^ 7 := by
  have fr := frame_of hx h1 h2 h3
  obtain ⟨a1, a2⟩ := coords hx h1 h2 h3 hu₁
  obtain ⟨b1, b2⟩ := coords hx h1 h2 h3 hu₂
  unfold quart at hq
  set m := un (x e)
  set n := un (x f)
  -- the second mate with a sign
  obtain ⟨ε, hε, q1, q2⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ 0 ≤ ⟪un (x u₁), m⟫_ℝ * (ε * ⟪un (x u₁), n⟫_ℝ) ∧
      0 ≤ ⟪un (x u₂), m⟫_ℝ * (ε * ⟪un (x u₂), n⟫_ℝ) := by
    rcases mul_nonneg_iff.1 hq with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨1, by norm_num, by linarith, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith, by linarith⟩
  have aε : ‖ε‖ = 1 := by
    rw [Real.norm_eq_abs]
    have := sq_abs ε; rw [hε] at this
    nlinarith [abs_nonneg ε]
  have fr' : Frame (un (x v)) m (ε • n) := ⟨fr.na, fr.nb, by rw [norm_smul, aε, fr.nc, one_mul], fr.ab,
    by rw [inner_smul_right, fr.ac, mul_zero], by rw [inner_smul_right, fr.bc, mul_zero]⟩
  have r : ∀ s : ℝ, (ε * s) • ε • n = s • n := fun s => by
    rw [smul_smul, show ε * s * ε = ε ^ 2 * s by ring, hε, one_mul]
  obtain ⟨θ₁, c1, c2, c3⟩ := quarter_angle (b := m) (c := ε • n) (w := un (x u₁)) (by rw [r]; exact a1)
    (by rw [mul_pow, hε, one_mul]; exact a2) q1
  obtain ⟨θ₂, d1, d2, d3⟩ := quarter_angle (b := m) (c := ε • n) (w := un (x u₂)) (by rw [r]; exact b1)
    (by rw [mul_pow, hε, one_mul]; exact b2) q2
  refine (measureReal_mono ?_).trans (ok fr' 0 ![θ₁, θ₂] (fun k => by fin_cases k; exacts [c1, d1])
    fun k => by fin_cases k; exacts [c2, d2])
  have at0 : at' m (ε • n) 0 = m := by simp [at']
  have at1 : at' m (ε • n) (0 + Real.pi / 2) = ε • n := by simp [at']
  have base : ∀ {p : E}, ⟪p, m⟫_ℝ ^ 2 < ⟪p, un (x v)⟫_ℝ ^ 2 → ⟪p, n⟫_ℝ ^ 2 < ⟪p, un (x v)⟫_ℝ ^ 2 →
      ∃ _ : Fin 1, ⟪p, at' m (ε • n) 0⟫_ℝ ^ 2 < ⟪p, un (x v)⟫_ℝ ^ 2 ∧
        ⟪p, at' m (ε • n) (0 + Real.pi / 2)⟫_ℝ ^ 2 < ⟪p, un (x v)⟫_ℝ ^ 2 := by
    intro p g1 g2
    refine ⟨0, by rwa [at0], ?_⟩
    rw [at1, inner_smul_right, mul_pow, hε, one_mul]; exact g2
  rintro p (hp | hp)
  · obtain ⟨g1, g2, g3⟩ := hit_priv hx ht hv h1 h2 htd hp
    exact ⟨base g1 g2, 0, by simpa [← c3 p] using g3⟩
  · obtain ⟨g1, g2, g3⟩ := hit_priv hx ht hv h1 h2 htd hp
    exact ⟨base g1 g2, 1, by simpa [← d3 p] using g3⟩

/-! ### Shared rays -/

/-- The event of a ray in the frame of one of its bases. -/
lemma to_wloss {ω : V → V → ℝ} (hω : ∀ v u, 0 < ω v u) {v : V} (h0 : (basesAt T v).Nonempty) :
    ∃ (a b c : E) (φ : {t // t ∈ basesAt T v} → ℝ) (θ : {u // Extra G T v u} → ℝ), Frame a b c ∧
      BeatenW G T x ω v ⊆ WLoss a b c φ θ fun u => ω u.1 v / ω v u.1 := by
  obtain ⟨t₀, ht₀⟩ := h0
  obtain ⟨hT₀, hv₀⟩ := mem_basesAt.1 ht₀
  obtain ⟨q, r, hq, hr, hqr, -⟩ := TakeOver.others (hc t₀ hT₀) hv₀
  have n := hx.ne_zero
  have fr := frame_of hx hq hr hqr
  have pole : ∀ w, G.Adj v w → ⟪un (x v), x w⟫_ℝ = 0 := by
    intro w hw
    rw [un, real_inner_smul_left, hx.orth _ _ hw, mul_zero]
  have base : ∀ t : {t // t ∈ basesAt T v}, ∃ φ : ℝ, ∀ p, Wins x p t.1 v →
      ⟪p, at' (un (x q)) (un (x r)) φ⟫_ℝ ^ 2 < share p (x v) ∧
      ⟪p, at' (un (x q)) (un (x r)) (φ + Real.pi / 2)⟫_ℝ ^ 2 < share p (x v) := by
    rintro ⟨t, ht⟩
    obtain ⟨hT, hv⟩ := mem_basesAt.1 ht
    obtain ⟨e, f, he, hf, hef, rfl⟩ := TakeOver.others (hc t hT) hv
    obtain ⟨φ, h1, h2⟩ := azimuth_two fr (n e) (n f) (pole e he) (pole f hf) (hx.orth _ _ hef)
    refine ⟨φ, fun p hp => ?_⟩
    rw [← h1, ← h2]
    exact ⟨hp.2 e (by simp) he.ne', hp.2 f (by simp) hf.ne'⟩
  choose φ hφ using base
  have nb : ∀ u : {u // Extra G T v u}, ∃ θ : ℝ, ∀ p,
      share p (x u.1) = ⟪p, at' (un (x q)) (un (x r)) θ⟫_ℝ ^ 2 :=
    fun u => azimuth fr (n _) (pole _ u.2.1)
  choose θ hθ using nb
  refine ⟨_, _, _, φ, θ, fr, fun p hp => ?_⟩
  obtain ⟨u, hu, ⟨t, ht, hw⟩, hb⟩ := beatenW_sub hω hp
  have h1 := hφ ⟨t, mem_basesAt.2 ⟨ht, hw.1⟩⟩ p hw
  have h1 := And.intro (h1.1.trans_eq (share_un p (n v))) (h1.2.trans_eq (share_un p (n v)))
  rw [share_un p (n v)] at hb
  rw [hθ ⟨u, hu⟩ p] at hb
  exact ⟨⟨_, h1⟩, ⟨u, hu⟩, hb⟩

omit hx hc in
lemma wloss_reindex {ι κ ι' κ' : Type*} (e : ι' ≃ ι) (f : κ' ≃ κ) {a b c : E} {Φ : ι → ℝ} {Θ : κ → ℝ} {r : κ → ℝ} :
    WLoss a b c Φ Θ r ⊆ WLoss a b c (Φ ∘ e) (Θ ∘ f) (r ∘ f) := by
  rintro p ⟨⟨i, hi⟩, k, hk⟩
  exact ⟨⟨e.symm i, by simpa using hi⟩, f.symm k, by simpa using hk⟩

variable [Fintype V]

/-- **A protected centre**: two bases, three extra neighbours, each with the factor `1000/1037`. -/
theorem centre_protected {ω : V → V → ℝ} (hω : ∀ v u, 0 < ω v u) {v : V} (h2 : (basesAt T v).card = 2)
    (h3 : extraDeg G T v = 3) (hs : ∀ u, Extra G T v u → ω u v / ω v u = 1000 / 1037) :
    dir.real (BeatenW G T x ω v) ≤ 437737 / 10 ^ 7 := by
  obtain ⟨a, b, c, φ, θ, fr, hsub⟩ := to_wloss hx hc hω (Finset.card_pos.1 (by omega : 0 < (basesAt T v).card))
  let e : Fin 2 ≃ {t // t ∈ basesAt T v} := (Finset.equivFinOfCardEq h2).symm
  let f : Fin 3 ≃ {u // Extra G T v u} := (Fintype.equivFinOfCardEq h3).symm
  refine (measureReal_mono (hsub.trans (wloss_reindex e f))).trans ?_
  have : (fun u : {u // Extra G T v u} => ω u.1 v / ω v u.1) ∘ f = fun _ => 1000 / 1037 := by
    funext k; exact hs _ (f k).2
  rw [this]
  exact share_centre fr _ _

omit hc in
/-- The bounds for a shared ray without weights, for blockers that are not made stronger. -/
theorem centre_plain (hc : ∀ t ∈ T, G.IsNClique 3 t) {ω : V → V → ℝ} (hω : ∀ v u, 0 < ω v u) {v : V}
    (h2 : (basesAt T v).card = 2) (hs : ∀ u, Extra G T v u → ω u v ≤ ω v u) :
    (extraDeg G T v = 0 → dir.real (BeatenW G T x ω v) ≤ 0) ∧
    (extraDeg G T v = 1 → dir.real (BeatenW G T x ω v) ≤ 234944 / 10 ^ 7) ∧
    (extraDeg G T v = 2 → dir.real (BeatenW G T x ω v) ≤ 469888 / 10 ^ 7) ∧
    (extraDeg G T v = 3 → dir.real (BeatenW G T x ω v) ≤ 555942 / 10 ^ 7) ∧
    (4 ≤ extraDeg G T v → dir.real (BeatenW G T x ω v) ≤ extraDeg G T v * (155524 / 10 ^ 7)) := by
  have str : ∀ {p u}, Extra G T v u → share p (x v) < (ω u v / ω v u) ^ 2 * share p (x u) →
      share p (x v) < share p (x u) := by
    intro p u hu h
    have h0 : 0 ≤ share p (x u) := by unfold share; positivity
    have : (ω u v / ω v u) ^ 2 ≤ 1 := by
      have a : ω u v / ω v u ≤ 1 := (div_le_one (hω v u)).2 (hs u hu)
      have b : 0 ≤ ω u v / ω v u := (div_pos (hω u v) (hω v u)).le
      nlinarith
    nlinarith
  set U : Finset V := Finset.univ.filter (Extra G T v) with hU
  have cU : U.card = extraDeg G T v := by rw [hU, extraDeg, Fintype.card_subtype]
  have sub : BeatenW G T x ω v ⊆ FlatBudget.LF x v (basesAt T v) U := by
    intro p hp
    obtain ⟨u, hu, ⟨t, ht, hw⟩, hb⟩ := beatenW_sub hω hp
    exact ⟨⟨t, mem_basesAt.2 ⟨ht, hw.1⟩, hw.2⟩, u, by simpa [hU] using hu, str hu hb⟩
  have hS : ∀ t ∈ basesAt T v, G.IsNClique 3 t ∧ v ∈ t := fun t ht =>
    ⟨hc t (mem_basesAt.1 ht).1, (mem_basesAt.1 ht).2⟩
  have hA : ∀ u ∈ U, G.Adj v u := fun u hu => ((Finset.mem_filter.1 hu).2).1
  have m := measureReal_mono (μ := dir) sub
  refine ⟨fun h => ?_, fun h => m.trans (FlatBudget.lf_two_one hx hS hA h2 (by omega)),
    fun h => m.trans (FlatBudget.lf_two_two hx hS hA h2 (by omega)), fun h => ?_, fun h => ?_⟩
  · have : BeatenW G T x ω v = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨u, hu, -⟩ := beatenW_sub hω hp
      have : u ∈ U := by simpa [hU] using hu
      rw [Finset.card_eq_zero.1 (cU.trans h)] at this
      exact absurd this (Finset.notMem_empty u)
    rw [this, measureReal_empty]
  · obtain ⟨a, b, c, φ, θ, fr, hsub⟩ := to_wloss hx hc (ω := fun _ _ => 1) (fun _ _ => one_pos)
      (Finset.card_pos.1 (by omega : 0 < (basesAt T v).card))
    let e : Fin 2 ≃ {t // t ∈ basesAt T v} := (Finset.equivFinOfCardEq h2).symm
    let f : Fin 3 ≃ {u // Extra G T v u} := (Fintype.equivFinOfCardEq h).symm
    have l := loss_three fr (φ ∘ e) (θ ∘ f)
    refine (measureReal_mono fun p hp => ?_).trans (l.trans (by norm_num))
    obtain ⟨u, hu, hw, hb⟩ := beatenW_sub hω hp
    have := (hsub.trans (wloss_reindex e f)) (show p ∈ BeatenW G T x (fun _ _ => 1) v from
      ⟨hw, u, hu, by simpa using str hu hb⟩)
    obtain ⟨h1, k, h2⟩ := this
    exact ⟨h1, k, by simpa using h2⟩
  · have := m.trans (FlatBudget.lf_two_many hx hS hA h2 (by omega))
    rwa [cU] at this

omit hc in
/-- The bound for a private ray with four or more extra neighbours, none made stronger. -/
theorem private_plain (hc : ∀ t ∈ T, G.IsNClique 3 t) {ω : V → V → ℝ} (hω : ∀ v u, 0 < ω v u) {v : V}
    (hcov : ∀ u, ∃ t ∈ T, u ∈ t)
    (h1 : (basesAt T v).card = 1) (hs : ∀ u, Extra G T v u → ω u v ≤ ω v u) :
    dir.real (BeatenW G T x ω v) ≤ (258568 + 26240 * extraDeg G T v) / 10 ^ 7 := by
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (basesAt T v).card)
  have ns : ¬NoFourfold.Shared T v := by
    rw [FlatBudget.shared_iff]
    show ¬2 ≤ (basesAt T v).card
    omega
  have b := (NoFourfold.bounds x G T hx hc v ⟨t, (mem_basesAt.1 ht).1, (mem_basesAt.1 ht).2⟩).2.2 ns
  have me : ∀ u, NoFourfold.MayBeat G T v u ↔ Extra G T v u := by
    intro u
    constructor
    · rintro ⟨h, -, h' | ⟨h', -⟩⟩
      · exact ⟨h, fun ⟨t, a, b, c⟩ => h' t a b c⟩
      · exact absurd h' ns
    · rintro ⟨h, h'⟩
      exact ⟨h, hcov u, Or.inl fun t a b c => h' ⟨t, a, b, c⟩⟩
  have e : NoFourfold.beaters G T v = extraDeg G T v := by
    unfold NoFourfold.beaters extraDeg
    rw [Fintype.card_subtype]
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, me]
  rw [e] at b
  have c := (TwoStars.private_bound (extraDeg G T v)).trans (min_le_right _ _)
  refine (measureReal_mono fun p hp => ?_).trans (b.trans (c.trans (by linarith)))
  obtain ⟨⟨t, ht, hw⟩, u, hu, hb⟩ := hp
  refine ⟨⟨t, ht, hw⟩, u, (me u).2 hu, ?_⟩
  have h0 : 0 ≤ share p (x v) := by unfold share; positivity
  have h0' : 0 ≤ share p (x u) := by unfold share; positivity
  have := pow_le_pow_left₀ (hω u v).le (hs u hu) 2
  have := mul_le_mul_of_nonneg_right this h0'
  exact lt_of_mul_lt_mul_left (hb.trans_le this) (sq_nonneg _)

end

end WeightedWinners
