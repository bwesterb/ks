import PolePair.Extend
import TwoThreefold.General

/-!
# From vectors to places, and section 1 for any number of rays (math-model 056u)

* `Setup x p z e`: the third axis `z`, orthogonal to the extra pair `p 0`, `p 1`, is added to the family; the larger family is
  again a system (`z` is on no line of a ray, because the pair is in no common base), and the results of `TwoThreefold` and `QuadrantSwitches` for
  frames of rays apply to it.
* `side_exists`: a ray in `r ≥ T - 9` bases of an extra pair has a side.  Any number of bases and rays, no criticality.
* `four_free`: rule 1, any number of rays.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult FourteenInterior
open SevenApart30
open TwoThreefold

namespace PolePair

open Place

variable {V : Type} [Fintype V] {x : V → E}

/-! ### Results without coordinates -/

section Any
variable (h : IsKS x)
include h

/-- Rule 1 (round 22): at least four bases are untouched by any ray; any number of rays. -/
lemma four_free (v : V) : 4 ≤ (free (orthGraph x) v).card := by
  have := TriangleRules.rule1Listed (orthGraph x) (orthGraph x) (bases (orthGraph x)) x ⟨h.ne_zero, h.not_parallel, fun _ _ h => h.2⟩
    (fun _ _ h => h.2) (ks_system h).1 (unc h) v
  unfold free; convert this

/-- **`k(x) + r(x) ≤ T - 4`**, any number `T` of bases and any number of rays. -/
theorem load_bound4 (v : V) : load (orthGraph x) v + mul (orthGraph x) v + 4 ≤ (bases (orthGraph x)).card := by
  have a := touched_card (noSquare h) v
  have b := free_add_touched (G := orthGraph x) v
  have c := four_free h v
  omega

/-- 027c: `r(v) ≤ T - 9`. -/
lemma mul_bound (v : V) : mul (orthGraph x) v + 9 ≤ (bases (orthGraph x)).card :=
  ray_bound (ks_system h).1 (ks_rays h) (ks_system h).2 v

/-- **Section 1, the side at `a`**: `a`, `b` an extra pair, `b` in a base, `T ≤ r(a) + 9`.  Then some base without `a` and `b` has a
ray orthogonal to `a`.  (Text: `T = 12`, `r(a) = 3`.) -/
theorem side_exists {a b : V} (ab : (orthGraph x).Adj a b) (hn : ¬Together (orthGraph x) a b) (hb : 1 ≤ mul (orthGraph x) b)
    (hT : (bases (orthGraph x)).card ≤ mul (orthGraph x) a + 9) :
    ∃ t ∈ bases (orthGraph x), a ∉ t ∧ b ∉ t ∧ ∃ v ∈ t, (orthGraph x).Adj a v := by
  by_contra hno
  push Not at hno
  have hx := ks_rays h
  set G := orthGraph x
  have apart : ∀ v, G.Adj a v → ¬G.Adj b v := fun v h1 h2 => hn ⟨_, triangle ab h1 h2, by simp, by simp⟩
  -- a mate `y` of `b`, set to one
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.1 hb
  obtain ⟨tb, bt⟩ := Finset.mem_filter.1 ht₀
  obtain ⟨y, hy, yb, -⟩ := third tb b b
  have bY : G.Adj b y := (mem_bases.1 tb).1 b bt y hy yb.symm
  have nay : ¬G.Adj a y := fun o => apart y o bY
  have at₀ : a ∉ t₀ := fun ha => hn ⟨t₀, tb, ha, bt⟩
  let F := (bases G).filter fun t => a ∉ t ∧ y ∉ t
  have cF : F.card ≤ 8 := by
    have c1 := Finset.card_filter_add_card_filter_not (s := bases G) (fun t => a ∈ t)
    have c2 : F.card < ((bases G).filter fun t => a ∉ t).card := by
      refine Finset.card_lt_card ⟨fun t ht => ?_, fun hs => ?_⟩
      · obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 ht; exact Finset.mem_filter.2 ⟨h1, h2⟩
      · exact (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨tb, at₀⟩))).2.2 hy
    unfold mul times at hT
    omega
  obtain ⟨c, hc, hyc, hit⟩ := NineRequired.exists_choice hx (v := y) (F := F) (fun t ht => by
    obtain ⟨h1, -, h2⟩ := Finset.mem_filter.1 ht
    exact ⟨SixResidual.isBase_of (ks_system h).1 t h1, h2⟩) cF
  have ind : ∀ u ∈ c, ∀ w ∈ c, ¬G.Adj u w := fun u hu w hw o => hc u hu w hw o.1 o.2
  have bz : b ∉ c := fun hbc => ind _ hbc _ hyc bY
  -- `b` is zero, so `a` can be set to one
  obtain ⟨t, ht, miss⟩ := unc h {w | w ∈ c ∧ ¬G.Adj a w ∨ w = a} (by
    rintro u (⟨hu, hu'⟩ | rfl) w (⟨hw, hw'⟩ | rfl)
    · exact ind u hu w hw
    · exact fun o => hu' o.symm
    · exact hw'
    · exact G.loopless.irrefl _)
  have hat : a ∉ t := fun h => miss _ h (Or.inr rfl)
  have hyt : y ∉ t := fun h => miss _ h (Or.inl ⟨hyc, nay⟩)
  obtain ⟨u, hu, huc⟩ := hit t (Finset.mem_filter.2 ⟨ht, hat, hyt⟩)
  have au : G.Adj a u := by by_contra h; exact miss u hu (Or.inl ⟨huc, h⟩)
  refine hno t ht hat (fun hbt => ?_) u hu au
  exact apart u au ((mem_bases.1 ht).1 b hbt u hu (by rintro rfl; exact bz huc))

end Any

/-! ### The third axis -/

/-- The family with one more vector. -/
def add (x : V → E) (z : E) (o : Option V) : E := o.elim z x

/-- The three axes. -/
def axes (p : Fin 2 → V) : Fin 3 → Option V := ![some (p 0), some (p 1), none]

/-- `z` is the third axis for the extra pair `p 0`, `p 1`; `e` is the orthonormal frame. -/
structure Setup (x : V → E) (p : Fin 2 → V) (z : E) (e : Fin 3 → E) : Prop where
  ks : IsKS (add x z)
  he : Orthonormal ℝ e
  line : ∀ i, OnLine (add x z) (e i) (axes p i)

omit [Fintype V] in
lemma add_adj {z : E} (v w : V) : (orthGraph (add x z)).Adj (some v) (some w) ↔ (orthGraph x).Adj v w := by
  simp only [orthGraph_adj, ne_eq, Option.some.injEq, add, Option.elim]

/-- **An extra pair has a third axis that is not a ray of the family.** -/
theorem exists_setup (h : IsKS x) {p : Fin 2 → V} (o : (orthGraph x).Adj (p 0) (p 1)) (hn : ¬Together (orthGraph x) (p 0) (p 1)) :
    ∃ z e, Setup x p z e := by
  let z := TriangleRules.cross (x (p 0)) (x (p 1))
  have z0 : z ≠ 0 := fun h0 => by
    obtain ⟨r, hr⟩ := parallel_of_cross (h.ne_zero _) h0
    exact h.not_parallel _ _ o.1 r hr
  have o0 : ⟪x (p 0), z⟫_ℝ = 0 := inner_cross_left _ _
  have o1 : ⟪x (p 1), z⟫_ℝ = 0 := inner_cross_right _ _
  -- a ray orthogonal to both is a third member of a common base
  have no : ∀ v, ⟪x (p 0), x v⟫_ℝ = 0 → ⟪x (p 1), x v⟫_ℝ = 0 → False := fun v h0 h1 => by
    have n0 : p 0 ≠ v := by rintro e; rw [← e] at h0; exact h.ne_zero _ (inner_self_eq_zero.1 h0)
    have n1 : p 1 ≠ v := by rintro e; rw [← e] at h1; exact h.ne_zero _ (inner_self_eq_zero.1 h1)
    exact hn ⟨_, triangle o ⟨n0, h0⟩ ⟨n1, h1⟩, by simp, by simp⟩
  have ks : IsKS (add x z) := by
    refine ⟨fun v => ?_, fun v w hvw r => ?_, fun c hc => ?_⟩
    · rcases v with _ | v
      exacts [z0, h.ne_zero v]
    · rcases v with _ | v <;> rcases w with _ | w
      · exact absurd rfl hvw
      · intro e
        change x w = r • z at e
        exact no w (by rw [e, real_inner_smul_right, o0, mul_zero]) (by rw [e, real_inner_smul_right, o1, mul_zero])
      · intro e
        change z = r • x v at e
        have r0 : r ≠ 0 := by rintro rfl; exact z0 (by rw [e, zero_smul])
        rw [e, real_inner_smul_right] at o0 o1
        exact no v ((mul_eq_zero.1 o0).resolve_left r0) ((mul_eq_zero.1 o1).resolve_left r0)
      · exact h.not_parallel v w (fun e => hvw (by rw [e])) r
    · obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.uncolourable {v | some v ∈ c}
        fun v hv w hw hvw => hc _ hv _ hw fun e => hvw (Option.some.inj e)
      exact ⟨some u, some v, some w, by simpa using h1, by simpa using h2, by simpa using h3, h4, h5, h6, h7, h8, h9⟩
  have h0 : ∀ i, add x z (axes p i) ≠ 0 := fun i => ks.ne_zero _
  have ho : ∀ i j, i ≠ j → ⟪add x z (axes p i), add x z (axes p j)⟫_ℝ = 0 := by
    have o2 : ⟪x (p 0), x (p 1)⟫_ℝ = 0 := o.2
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact o2
      | exact o0
      | exact o1
      | (rw [real_inner_comm]; first | exact o2 | exact o0 | exact o1)
  exact ⟨z, _, ks, unit_orthonormal h0 ho, fun i => (unit_onLine h0).2 ⟨1, (one_smul _ _).symm⟩⟩

namespace Setup
variable {p : Fin 2 → V} {z : E} {e : Fin 3 → E} (S : Setup x p z e)
include S

lemma placed : Placed (orthGraph (add x z)) (placeOf (add x z) e) (axes p) (logOf (add x z) e) := placed_of (ks_rays S.ks) S.he S.line

/-- **All conditions of `Poled` hold for every system and every extra pair.** -/
theorem poled : Poled (orthGraph x) (placeOf x e) p (logOf x e) := by
  have P := S.placed
  have G : ∀ {v w}, (orthGraph (add x z)).Adj (some v) (some w) ↔ (orthGraph x).Adj v w := fun {v w} => add_adj v w
  have ax : ∀ i : Fin 2, axes p i.castSucc = some (p i) := fun i => by fin_cases i <;> rfl
  have ne : ∀ {v w : V}, v ≠ w → some v ≠ some w := fun h e => h (Option.some.inj e)
  refine ⟨fun a b c d ac bd h1 h2 h3 h4 => P.square _ _ _ _ (ne ac) (ne bd) (G.2 h1) (G.2 h2) (G.2 h3) (G.2 h4), fun i v => ?_, fun v hv => ?_,
    fun i v => ?_, fun v w i j s s' h => P.plane_adj (some v) (some w) i j s s' (G.2 h), fun h u i s q a => P.normal_adj (some h) (some u) i s q (G.2 a),
    fun u v q q' a => P.inner_adj (some u) (some v) q q' (G.2 a), fun u => P.sum_zero (some u),
    fun u v q q' i a => P.edge (some u) (some v) q q' i (G.2 a),
    fun u v u' v' q q' r r' i a h1 h2 h3 a' => P.order (some u) (some v) (some u') (some v') q q' r r' i (G.2 a) h1 h2 h3 (G.2 a'),
    fun h u v i s q q' h1 h2 h3 a a' => P.same (some h) (some u) (some v) i s q q' h1 h2 h3 (G.2 a) (G.2 a'),
    fun h h' u v i s s' q q' h1 h2 h3 h4 a a' a'' => P.opposite (some h) (some h') (some u) (some v) i s s' q q' h1 h2 h3 h4 (G.2 a) (G.2 a') (G.2 a'')⟩
  · have := P.axis_iff i.castSucc (some v)
    rw [ax, Option.some.injEq] at this; exact this
  · exact absurd ((P.axis_iff 2 (some v)).1 hv) (by simp [axes])
  · have := P.axis_adj i.castSucc (some v)
    rw [ax, G] at this
    rw [this]
    refine or_congr ⟨?_, ?_⟩ Iff.rfl
    · rintro ⟨j, hj, e⟩
      induction j using Fin.lastCases with
      | last => simp [axes, Fin.last] at e
      | cast j => exact ⟨j, fun h => hj (by rw [h]), Option.some.inj (e.trans (ax j))⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.castSucc, fun h => hj (Fin.castSucc_injective _ h), (ax j).symm⟩

/-- The third axis is joined to the poles and to the rays of the third plane. -/
lemma new_adj (v : V) : (orthGraph (add x z)).Adj none (some v) ↔ (∃ i, v = p i) ∨ ∃ s, placeOf x e v = plane 2 s := by
  have := S.placed.axis_adj 2 (some v)
  refine this.trans (or_congr ⟨?_, ?_⟩ Iff.rfl)
  · rintro ⟨j, hj, e⟩
    fin_cases j
    exacts [⟨0, Option.some.inj e⟩, ⟨1, Option.some.inj e⟩, absurd rfl hj]
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩]

end Setup
end PolePair
