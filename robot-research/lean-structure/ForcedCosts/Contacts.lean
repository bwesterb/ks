import ForcedCosts.Ten
import SevenApart.Linked
import TwoSidedRepairs.Main

/-! # 056bk section 5: contacts when a mate of `u` is tried at one

The table of 056ae section 1 is the library TwoSidedRepairs, so no further hypothesis is needed. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets CubicArrows Classical
open TwoSidedRepairs (Forbids Retained Blocker Lacks Opposite Side exceptional kept table)
open NineRequired (Contact)

set_option linter.unusedSectionVars false

namespace ForcedCosts

variable {V : Type} {x : V → E} {F W : Finset (Finset V)} {A B s t : Finset V} {S c : Set V} {a b p q u v w y z : V}

/-- All right angles are retained. -/
def Right (x : V → E) (a b : V) : Prop := ⟪x a, x b⟫_ℝ = 0

theorem right_retained : Retained x (Right x) := ⟨fun a b h => by unfold Right at *; rwa [real_inner_comm], fun _ _ h => h⟩

/-- **056ae section 1 at six or fewer pair contexts**: at least 23 contacts if two pair contexts are exceptional, or one lacks blockers on both sides. -/
theorem contacts_23 (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forbids (Right x) F v) (h9 : F.card = 9)
    (h6 : (ActivePairs.pairs x v F).card ≤ 6)
    (h : 2 ≤ (exceptional x v F (Blocker x v (Right x) F)).card ∨ ∃ t ∈ ActivePairs.pairs x v F, Opposite x v (Blocker x v (Right x) F) t) :
    23 ≤ (ActivePairs.contacts x v F).card := by
  have hk : (kept x v (Right x) F).card ≤ (ActivePairs.contacts x v F).card := Finset.card_le_card (Finset.filter_subset _ _)
  have tab : ∀ b ≤ 6, 2 ≤ b → 23 ≤ table b 2 := by decide
  rcases h with h | ⟨t, ht, ho⟩
  · obtain ⟨M, hM, h2⟩ := Finset.exists_subset_card_eq h
    have k := (TwoSidedRepairs.table_le_kept hx hF right_retained hf h9 hM (by omega)).1
    have : M.card ≤ (ActivePairs.pairs x v F).card := Finset.card_le_card (hM.trans (Finset.filter_subset _ _))
    rw [h2] at k this
    have := tab _ h6 this; omega
  · have k := (TwoSidedRepairs.opposite_le_kept hx hF right_retained hf h9 ht ho).1
    have : 0 < (ActivePairs.pairs x v F).card := Finset.card_pos.2 ⟨t, ht⟩
    have tab1 : ∀ b ≤ 6, 1 ≤ b → 23 ≤ table b 2 := by decide
    have := tab1 _ h6 this; omega

/-! ### The number of contacts -/

/-- The pairs of bases with a common ray. -/
noncomputable def crossed (W : Finset (Finset V)) : Finset (Finset (Finset V)) := (W.powersetCard 2).filter fun P => ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ ¬Disjoint A B

theorem two_common (hx : Cutting.IsRays x) (hA : IsBase x A) (hB : IsBase x B) (hAB : A ≠ B) (pA : p ∈ A) (pB : p ∈ B) (qA : q ∈ A) (qB : q ∈ B) : p = q := by
  by_contra hpq
  refine hAB (Finset.eq_of_subset_of_card_le (fun w hw => ?_) (by rw [hA.card_eq, hB.card_eq]))
  by_cases e1 : p = w
  · exact e1 ▸ pB
  by_cases e2 : q = w
  · exact e2 ▸ qB
  exact third_in hx hB pB qB hpq (adj_in hA pA hw e1) (adj_in hA qA hw e2)

/-- **The repetitions**: at least `∑ (r(z) - 1)` pairs of bases have a common ray. -/
theorem excess_le (hx : Cutting.IsRays x) (hW : ∀ t ∈ W, IsBase x t) (Z : Finset V) : ∑ z ∈ Z, (mult W z - 1) ≤ (crossed W).card := by
  have key : ∀ z, ∃ P : Finset (Finset (Finset V)), mult W z - 1 ≤ P.card ∧ ∀ p ∈ P, ∃ A ∈ W, ∃ B ∈ W, A ≠ B ∧ z ∈ A ∧ z ∈ B ∧ p = {A, B} := by
    intro z
    by_cases h : z ∈ cover W
    · obtain ⟨A, hA, hz⟩ := h
      refine ⟨((W.filter fun t => z ∈ t).erase A).image fun B => {A, B}, ?_, ?_⟩
      · rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hA, hz⟩)]
        · rfl
        · intro B hB C hC e
          have hB' : B ≠ A := (Finset.mem_erase.1 (Finset.mem_coe.1 hB)).1
          have : B ∈ ({A, C} : Finset (Finset V)) := by
            have e : ({A, B} : Finset (Finset V)) = {A, C} := e
            rw [← e]; simp
          simpa [hB'] using this
      · intro p hp
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hp
        rw [Finset.mem_erase, Finset.mem_filter] at hB
        exact ⟨A, hA, B, hB.2.1, hB.1.symm, hz, hB.2.2, rfl⟩
    · exact ⟨∅, by rw [not_cover.1 h]; simp, by simp⟩
  choose P h1 h2 using key
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [← Finset.card_biUnion]
  · refine Finset.card_le_card fun p hp => ?_
    obtain ⟨z, -, hp⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨A, hA, B, hB, hAB, zA, zB, rfl⟩ := h2 z p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨by simp [Finset.insert_subset_iff, hA, hB], Finset.card_pair hAB⟩,
      A, by simp, B, by simp, hAB, Finset.not_disjoint_iff.2 ⟨z, zA, zB⟩⟩
  · intro z _ z' _ hzz
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨A, hA, B, hB, hAB, zA, zB, rfl⟩ := h2 z p hp
    obtain ⟨A', -, B', -, hAB', zA', zB', e⟩ := h2 z' _ hp'
    have m : ∀ C ∈ ({A, B} : Finset (Finset V)), z' ∈ C := fun C hC => by
      rw [e] at hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC; rcases hC with rfl | rfl <;> assumption
    exact hzz (two_common hx (hW A hA) (hW B hB) hAB zA zB (m A (by simp)) (m B (by simp)))

/-- **At most one contact for each two bases without a common ray.** -/
theorem contacts_crossed (hx : Cutting.IsRays x) (hW : ∀ t ∈ W, IsBase x t) {K : Finset (Sym2 V)}
    (hK : ∀ k ∈ K, ∃ A ∈ W, ∃ B ∈ W, ∃ a b, k = s(a, b) ∧ Contact x v A B a b) : K.card + (crossed W).card ≤ W.card.choose 2 := by
  have key : ∀ k ∈ K, ∃ P, P ∈ W.powersetCard 2 \ crossed W ∧ ∃ A ∈ W, ∃ B ∈ W, ∃ a b, P = {A, B} ∧ k = s(a, b) ∧ Contact x v A B a b := by
    intro k hk
    obtain ⟨A, hA, B, hB, a, b, rfl, h⟩ := hK k hk
    have ne : A ≠ B := by rintro rfl; exact Finset.disjoint_left.1 h.disj h.memA h.memA
    refine ⟨{A, B}, Finset.mem_sdiff.2 ⟨Finset.mem_powersetCard.2 ⟨by simp [Finset.insert_subset_iff, hA, hB], Finset.card_pair ne⟩, fun hc => ?_⟩,
      A, hA, B, hB, a, b, rfl, rfl, h⟩
    obtain ⟨-, C, hC, D, hD, hCD, hn⟩ := Finset.mem_filter.1 hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
    exacts [hCD rfl, hn h.disj, hn h.disj.symm, hCD rfl]
  choose! g h1 h2 using key
  have c1 : K.card ≤ (W.powersetCard 2 \ crossed W).card := by
    refine Finset.card_le_card_of_injOn g h1 fun s hs s' hs' e => ?_
    obtain ⟨A, hA, B, hB, a, b, e1, rfl, c⟩ := h2 s hs
    obtain ⟨A', hA', B', hB', a', b', e2, rfl, c'⟩ := h2 s' hs'
    rw [e, e2] at e1
    have m1 : A' ∈ ({A, B} : Finset (Finset V)) := e1 ▸ by simp
    have m2 : B' ∈ ({A, B} : Finset (Finset V)) := e1 ▸ by simp
    have ne : A' ≠ B' := by rintro rfl; exact Finset.disjoint_left.1 c'.disj c'.memA c'.memA
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
    rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
    · exact absurd rfl ne
    · obtain ⟨rfl, rfl⟩ := NineRequired.contact_unique hx (hW _ hA) (hW _ hB) c c'
      rfl
    · obtain ⟨rfl, rfl⟩ := NineRequired.contact_unique hx (hW _ hA) (hW _ hB) c
        ⟨c'.disj.symm, c'.memB, c'.memA, c'.actB, c'.actA, by rw [real_inner_comm]; exact c'.orth⟩
      exact Sym2.eq_swap
    · exact absurd rfl ne
  have c2 := Finset.card_sdiff_add_card_eq_card (s := crossed W) (t := W.powersetCard 2) (Finset.filter_subset _ _)
  rw [Finset.card_powersetCard] at c2
  omega

/-! ### The two poles in one base -/

/-- Expansion in a base, copied from EightPairs. -/
theorem expand_base {a b c : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : ⟪a, b⟫_ℝ = 0) (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) :
    ∃ k l m : ℝ, 0 < k ∧ 0 < l ∧ 0 < m ∧
      ∀ p q : E, ⟪p, q⟫_ℝ = k * (⟪p, a⟫_ℝ * ⟪q, a⟫_ℝ) + l * (⟪p, b⟫_ℝ * ⟪q, b⟫_ℝ) + m * (⟪p, c⟫_ℝ * ⟪q, c⟫_ℝ) := by
  have na := norm_pos_iff.2 ha
  have nb := norm_pos_iff.2 hb
  have nc := norm_pos_iff.2 hc
  refine ⟨(‖a‖⁻¹) ^ 2, (‖b‖⁻¹) ^ 2, (‖c‖⁻¹) ^ 2, by positivity, by positivity, by positivity, fun p q => ?_⟩
  have h := SevenApart.expand (a := ‖a‖⁻¹ • a) (b := ‖b‖⁻¹ • b) (c := ‖c‖⁻¹ • c) (norm_smul_inv_norm (𝕜 := ℝ) ha)
    (norm_smul_inv_norm (𝕜 := ℝ) hb) (norm_smul_inv_norm (𝕜 := ℝ) hc) (by simp [real_inner_smul_left, real_inner_smul_right, hab])
    (by simp [real_inner_smul_left, real_inner_smul_right, hac]) (by simp [real_inner_smul_left, real_inner_smul_right, hbc]) p
  have e := congrArg (fun z => ⟪z, q⟫_ℝ) h
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right] at e
  rw [e, real_inner_comm q a, real_inner_comm q b, real_inner_comm q c]; ring

theorem three_terms (hx : Cutting.IsRays x) (hb : IsBase x t) (ht : t = {u, v, w}) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (p q : V) :
    ∃ l m : ℝ, 0 < l ∧ 0 < m ∧ ⟪x p, x q⟫_ℝ = ⟪x u, x p⟫_ℝ * ⟪x u, x q⟫_ℝ / ⟪x u, x u⟫_ℝ + l * (⟪x v, x p⟫_ℝ * ⟪x v, x q⟫_ℝ) +
      m * (⟪x w, x p⟫_ℝ * ⟪x w, x q⟫_ℝ) := by
  subst ht
  have h1 := (adj_in hb (a := u) (b := v) (by simp) (by simp) uv).2
  have h2 := (adj_in hb (a := u) (b := w) (by simp) (by simp) uw).2
  have h3 := (adj_in hb (a := v) (b := w) (by simp) (by simp) vw).2
  obtain ⟨k, l, m, hk, hl, hm, H⟩ := expand_base (hx.ne_zero u) (hx.ne_zero v) (hx.ne_zero w) h1 h2 h3
  have pu : 0 < ⟪x u, x u⟫_ℝ := real_inner_self_pos.2 (hx.ne_zero u)
  have e := H (x u) (x u)
  have h1 : ⟪x u, x v⟫_ℝ = 0 := h1
  have h2 : ⟪x u, x w⟫_ℝ = 0 := h2
  rw [h1, h2] at e
  have ek : k = 1 / ⟪x u, x u⟫_ℝ := by
    rw [eq_div_iff pu.ne']
    have : ⟪x u, x u⟫_ℝ * (k * ⟪x u, x u⟫_ℝ - 1) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left pu.ne']
  refine ⟨l, m, hl, hm, ?_⟩
  rw [H (x p) (x q), ek]
  simp only [real_inner_comm (x u), real_inner_comm (x v), real_inner_comm (x w)]
  ring

/-- **Two mates `v`, `w` of `u` in one base; `p`, `q` at right angles to the mates `a`, `b` in another base.**  From one of `v`, `w` the rays `p`, `q`
do not lie strictly on the same side of the plane at a right angle to `u`. -/
theorem one_pole (hx : Cutting.IsRays x) (hb : IsBase x t) (ht : t = {u, v, w}) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (hb' : IsBase x s) (hs : s = {u, a, b}) (ua : u ≠ a) (ub : u ≠ b) (ab : a ≠ b) (ap : ⟪x a, x p⟫_ℝ = 0) (bq : ⟪x b, x q⟫_ℝ = 0) :
    (⟪x u, x p⟫_ℝ * ⟪x v, x p⟫_ℝ) * (⟪x u, x q⟫_ℝ * ⟪x v, x q⟫_ℝ) ≤ 0 ∨
      (⟪x u, x p⟫_ℝ * ⟪x w, x p⟫_ℝ) * (⟪x u, x q⟫_ℝ * ⟪x w, x q⟫_ℝ) ≤ 0 := by
  obtain ⟨l, m, hl, hm, e1⟩ := three_terms hx hb ht uv uw vw p q
  obtain ⟨_, _, -, -, e2⟩ := three_terms hx hb' hs ua ub ab p q
  rw [e2, ap, bq] at e1
  by_contra h
  push Not at h
  have k1 := mul_pos hl h.1
  have k2 := mul_pos hm h.2
  have e3 : l * (⟪x v, x p⟫_ℝ * ⟪x v, x q⟫_ℝ) + m * (⟪x w, x p⟫_ℝ * ⟪x w, x q⟫_ℝ) = 0 := by linarith
  have : l * ((⟪x u, x p⟫_ℝ * ⟪x v, x p⟫_ℝ) * (⟪x u, x q⟫_ℝ * ⟪x v, x q⟫_ℝ)) +
      m * ((⟪x u, x p⟫_ℝ * ⟪x w, x p⟫_ℝ) * (⟪x u, x q⟫_ℝ * ⟪x w, x q⟫_ℝ)) =
      ⟪x u, x p⟫_ℝ * ⟪x u, x q⟫_ℝ * (l * (⟪x v, x p⟫_ℝ * ⟪x v, x q⟫_ℝ) + m * (⟪x w, x p⟫_ℝ * ⟪x w, x q⟫_ℝ)) := by ring
  rw [e3, mul_zero] at this
  linarith

/-! ### A mate as the prescribed ray -/

namespace Ten
variable (h : Ten x F u)
include h

section pole
variable (ht : t ∈ F) (hut : u ∈ t) (hvt : v ∈ t) (hvu : v ≠ u)
include ht hut hvt hvu

theorem pole_base : ∀ s ∈ F.erase t, IsBase x s ∧ v ∉ s := fun s hs =>
  ⟨h.geo.base s (Finset.mem_of_mem_erase hs), fun hv => h.gone ht hut hvt hvu ⟨s, hs, hv⟩⟩

/-- **The nine other bases forbid the mate `v` at one.** -/
theorem pole_forbids : Forbids (Right x) (F.erase t) v := by
  intro c hv hno
  by_contra hn
  push Not at hn
  have k : Colours (orthGraph x) F c := ⟨fun a ha b hb o => hno a ha b hb o.ne o.2, fun s hs => by
    by_cases e : s = t
    · exact ⟨v, e ▸ hvt, hv⟩
    · exact hn s (Finset.mem_erase.2 ⟨e, hs⟩)⟩
  have o := adj_in (h.geo.base t ht) hut hvt hvu.symm
  exact hno u (h.one c k) v hv o.ne o.2

/-- `k = (r - 1) + ∑ r(z)` over `D(v)`; only `≤` is needed. -/
theorem pole_pairs : (ActivePairs.pairs x v (F.erase t)).card + 1 ≤ mult F u + ∑ z ∈ far x F t v, mult F z := by
  have hsub : ActivePairs.pairs x v (F.erase t) ⊆ (F.filter fun s => u ∈ s).erase t ∪ (far x F t v).biUnion fun z => F.filter fun s => z ∈ s := by
    intro s hs
    obtain ⟨hs, a, ha, o⟩ := Finset.mem_filter.1 hs
    obtain ⟨hst, hsF⟩ := Finset.mem_erase.1 hs
    have hv := (h.pole_base ht hut hvt hvu s hs).2
    have ad : (orthGraph x).Adj v a := ⟨fun e => hv (e ▸ ha), o⟩
    by_cases e : a = u
    · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hst, Finset.mem_filter.2 ⟨hsF, e ▸ ha⟩⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, mem_far.2 ⟨⟨s, hsF, ha⟩, ad, fun hat => ?_⟩, Finset.mem_filter.2 ⟨hsF, ha⟩⟩)
      exact h.gone ht hut hat e ⟨s, hs, ha⟩
  have k := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have k2 := Finset.card_biUnion_le (s := far x F t v) (t := fun z => F.filter fun s => z ∈ s)
  have k3 := Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨ht, hut⟩ : t ∈ F.filter fun s => u ∈ s)
  have k4 : 0 < mult F u := mem_cover.1 h.mem
  unfold mult at *
  omega

section other
variable (hs : s ∈ F) (hst : s ≠ t) (hus : u ∈ s) (has : a ∈ s) (hau : a ≠ u)
include hs hst hus has hau

omit ht hut hvt hvu hst in
theorem blocker_far (hy : Blocker x v (Right x) (F.erase t) s a y) : y ∈ far x F s a := by
  obtain ⟨-, o, B, hB, d, hyB⟩ := hy
  have hys : y ∉ s := fun k => Finset.disjoint_left.1 d k hyB
  exact mem_far.2 ⟨⟨B, Finset.mem_of_mem_erase hB, hyB⟩, ⟨fun e => hys (e ▸ has), o⟩, hys⟩

theorem mate_active : ⟪x v, x a⟫_ℝ ≠ 0 := fun o => by
  have hv := (h.pole_base ht hut hvt hvu s (Finset.mem_erase.2 ⟨hst, hs⟩)).2
  have ua := adj_in (h.geo.base s hs) hus has hau.symm
  have k := third_in h.geo.rays (h.geo.base t ht) hut hvt hvu.symm ua ⟨fun e => hv (e ▸ has), o⟩
  exact h.gone ht hut k hau ⟨s, Finset.mem_erase.2 ⟨hst, hs⟩, has⟩

theorem mate_pair : s ∈ ActivePairs.pairs x v (F.erase t) :=
  Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hst, hs⟩, u, hus, (adj_in (h.geo.base t ht) hvt hut hvu).2⟩

/-- If `D(a)` has at most the ray `p`, the mate `a` lacks blockers on a side on which `p` does not lie. -/
theorem lacks (hD : far x F s a ⊆ {p}) {up : Bool} (hp : ¬Side x v u up p) : Lacks x v (Blocker x v (Right x) (F.erase t)) s a up :=
  ⟨u, hus, (adj_in (h.geo.base t ht) hvt hut hvu).2, fun y hy hside => by
    have := hD (h.blocker_far hs hus has hau hy)
    rw [Finset.mem_singleton] at this; exact hp (this ▸ hside)⟩

theorem exceptional_of (hD : far x F s a ⊆ {p}) : s ∈ exceptional x v (F.erase t) (Blocker x v (Right x) (F.erase t)) := by
  refine Finset.mem_filter.2 ⟨h.mate_pair ht hut hvt hvu hs hst hus has hau, a, has, h.mate_active ht hut hvt hvu hs hst hus has hau, ?_⟩
  by_cases k : Side x v u true p
  · refine ⟨false, h.lacks ht hut hvt hvu hs hst hus has hau hD fun k' => ?_⟩
    simp only [Side, ite_true, Bool.false_eq_true, ite_false] at k k'; exact lt_asymm k k'
  · exact ⟨true, h.lacks ht hut hvt hvu hs hst hus has hau hD k⟩

end other

/-- **The contacts**: each has an end in a mate of `u` in another base, or lies in two bases that miss `u`. -/
theorem pole_contacts {β : V → Finset V} (hβ : ∀ v ∈ mates F u, β v ∈ F ∧ u ∈ β v ∧ v ∈ β v) :
    (ActivePairs.contacts x v (F.erase t)).card + (crossed (F.filter fun s => u ∉ s)).card ≤
      ∑ a ∈ mates F u \ t, (far x F (β a) a).card + (F.filter fun s => u ∉ s).card.choose 2 := by
  set I := (mates F u \ t).biUnion fun a => (far x F (β a) a).image fun b => s(a, b) with hI
  have c1 : I.card ≤ ∑ a ∈ mates F u \ t, (far x F (β a) a).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => Finset.card_image_le)
  have ends : ∀ {A B a b}, A ∈ F.erase t → B ∈ F.erase t → Contact x v A B a b → u ∈ A → s(a, b) ∈ I := by
    intro A B a b hA hB k huA
    have hAF := Finset.mem_of_mem_erase hA
    have vu := (adj_in (h.geo.base t ht) hvt hut hvu).2
    have hau : a ≠ u := by rintro rfl; exact k.actA vu
    have hm : a ∈ mates F u := mem_mates.2 ⟨A, hAF, huA, k.memA, hau⟩
    have hat : a ∉ t := fun e => h.gone ht hut e hau ⟨A, hA, k.memA⟩
    obtain ⟨b1, b2, b3⟩ := hβ a hm
    have e : β a = A := only_of_le (h.mate_mult hm).le hAF k.memA b1 b3
    have hbA : b ∉ A := fun e => Finset.disjoint_left.1 k.disj e k.memB
    refine Finset.mem_biUnion.2 ⟨a, Finset.mem_sdiff.2 ⟨hm, hat⟩, Finset.mem_image.2 ⟨b, ?_, rfl⟩⟩
    rw [e]
    exact mem_far.2 ⟨⟨B, Finset.mem_of_mem_erase hB, k.memB⟩, ⟨fun e => hbA (e ▸ k.memA), k.orth⟩, hbA⟩
  have c2 := contacts_crossed (v := v) (W := F.filter fun s => u ∉ s) (K := ActivePairs.contacts x v (F.erase t) \ I) h.geo.rays
    (fun s hs => h.geo.base s (Finset.mem_filter.1 hs).1) fun k hk => by
      obtain ⟨hk, hn⟩ := Finset.mem_sdiff.1 hk
      obtain ⟨a, b, rfl, A, hA, B, hB, c⟩ := ActivePairs.exists_ends hk
      refine ⟨A, Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hA, fun e => hn (ends hA hB c e)⟩,
        B, Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hB, fun e => hn ?_⟩, a, b, rfl, c⟩
      rw [Sym2.eq_swap]
      exact ends hB hA ⟨c.disj.symm, c.memB, c.memA, c.actB, c.actA, by rw [real_inner_comm]; exact c.orth⟩ e
  have c3 := Finset.card_le_card_sdiff_add_card (s := ActivePairs.contacts x v (F.erase t)) (t := I)
  omega

end pole
end Ten
end ForcedCosts
