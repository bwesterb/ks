import TwoInteriors.One
import NoSharedExtra.Odd
import SevenChoices.Main

/-!
# Two interiors among seven choices at thirteen bases (math-model 107m): main theorems

READ THIS.  `oneInterior` (in `Zero`) is the first statement, `twoInterior` the second, `soleBlocker` the consequence for the axes.  Hypotheses: `CitedZero`, `CitedOne` (earlier results) and
`Runs` (the six rows of the tables).
-/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul triangle)
open OneCut (RayCritical)
open LooseFull (Bas bg base_adj base_card base_eq mem_of_two Thin Flat Full)
open InternalRays (NoFull)
open InteriorChoice

namespace TwoInteriors

variable {V : Type} [Fintype V] {x : V → E} {S F : Finset V} {D : V}

/-- A component all of whose bases are met by a matching has even order. -/
theorem even_of_met (M : Finset V) (hM : NoSharedExtra.IsMatching x M) (c : (bg (orthGraph x)).ConnectedComponent) (met : ∀ B : Bas (orthGraph x), B ∈ c.supp → ∃ v ∈ M, v ∈ B.1) :
    Nat.card c.supp % 2 = 0 := by
  let A : V → Finset (Bas (orthGraph x)) := fun v => Finset.univ.filter fun B => B ∈ c.supp ∧ v ∈ B.1
  have e : (Finset.univ.filter fun B : Bas (orthGraph x) => B ∈ c.supp) = M.biUnion A := by
    ext B; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h => by obtain ⟨v, vM, vB⟩ := met B h; exact ⟨v, vM, h, vB⟩, fun ⟨v, _, h, _⟩ => h⟩
  have dj : ∀ v ∈ M, ∀ w ∈ M, v ≠ w → Disjoint (A v) (A w) := fun v hv w hw n => Finset.disjoint_left.2 fun B h1 h2 =>
    n (hM.2 B.1 B.2 v hv w hw (Finset.mem_filter.1 h1).2.2 (Finset.mem_filter.1 h2).2.2)
  have two : ∀ v ∈ M, 2 ∣ (A v).card := fun v hv => by
    obtain ⟨P, hP, Q, hQ, PQ, vP, vQ, only⟩ := NoSharedExtra.two_bases (hM.1 v hv)
    have a : (bg (orthGraph x)).Adj ⟨P, hP⟩ ⟨Q, hQ⟩ := ⟨fun k => PQ (congrArg Subtype.val k), v, vP, vQ⟩
    by_cases h : (⟨P, hP⟩ : Bas (orthGraph x)) ∈ c.supp
    · have h' : (⟨Q, hQ⟩ : Bas (orthGraph x)) ∈ c.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at h ⊢; rw [← h]; exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj a).symm
      have : A v = {⟨P, hP⟩, ⟨Q, hQ⟩} := by
        ext B; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨-, vB⟩; rcases only B.1 B.2 vB with k | k; exacts [Or.inl (Subtype.ext k), Or.inr (Subtype.ext k)]
        · rintro (rfl | rfl); exacts [⟨h, vP⟩, ⟨h', vQ⟩]
      rw [this, Finset.card_pair fun k => PQ (congrArg Subtype.val k)]
    · have h' : (⟨Q, hQ⟩ : Bas (orthGraph x)) ∉ c.supp := fun k => h (by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at k ⊢; rw [← k]; exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj a)
      have : A v = ∅ := Finset.filter_eq_empty_iff.2 fun B _ ⟨h1, vB⟩ => by
        rcases only B.1 B.2 vB with k | k
        exacts [h ((Subtype.ext k : B = ⟨P, hP⟩) ▸ h1), h' ((Subtype.ext k : B = ⟨Q, hQ⟩) ▸ h1)]
      rw [this]; simp
  have : Nat.card c.supp = (M.biUnion A).card := by
    rw [← e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [this, Finset.card_biUnion dj]
  exact Nat.mod_eq_zero_of_dvd (Finset.dvd_sum two)

section
variable (I : Sit x S F D)
include I

/-- **Without a full base no neighbour of `F` is met by a private choice**: each odd component has only one of the three bases that the ordinary choices do not meet. -/
theorem Sit.ordinary (O3 : NoSharedExtra.ThreeOdd) (nf : NoFull x) {t : Finset V} (ht : t ∈ old x F) {s : V} (sS : s ∈ S) (st : s ∈ t) : mul (orthGraph x) s = 2 := by
  have hG := thin I.crit.ks
  refine (I.flat.once_or_twice s).resolve_left fun s1 => ?_
  obtain ⟨f5, f2⟩ := I.choice.five ⟨I.crit, I.flat.order, I.flat.thirteen, I.le2⟩
  obtain ⟨hB, tF, nd⟩ := Finset.mem_filter.1 ht
  set M := S.filter fun s => mul (orthGraph x) s = 2 with hMdef
  have mM : ∀ v, v ∈ M ↔ v ∈ S ∧ mul (orthGraph x) v = 2 := fun v => by rw [hMdef, Finset.mem_filter]
  have hM : NoSharedExtra.IsMatching x M := ⟨fun v hv => ((mM v).1 hv).2, fun t ht u hu v hv ut vt => I.choice.one ht ((mM u).1 hu).1 ((mM v).1 hv).1 ut vt⟩
  -- the bases that are not met
  let U : Finset (Bas (orthGraph x)) := Finset.univ.filter fun B => ∀ v ∈ M, v ∉ B.1
  have cU : U.card = 3 := by
    have h1 := SevenChoices.card_met M fun t ht u hu v hv ut vt => hM.2 t ht u hu v hv ut vt
    have h2 : ∑ v ∈ M, mul (orthGraph x) v = 10 := by
      rw [Finset.sum_congr rfl fun v hv => hM.1 v hv, Finset.sum_const, f5]; rfl
    have h3 := Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) (fun t => ∃ v ∈ M, v ∈ t)
    rw [h1, h2, I.flat.thirteen] at h3
    have h4 : U.card = ((bases (orthGraph x)).filter fun t => ¬∃ v ∈ M, v ∈ t).card := Finset.card_bij (fun B _ => B.1)
      (fun B hB => Finset.mem_filter.2 ⟨B.2, by have := (Finset.mem_filter.1 hB).2; push Not; exact this⟩) (fun B _ C _ k => Subtype.ext k)
      fun t ht => ⟨⟨t, (Finset.mem_filter.1 ht).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by have := (Finset.mem_filter.1 ht).2; push Not at this; exact this⟩, rfl⟩
    omega
  -- every odd component has one
  let K := {c : (bg (orthGraph x)).ConnectedComponent // Nat.card c.supp % 2 = 1}
  have k3 : Fintype.card K = 3 := by rw [← Nat.card_eq_fintype_card]; exact (O3 V x I.flat nf).1
  have ex : ∀ c : K, ∃ B ∈ U, (bg (orthGraph x)).connectedComponentMk B = c.1 := fun c => by
    by_contra no
    push Not at no
    have := even_of_met M hM c.1 fun B hB => by
      by_contra k; push Not at k
      exact no B (Finset.mem_filter.2 ⟨Finset.mem_univ _, k⟩) hB
    have := c.2; omega
  choose g g1 g2 using ex
  have gi : Function.Injective g := fun c d k => Subtype.ext (by rw [← g2 c, ← g2 d, k])
  have im : Finset.univ.image g = U := Finset.eq_of_subset_of_card_le (fun B hB => by obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hB; exact g1 c)
    (by rw [cU, Finset.card_image_of_injective _ gi, Finset.card_univ, k3])
  have uni : ∀ B ∈ U, ∀ C ∈ U, (bg (orthGraph x)).Adj B C → False := fun B hB C hC a => by
    rw [← im] at hB hC
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hB; obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hC
    have := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj a
    rw [g2, g2] at this
    exact a.ne (by rw [Subtype.ext this])
  rw [Finset.not_disjoint_iff] at nd
  obtain ⟨a, at', aF⟩ := nd
  refine uni ⟨t, hB⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun v hv vt => ?_⟩) ⟨F, I.choice.base⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun v hv vF => I.choice.misses v ((mM v).1 hv).1 vF⟩)
    ⟨fun k => tF (congrArg Subtype.val k), a, at', aF⟩
  have := I.choice.one hB ((mM v).1 hv).1 sS vt st
  subst this
  have := ((mM v).1 hv).2; omega

/-- **The input without a full base.** -/
theorem Sit.without (O : OneInterior) (O3 : NoSharedExtra.ThreeOdd) (nf : NoFull x) : Without x S F D := by
  have ax : ∀ t ∈ old x F, ∀ a ∈ t, a ∈ F → mul (orthGraph x) a = 2 := fun t ht a at' aF => by
    obtain ⟨hB, tF, -⟩ := Finset.mem_filter.1 ht
    refine le_antisymm (I.le2 a) ?_
    rw [LooseFull.mul_eq]
    exact Finset.one_lt_card.2 ⟨t, Finset.mem_filter.2 ⟨hB, at'⟩, F, Finset.mem_filter.2 ⟨I.choice.base, aF⟩, tF⟩
  refine ⟨I.input O, nf, ?_, fun t ht s sS st => I.ordinary O3 nf ht sS st, fun t ht m hm mt => (I.flat.once_or_twice m).resolve_right fun m2 => ?_⟩
  · by_contra k
    refine nf F I.choice.base ?_
    have : ∀ t ∈ old x F, ∃ a ∈ F, a ∈ t := fun t ht => by
      obtain ⟨a, aF, s, -, m, -, -, e, -⟩ := I.pairs ht
      exact ⟨a, aF, by rw [e]; simp⟩
    haveI nV : Nonempty V := ⟨D⟩
    choose! a h1 h2 using this
    have im : (old x F).image a = F := by
      refine Finset.eq_of_subset_of_card_le (fun v hv => by obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hv; exact h1 t ht) ?_
      rw [Finset.card_image_of_injOn, base_card I.choice.base]
      · omega
      · intro t ht t' ht' k
        by_contra n
        exact Finset.disjoint_left.1 (I.apart ht ht' n) (h2 t ht) (by rw [show a t = a t' from k]; exact h2 t' ht')
    intro v hv
    rw [← im] at hv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hv
    exact ax t ht _ (h2 t ht) (h1 t ht)
  · obtain ⟨a, aF, s, sS, m', hm', -, e, -⟩ := I.pairs ht
    have mm : m = m' := by
      obtain ⟨-, mF, mS, -⟩ := Finset.mem_filter.1 hm
      rw [e] at mt
      simp only [Finset.mem_insert, Finset.mem_singleton] at mt
      rcases mt with rfl | rfl | k
      exacts [absurd aF mF, absurd sS mS, k]
    subst mm
    refine nf t (Finset.mem_filter.1 ht).1 fun v hv => ?_
    have s2 := I.ordinary O3 nf ht sS (by rw [e]; simp)
    have a2 := ax t ht a (by rw [e]; simp) aF
    rw [e] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption

end

/-- **The second statement of 107m.** -/
theorem twoInterior (C : CitedZero) (C1 : CitedOne) (R : Runs) : TwoInterior := by
  intro V _ x fl S F c
  have O := oneInterior C R
  have le2 : ∀ v, mul (orthGraph x) v ≤ 2 := fun v => by have := fl.once_or_twice v; omega
  obtain ⟨D, DS, Di⟩ := O V x fl.ks (by rw [fl.order]; norm_num) le2 S F c
  by_contra k
  have only : ∀ s ∈ S, s ∈ interiors x F → s = D := fun s sS si => by
    by_contra n
    exact k (Finset.one_lt_card.2 ⟨s, Finset.mem_filter.2 ⟨sS, si⟩, D, Finset.mem_filter.2 ⟨DS, Di⟩, n⟩)
  have I : Sit x S F D := ⟨fl.critical C1.thirteen, fl, c, DS, Di, fun s sS n => by
    have : ¬s ∈ interiors x F := fun q => n (only s sS q)
    simp only [interiors, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at this
    obtain ⟨a, aF, k⟩ := this
    exact ⟨a, aF, fun q => c.misses s sS (q ▸ aF), k⟩⟩
  by_cases nf : NoFull x
  · exact R.absent x S F D (I.without O C1.odd nf)
  · have ex : ∃ t ∈ bases (orthGraph x), Full (orthGraph x) t := by
      by_contra no; push Not at no; exact nf fun t ht => no t ht
    refine R.present x S F D ⟨I.input O, ex, C1.loose V x fl, C1.pendants V x fl, fun A hA B hB n a b => C1.disjoint V x fl A B hA hB n a b, C1.reserve V x fl, fun u v u2 v2 e => ?_⟩
    refine C1.mates V x fl u v u2 v2 e.1 fun ⟨t, ht, ut, vt⟩ => ?_
    exact e.2 (by first | exact ⟨e.1.ne, t, ht, ut, vt⟩ | exact ⟨t, ht, ut, vt⟩)

/-- **One of the axes has just one blocker in `S`.**  Every axis has one, a ray blocks at most one axis, and there are at most five blockers. -/
theorem soleBlocker (T : TwoInterior) : SoleBlocker := by
  intro V _ x fl S F c
  have hK := fl.ks
  have t2 := T V x fl S F c
  by_contra no
  let B : V → Finset V := fun a => S.filter fun s => (orthGraph x).Adj a s
  have two : ∀ a ∈ F, 2 ≤ (B a).card := fun a aF => by
    have one : (B a).Nonempty := by
      by_contra k
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at k
      obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := hK.uncolourable {z | z ∈ S ∨ z = a} fun p hp q hq n o => by
        rcases hp with hp | rfl <;> rcases hq with hq | rfl
        · exact c.indep p hp q hq ⟨n, o⟩
        · exact k hp ⟨n.symm, (isym _ _).trans o⟩
        · exact k hq ⟨n, o⟩
        · exact n rfl
      have hB : ({u, v, w} : Finset V) ∈ bases (orthGraph x) := triangle ⟨uv, o1⟩ ⟨uw, o2⟩ ⟨vw, o3⟩
      have out : ∀ p ∈ ({u, v, w} : Finset V), ¬(p ∈ S ∨ p = a) := fun p hp q => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        exacts [n1 q, n2 q, n3 q]
      by_cases e : ({u, v, w} : Finset V) = F
      · exact out a (e ▸ aF) (Or.inr rfl)
      · obtain ⟨s, sS, st⟩ := c.meets _ hB e; exact out s st (Or.inl sS)
    by_contra k
    have c1 : (B a).card = 1 := by have := one.card_pos; omega
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 c1
    have ms : ∀ z, z ∈ S ∧ (orthGraph x).Adj a z ↔ z = s := fun z => by rw [← Finset.mem_filter, show S.filter (fun s => (orthGraph x).Adj a s) = {s} from hs, Finset.mem_singleton]
    exact no ⟨a, aF, s, (ms s).2 rfl, fun z hz => (ms z).1 hz⟩
  have dj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (B a) (B b) := fun a aF b bF n => Finset.disjoint_left.2 fun s h1 h2 => by
    obtain ⟨sS, as⟩ := Finset.mem_filter.1 h1
    exact n (one_axis hK c.base aF bF (c.misses s sS) as (Finset.mem_filter.1 h2).2)
  have six : 6 ≤ (F.biUnion B).card := by
    rw [Finset.card_biUnion dj]
    have := Finset.card_nsmul_le_sum F (fun a => (B a).card) 2 two
    rw [base_card c.base, smul_eq_mul] at this; exact this
  have d : Disjoint (F.biUnion B) (S.filter fun s => s ∈ interiors x F) := Finset.disjoint_left.2 fun s h1 h2 => by
    obtain ⟨a, aF, h⟩ := Finset.mem_biUnion.1 h1
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 h2).2).2 a aF (Finset.mem_filter.1 h).2.2
  have le := Finset.card_le_card (show F.biUnion B ∪ (S.filter fun s => s ∈ interiors x F) ⊆ S from Finset.union_subset (Finset.biUnion_subset.2 fun a _ => Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [Finset.card_union_of_disjoint d, c.seven] at le
  omega

end TwoInteriors
