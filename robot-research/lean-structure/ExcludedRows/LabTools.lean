import ExcludedRows.Geo
import ExcludedRows.Enum
import TwentyFiveExtra.Rows

/-!
# From the labels to the rays

`rings_len`: an odd ring has as many rays as one of the even sets of codes.  `cuts_ge`: the chosen pairs save at most all that is saved.  `leafy`: the condition of `LeafMap` in codes.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace ExcludedRows

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open TakeOver PatternRule FlatBudget SharedOnce BlockedCandidates
open ElevenThrough28 (deg dec gr lv6 lv7 AdjL Codes)
open TwoAverages (Cand measurable_cand)
open Turns (nx nx_norm nx_zero)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {es : List ℕ} {B : ℕ → Finset V} {ct : ℕ → V}

/-- As `Lab.rings_le`: an odd ring is an even set of codes. -/
lemma rings_len (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (L : Lab T es B ct) {R : Finset V} (hR : R ∈ OddCycles.oddRings T) :
    ∃ s ∈ es.sublists.filter fun s => s.length % 2 == 1 && (List.range 11).all fun i => deg s i % 2 == 0, s.length = R.card := by
  have hL := linear_of_embedding hx hT
  have nb : ∀ v, (OddCycles.linked T v).card ≤ 2 := fun v => (Finset.card_le_card fun A hA => mem_through.2
    ⟨(Finset.mem_filter.1 hA).1, (Finset.mem_filter.1 hA).2.1⟩).trans (hF v)
  have facts : ∀ R ∈ OddCycles.oddRings T, Odd R.card ∧ (∀ v ∈ R, Shared T v) ∧ ∀ v ∈ R, ∀ A ∈ T, v ∈ A →
      ∃ w ∈ A, w ≠ v ∧ w ∈ R ∧ ∀ u ∈ A, u ∈ R → u = v ∨ u = w := fun R hR => by
    obtain ⟨o, -, f⟩ := OddCycles.ring_facts nb hR
    have sub : ∀ v, OddCycles.linked T v ⊆ through T v := fun v A hA => mem_through.2 ⟨(Finset.mem_filter.1 hA).1, (Finset.mem_filter.1 hA).2.1⟩
    refine ⟨o, fun v hv => shared_iff.2 ((f v hv).1.ge.trans (Finset.card_le_card (sub v))), fun v hv A hA vA => (f v hv).2 A ?_⟩
    rw [Finset.eq_of_subset_of_card_le (sub v) (by rw [(f v hv).1]; exact hF v)]
    exact mem_through.2 ⟨hA, vA⟩
  let φ : Finset V → List ℕ := fun R => es.filter fun c => ct c ∈ R
  have im : ∀ R ∈ OddCycles.oddRings T, (φ R).toFinset.image ct = R := fun R hR => by
    ext v; simp only [φ, Finset.mem_image, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨c, ⟨-, h⟩, rfl⟩; exact h
    · intro h
      obtain ⟨c, hc, rfl⟩ := L.exists_code hL ((facts R hR).2.1 v h)
      exact ⟨c, ⟨hc, h⟩, rfl⟩
  have len : ∀ l : List ℕ, l ⊆ es → l.Nodup → (l.toFinset.image ct).card = l.length := fun l hl hn => by
    have := L.sum_image hF hl hn fun _ => (1 : ℕ)
    rw [Finset.sum_const, smul_eq_mul, mul_one] at this; rw [this]; simp
  have ev : ∀ R ∈ OddCycles.oddRings T, φ R ∈ (es.sublists.filter fun s => s.length % 2 == 1 && (List.range 11).all fun i => deg s i % 2 == 0) := fun R hR => by
    obtain ⟨o, sh, f⟩ := facts R hR
    have sub : φ R ⊆ es := fun c hc => List.mem_of_mem_filter hc
    refine List.mem_filter.2 ⟨List.mem_sublists.2 List.filter_sublist, ?_⟩
    rw [Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [← len _ sub (L.codes.nodup.filter _), im R hR]; simpa using Nat.odd_iff.1 o
    · have hi : i < 11 := List.mem_range.1 hi
      have e : ((at_ (φ R) i).toFinset.image ct) = R ∩ B i := by
        ext v; simp only [at_, φ, Finset.mem_image, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_inter]
        constructor
        · rintro ⟨c, ⟨⟨hc, h⟩, h'⟩, rfl⟩; exact ⟨h, (L.ct_at hF hc (by omega)).2 h'⟩
        · rintro ⟨h, h'⟩
          obtain ⟨c, hc, rfl⟩ := L.exists_code hL (sh v h)
          exact ⟨c, ⟨⟨hc, h⟩, (L.ct_at hF hc (by omega)).1 h'⟩, rfl⟩
      rw [← at_length, ← len (at_ (φ R) i) (fun c hc => sub (List.mem_of_mem_filter hc)) ((L.codes.nodup.filter _).filter _), e]
      rcases (R ∩ B i).eq_empty_or_nonempty with h | ⟨v, hv⟩
      · rw [h]; rfl
      · obtain ⟨vR, vA⟩ := Finset.mem_inter.1 hv
        obtain ⟨w, wA, wv, wR, o⟩ := f v vR (B i) (L.mem i (by omega)) vA
        have : R ∩ B i = {v, w} := by
          ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => o u h.2 h.1, by rintro (rfl | rfl); exacts [⟨vR, vA⟩, ⟨wR, wA⟩]⟩
        rw [this, Finset.card_pair wv.symm]; rfl
  exact ⟨φ R, ev R hR, by rw [← len _ (fun c hc => List.mem_of_mem_filter hc) (L.codes.nodup.filter _), im R hR]⟩

lemma cut_nonneg (g : V → V → Option V) (v w : V) : 0 ≤ cut T g x v w := by unfold cut; split <;> positivity

/-- The chosen pairs `P` save at most all that is saved. -/
lemma cuts_ge (hL : Linear T) (g : V → V → Option V) {P : Finset (V × V)}
    (hP : ∀ p ∈ P, Shared T p.1 ∧ Shared T p.2 ∧ p.2 ≠ p.1 ∧ ∃ A ∈ T, p.1 ∈ A ∧ p.2 ∈ A) :
    ∑ p ∈ P, cut T g x p.1 p.2 ≤ ∑ v with Shared T v, cuts T g x v := by
  rw [Finset.sum_finset_product P (P.image Prod.fst) (fun v => {w | (v, w) ∈ P}) (fun p => by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨⟨p, h, rfl⟩, h⟩, fun h => h.2⟩)]
  refine (Finset.sum_le_sum fun v hv => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => ?_)
  · unfold cuts
    rw [← Finset.sum_biUnion fun A hA A' hA' n => Finset.disjoint_left.2 fun w h1 h2 => ?_]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => cut_nonneg g v w
      obtain ⟨-, s, n, A, hA, vA, wA⟩ := hP _ (Finset.mem_filter.1 hw).2
      exact Finset.mem_biUnion.2 ⟨A, mem_through.2 ⟨hA, vA⟩, mem_mt.2 ⟨n, wA, s⟩⟩
    · obtain ⟨a1, a2⟩ := mem_through.1 hA
      obtain ⟨b1, b2⟩ := mem_through.1 hA'
      obtain ⟨c1, c2, -⟩ := mem_mt.1 h1
      exact n (hL.eq a1 b1 c1 c2 a2 (mem_mt.1 h2).2.1 b2)
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hP p hp).1⟩
  · unfold cuts; exact Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun w _ => cut_nonneg g v w

/-- The chains of a graph: `(z, x, f)`, codes. -/
abbrev Chs := List (ℕ × ℕ × ℕ)

/-- The map given by the chains. -/
noncomputable def gmap (ct : ℕ → V) : Chs → V → V → Option V
  | [], _, _ => none
  | c :: cs, z, w => if ct c.1 = z ∧ ct c.2.1 = w then some (ct c.2.2) else gmap ct cs z w

omit [Fintype V] in
lemma gmap_some {cs : Chs} {z w f : V} (h : gmap ct cs z w = some f) : ∃ c ∈ cs, ct c.1 = z ∧ ct c.2.1 = w ∧ ct c.2.2 = f := by
  induction cs with
  | nil => simp [gmap] at h
  | cons c cs ih =>
    unfold gmap at h
    split_ifs at h with k
    · exact ⟨c, List.mem_cons_self, k.1, k.2, by simpa using h⟩
    · obtain ⟨d, hd, k⟩ := ih h; exact ⟨d, List.mem_cons_of_mem _ hd, k⟩

/-- `i` is an end of the code `c`. -/
def on (c i : ℕ) : Bool := c / 11 == i || c % 11 == i

/-- The condition of `LeafMap`, in codes. -/
def leafy (es : List ℕ) (c : ℕ × ℕ × ℕ) : Bool :=
  es.contains c.1 && es.contains c.2.1 && es.contains c.2.2 && c.2.1 != c.1 && c.2.2 != c.2.1 &&
    ((List.range 12).any fun i => on c.1 i && on c.2.1 i && !on c.2.2 i) &&
    (List.range 12).any fun i => on c.2.1 i && on c.2.2 i && (List.range 12).any fun j => j != i && on c.2.2 j && es.all fun d => d == c.2.2 || !on d j

omit [Fintype V] in
lemma leafy_map (hL : Linear T) (hF : Flat T) (L : Lab T es B ct) {cs : Chs} (h : ∀ c ∈ cs, leafy es c = true) : LeafMap T (gmap ct cs) := by
  intro z w f e
  obtain ⟨c, hc, rfl, rfl, rfl⟩ := gmap_some e
  have h := h c hc
  simp only [leafy, Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq, List.any_eq_true, List.mem_range, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, n1⟩, n2⟩, i, hi, ⟨i1, i2⟩, i3⟩, j, hj, ⟨j1, j2⟩, k, hk, ⟨k1, k2⟩, k3⟩ := h
  have at' : ∀ {c i}, c ∈ es → i < 12 → (ct c ∈ B i ↔ on c i = true) := fun {c i} hc hi => by
    rw [L.ct_at hF hc hi]; simp [on]
  refine ⟨L.shared_ct m1, fun h => n1 (L.ct_inj hF m2 m1 h), fun h => n2 (L.ct_inj hF m3 m2 h),
    ⟨B i, L.mem i hi, (at' m1 hi).2 i1, (at' m2 hi).2 i2, fun h => by rw [at' m3 hi, i3] at h; exact absurd h (by decide)⟩,
    B j, L.mem j hj, (at' m2 hj).2 j1, (at' m3 hj).2 j2, B k, L.mem k hk, fun h => k1 (L.inj _ hk _ hj h), (at' m3 hk).2 k2, fun w hw nw sw => ?_⟩
  obtain ⟨d, hd, rfl⟩ := L.exists_code hL sw
  rcases k3 d hd with rfl | h
  · exact nw rfl
  · rw [at' hd hk, h] at hw; exact absurd hw (by decide)

omit [Fintype V] in
lemma gmap_eq (hF : Flat T) (L : Lab T es B ct) {cs : Chs} (h : ∀ c ∈ cs, leafy es c = true) (hn : (cs.map fun c => (c.1, c.2.1)).Nodup) {c : ℕ × ℕ × ℕ} (hc : c ∈ cs) :
    gmap ct cs (ct c.1) (ct c.2.1) = some (ct c.2.2) := by
  have m : ∀ c ∈ cs, c.1 ∈ es ∧ c.2.1 ∈ es := fun c hc => by
    have h := h c hc
    simp only [leafy, Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩
  clear h
  induction cs with
  | nil => simp at hc
  | cons d cs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    unfold gmap
    rcases List.mem_cons.1 hc with rfl | hc
    · rw [if_pos ⟨rfl, rfl⟩]
    · rw [if_neg, ih hn.2 hc fun c hc => m c (List.mem_cons_of_mem _ hc)]
      rintro ⟨e1, e2⟩
      have a := m d List.mem_cons_self
      have b := m c (List.mem_cons_of_mem _ hc)
      refine hn.1 (List.mem_map.2 ⟨c, hc, ?_⟩)
      rw [L.ct_inj hF a.1 b.1 e1, L.ct_inj hF a.2 b.2 e2]

/-- **All chains together.** -/
theorem chains_ge (hL : Linear T) (hF : Flat T) (L : Lab T es B ct) {cs : Chs} (h : ∀ c ∈ cs, leafy es c = true) (hn : (cs.map fun c => (c.1, c.2.1)).Nodup) :
    (cs.map fun c => dir.real (Al T x (ct c.1) (ct c.2.1) ∩ {p | Cand p (nx x (ct c.2.2))})).sum ≤ ∑ v with Shared T v, cuts T (gmap ct cs) x v := by
  have lm := leafy_map hL hF L h
  have m : ∀ c ∈ cs, c.1 ∈ es ∧ c.2.1 ∈ es := fun c hc => by
    have h := h c hc
    simp only [leafy, Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩
  let P : Finset (V × V) := (cs.map fun c => (c.1, c.2.1)).toFinset.image fun q => (ct q.1, ct q.2)
  have pq : ∀ q ∈ (cs.map fun c => (c.1, c.2.1)).toFinset, ∃ c ∈ cs, q = (c.1, c.2.1) := fun q hq => by
    obtain ⟨c, hc, e⟩ := List.mem_map.1 (List.mem_toFinset.1 hq); exact ⟨c, hc, e.symm⟩
  refine le_trans (le_of_eq ?_) (cuts_ge (x := x) hL (gmap ct cs) (P := P) fun p hp => ?_)
  · rw [Finset.sum_image fun a ha b hb e => ?_, List.sum_toFinset _ hn, List.map_map]
    · refine congrArg _ (List.map_congr_left fun c hc => ?_)
      simp only [Function.comp]
      unfold cut; rw [gmap_eq hF L h hn hc]
    · obtain ⟨c, hc, rfl⟩ := pq a ha
      obtain ⟨d, hd, rfl⟩ := pq b hb
      obtain ⟨e1, e2⟩ := Prod.mk.injEq _ _ _ _ ▸ e
      exact Prod.ext (L.ct_inj hF (m c hc).1 (m d hd).1 e1) (L.ct_inj hF (m c hc).2 (m d hd).2 e2)
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨c, hc, rfl⟩ := pq q hq
    obtain ⟨s1, n1, -, ⟨A, hA, a1, a2, -⟩, -⟩ := lm _ _ _ (gmap_eq hF L h hn hc)
    exact ⟨s1, L.shared_ct (m c hc).2, n1, A, hA, a1, a2⟩

end ExcludedRows
