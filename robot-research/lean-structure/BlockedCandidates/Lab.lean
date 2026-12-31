import BlockedCandidates.CheckSound
import BlockedCandidates.Base

/-!
# The bases of a list, numbered

`Lab T es B ct`: the twelve bases of `T` are `B 0, …, B 11`, and `B 11` has only private rays; `es` the codes of the pairs with a common ray, `ct c` this ray.
`exists_lab`: a numbering by one of the listed graphs exists if one base has only private rays.
-/

open scoped InnerProductSpace

namespace BlockedCandidates

open Classical TriangleRules SinksCandidates
open NoFourfold (Covered Shared through)
open FlatBudget
open ReflectedRepairs (ex cm priv OfType)
open ElevenThrough28 (deg dec gr lv6 lv7 AdjL Codes Rep Sparse ends)

structure Lab {V : Type} (T : Finset (Finset V)) (es : List ℕ) (B : ℕ → Finset V) (ct : ℕ → V) : Prop where
  mem : ∀ i < 12, B i ∈ T
  inj : ∀ i < 12, ∀ j < 12, B i = B j → i = j
  surj : ∀ t ∈ T, ∃ i < 12, B i = t
  loose : ∀ v ∈ B 11, ¬Shared T v
  codes : Codes es
  adj : ∀ i < 11, ∀ j < 11, AdjL es i j ↔ i ≠ j ∧ ∃ v, v ∈ B i ∧ v ∈ B j
  ct_mem : ∀ c ∈ es, ct c ∈ B (c / 11) ∧ ct c ∈ B (c % 11)

/-- The codes at the vertex `i`. -/
def at_ (es : List ℕ) (i : ℕ) : List ℕ := es.filter fun c => c / 11 = i ∨ c % 11 = i

lemma at_length (es : List ℕ) (i : ℕ) : (at_ es i).length = deg es i := by
  rw [ElevenThrough28.deg_eq, List.countP_eq_length_filter]; rfl

namespace Lab

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {es : List ℕ} {B : ℕ → Finset V} {ct : ℕ → V}

omit [Fintype V] in
lemma lt (L : Lab T es B ct) {c : ℕ} (hc : c ∈ es) : c / 11 < 11 ∧ c % 11 < 11 ∧ c / 11 ≠ c % 11 := by
  have := L.codes.lt c hc; omega

section
variable (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (hF : Flat T)
include hL hF

omit hL hF in
omit [Fintype V] in
lemma shared_of (L : Lab T es B ct) {i j : ℕ} (hi : i < 12) (hj : j < 12) (hij : i ≠ j) {v : V} (h1 : v ∈ B i) (h2 : v ∈ B j) : Shared T v :=
  ⟨B i, L.mem i hi, B j, L.mem j hj, fun e => hij (L.inj i hi j hj e), h1, h2⟩

omit hL hF in
omit [Fintype V] in
lemma shared_ct (L : Lab T es B ct) {c : ℕ} (hc : c ∈ es) : Shared T (ct c) :=
  L.shared_of (by have := L.lt hc; omega) (by have := L.lt hc; omega) (L.lt hc).2.2 (L.ct_mem c hc).1 (L.ct_mem c hc).2

omit hL in
omit [Fintype V] in
lemma through_ct (L : Lab T es B ct) {c : ℕ} (hc : c ∈ es) : B (c / 11) ≠ B (c % 11) ∧ through T (ct c) = {B (c / 11), B (c % 11)} := by
  obtain ⟨h1, h2, h3⟩ := L.lt hc
  have n : B (c / 11) ≠ B (c % 11) := fun e => h3 (L.inj _ (by omega) _ (by omega) e)
  refine ⟨n, (Finset.eq_of_subset_of_card_le (fun t ht => ?_) (by rw [Finset.card_pair n]; exact hF _)).symm⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  exacts [mem_through.2 ⟨L.mem _ (by omega), (L.ct_mem c hc).1⟩, mem_through.2 ⟨L.mem _ (by omega), (L.ct_mem c hc).2⟩]

omit hL in
omit [Fintype V] in
lemma ct_at (L : Lab T es B ct) {c : ℕ} (hc : c ∈ es) {i : ℕ} (hi : i < 12) : ct c ∈ B i ↔ c / 11 = i ∨ c % 11 = i := by
  obtain ⟨h1, h2, h3⟩ := L.lt hc
  constructor
  · intro h
    have : B i ∈ through T (ct c) := mem_through.2 ⟨L.mem i hi, h⟩
    rw [(L.through_ct hF hc).2, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e
    · exact Or.inl (L.inj _ (by omega) _ hi e.symm)
    · exact Or.inr (L.inj _ (by omega) _ hi e.symm)
  · rintro (rfl | rfl)
    exacts [(L.ct_mem c hc).1, (L.ct_mem c hc).2]

omit hL in
omit [Fintype V] in
lemma ct_inj (L : Lab T es B ct) {c d : ℕ} (hc : c ∈ es) (hd : d ∈ es) (h : ct c = ct d) : c = d := by
  have a := L.lt hc
  have h1 := (L.ct_at hF hd (show c / 11 < 12 by omega)).1 (h ▸ (L.ct_mem c hc).1)
  have h2 := (L.ct_at hF hd (show c % 11 < 12 by omega)).1 (h ▸ (L.ct_mem c hc).2)
  have := L.codes.lt c hc
  have := L.codes.lt d hd
  omega

omit hF in
omit [Fintype V] in
/-- Every centre has a code. -/
lemma exists_code (L : Lab T es B ct) {v : V} (hs : Shared T v) : ∃ c ∈ es, ct c = v := by
  obtain ⟨s, hs', t, ht, st, vs, vt⟩ := hs
  have sh : Shared T v := ⟨s, hs', t, ht, st, vs, vt⟩
  obtain ⟨i, hi, rfl⟩ := L.surj s hs'
  obtain ⟨j, hj, rfl⟩ := L.surj t ht
  have i11 : i ≠ 11 := by rintro rfl; exact L.loose v vs sh
  have j11 : j ≠ 11 := by rintro rfl; exact L.loose v vt sh
  have hij : i ≠ j := fun e => st (e ▸ rfl)
  have key : ∀ i < 11, ∀ j < 11, i ≠ j → v ∈ B i → v ∈ B j → 11 * i + j ∈ es → ct (11 * i + j) = v := fun i hi j hj hij h1 h2 h => by
    have hc := L.ct_mem _ h
    rw [show (11 * i + j) / 11 = i by omega, show (11 * i + j) % 11 = j by omega] at hc
    by_contra n
    exact hij (L.inj _ (by omega) _ (by omega) (hL.eq (L.mem i (by omega)) (L.mem j (by omega)) n hc.1 h1 hc.2 h2))
  rcases (L.adj i (by omega) j (by omega)).2 ⟨hij, v, vs, vt⟩ with h | h
  · exact ⟨_, h, key i (by omega) j (by omega) hij vs vt h⟩
  · exact ⟨_, h, key j (by omega) i (by omega) hij.symm vt vs h⟩

lemma shared_eq (L : Lab T es B ct) : Finset.univ.filter (Shared T) = es.toFinset.image ct := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, List.mem_toFinset]
  exact ⟨L.exists_code hL, by rintro ⟨c, hc, rfl⟩; exact L.shared_ct hc⟩

omit [Fintype V] in
lemma sharedIn_eq (L : Lab T es B ct) {i : ℕ} (hi : i < 12) : sharedIn T (B i) = (at_ es i).toFinset.image ct := by
  ext v
  simp only [sharedIn, Finset.mem_filter, Finset.mem_image, List.mem_toFinset, at_, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨c, hc, rfl⟩ := L.exists_code hL h2
    exact ⟨c, ⟨hc, (L.ct_at hF hc hi).1 h1⟩, rfl⟩
  · rintro ⟨c, ⟨hc, h4⟩, rfl⟩
    exact ⟨(L.ct_at hF hc hi).2 h4, L.shared_ct hc⟩

omit hL in
omit [Fintype V] in
lemma sum_image {A : Type} [AddCommMonoid A] (L : Lab T es B ct) {l : List ℕ} (hl : l ⊆ es) (hn : l.Nodup) (f : V → A) :
    ∑ v ∈ l.toFinset.image ct, f v = (l.map fun c => f (ct c)).sum := by
  rw [Finset.sum_image fun a ha b hb h => L.ct_inj hF (hl (by simpa using ha)) (hl (by simpa using hb)) h, List.sum_toFinset _ hn]

lemma sum_shared {A : Type} [AddCommMonoid A] (L : Lab T es B ct) (f : V → A) : ∑ v with Shared T v, f v = (es.map fun c => f (ct c)).sum := by
  rw [← L.sum_image hF (List.Subset.refl _) L.codes.nodup, ← L.shared_eq hL hF]

omit [Fintype V] in
lemma card_shared (L : Lab T es B ct) {i : ℕ} (hi : i < 12) : (sharedIn T (B i)).card = deg es i := by
  have := L.sum_image hF (l := at_ es i) (fun c hc => List.mem_of_mem_filter hc) (L.codes.nodup.filter _) fun _ => (1 : ℕ)
  rw [← L.sharedIn_eq hL hF hi, Finset.sum_const, smul_eq_mul, mul_one] at this
  rw [this, ← at_length]; simp

omit hL hF in
omit [Fintype V] in
lemma sum_bases {A : Type} [AddCommMonoid A] (L : Lab T es B ct) (f : Finset V → A) : ∑ t ∈ T, f t = ((List.range 12).map fun i => f (B i)).sum := by
  have : T = (Finset.range 12).image B := by
    ext t; simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨fun h => L.surj t h, by rintro ⟨i, hi, rfl⟩; exact L.mem i hi⟩
  rw [this, Finset.sum_image fun i hi j hj h => L.inj i (by simpa using hi) j (by simpa using hj) h]
  rfl

omit [Fintype V] in
lemma cm_eq (L : Lab T es B ct) {c : ℕ} (hc : c ∈ es) : cm T (B (c / 11)) (ct c) = di es c ∧ cm T (B (c % 11)) (ct c) = dj es c := by
  have h := L.lt hc
  have key : ∀ i < 12, ct c ∈ B i → cm T (B i) (ct c) = deg es i - 1 := fun i hi hm => by
    unfold cm; rw [Finset.card_erase_of_mem (show ct c ∈ sharedIn T (B i) from Finset.mem_filter.2 ⟨hm, L.shared_ct hc⟩), L.card_shared hL hF hi]
  exact ⟨key _ (by omega) (L.ct_mem c hc).1, key _ (by omega) (L.ct_mem c hc).2⟩

omit [Fintype V] in
lemma type (L : Lab T es B ct) {c : ℕ} (hc : c ∈ es) : OfType T (ct c) (ca es c) (cb es c) := by
  obtain ⟨n, h⟩ := L.through_ct hF hc
  obtain ⟨e1, e2⟩ := L.cm_eq hL hF hc
  unfold ca cb
  rcases le_total (di es c) (dj es c) with g | g
  · rw [max_eq_right g, min_eq_left g]; exact ⟨_, _, n.symm, h.trans (Finset.pair_comm _ _), e2, e1⟩
  · rw [max_eq_left g, min_eq_right g]; exact ⟨_, _, n, h, e1, e2⟩

include hT
lemma far_ct (L : Lab T es B ct) {c : ℕ} (hc : c ∈ es) {i : ℕ} (hi : c / 11 = i ∨ c % 11 = i) :
    far T (B i) (ct c) = if c / 11 = i then dj es c else di es c := by
  obtain ⟨n, h⟩ := L.through_ct hF hc
  obtain ⟨e1, e2⟩ := L.cm_eq hL hF hc
  have := (L.lt hc).2.2
  split_ifs with g
  · subst g; rw [far_eq hT n.symm (h.trans (Finset.pair_comm _ _)), e2]
  · obtain rfl := hi.resolve_left g; rw [far_eq hT n h, e1]

lemma far_mem (L : Lab T es B ct) {i : ℕ} (hi : i < 12) (k : ℕ) : k ∈ nbd es i ↔ ∃ v ∈ sharedIn T (B i), k = far T (B i) v := by
  rw [L.sharedIn_eq hL hF hi]
  simp only [nbd, List.mem_map, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have h := List.mem_filter.1 hc
    exact ⟨ct c, ⟨c, hc, rfl⟩, (L.far_ct hT hL hF h.1 (by simpa using h.2)).symm⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    have h := List.mem_filter.1 hc
    exact ⟨c, hc, (L.far_ct hT hL hF h.1 (by simpa using h.2)).symm⟩

omit hT hL hF in
omit [Fintype V] in
lemma lmin_eq (l : List ℕ) : sInf {k | k ∈ l} = lmin l := by
  cases l with
  | nil => simp [lmin]
  | cons a l =>
    have h : ∀ (l : List ℕ) a, l.foldr min a ∈ a :: l ∧ ∀ k ∈ a :: l, l.foldr min a ≤ k := by
      intro l a
      induction l with
      | nil => simp
      | cons b l ih =>
        obtain ⟨h1, h2⟩ := ih
        simp only [List.foldr_cons, List.mem_cons] at *
        refine ⟨?_, ?_⟩
        · rcases min_choice b (l.foldr min a) with h | h <;> rw [h] <;> tauto
        · rintro k (rfl | rfl | hk)
          exacts [(min_le_right _ _).trans (h2 _ (Or.inl rfl)), min_le_left _ _, (min_le_right _ _).trans (h2 _ (Or.inr hk))]
    obtain ⟨h1, h2⟩ := h l a
    exact le_antisymm (Nat.sInf_le h1) (le_csInf ⟨_, h1⟩ h2)

lemma sup_eq (L : Lab T es B ct) {i : ℕ} (hi : i < 12) : (sharedIn T (B i)).sup (far T (B i)) = lmax (nbd es i) := by
  have h : ∀ (l : List ℕ) k, lmax l ≤ k ↔ ∀ a ∈ l, a ≤ k := fun l k => by
    induction l with
    | nil => simp [lmax]
    | cons a l ih => simp only [lmax, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp] at *; rw [ih]
  refine eq_of_forall_ge_iff fun k => ?_
  rw [h, Finset.sup_le_iff]
  constructor
  · intro g a ha; obtain ⟨v, hv, rfl⟩ := (L.far_mem hT hL hF hi a).1 ha; exact g v hv
  · intro g v hv; exact g _ ((L.far_mem hT hL hF hi _).2 ⟨v, hv, rfl⟩)

/-- The savings of the bases. -/
lemma saving_eq (L : Lab T es B ct) (b : Bool) {i : ℕ} (hi : i < 12) : saving b G T (B i) = sve full es b i (ones G T (B i)) := by
  unfold saving sve full
  rw [L.card_shared hL hF hi, L.sup_eq hT hL hF hi, ← lmin_eq]
  congr 2; ext k; exact (L.far_mem hT hL hF hi k).symm

lemma ones_le (L : Lab T es B ct) {i : ℕ} (hi : i < 12) : ones G T (B i) ≤ 3 - deg es i := by
  rw [← L.card_shared hL hF hi, ← (hT _ (L.mem i hi)).card_eq]
  have : ones G T (B i) + (sharedIn T (B i)).card ≤ (B i).card := by
    unfold ones sharedIn
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun v h1 h2 => (priv_of (Finset.mem_filter.1 h1).2.1).2 (Finset.mem_filter.1 h2).2)]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  omega
end

/-- The odd rings are odd sets of codes with an even number at each vertex. -/
lemma rings_le {x : V → E} (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (L : Lab T es B ct) : (OddCycles.oddRings T).card ≤ evens es := by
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
  unfold evens
  rw [← List.toFinset_card_of_nodup ((List.nodup_sublists.2 L.codes.nodup).filter _)]
  refine Finset.card_le_card_of_injOn φ (fun R hR => by simpa using List.mem_toFinset.2 (ev R hR)) fun R hR R' hR' h => ?_
  rw [← im R hR, ← im R' hR', h]

end Lab

/-- **A numbering exists.** -/
theorem exists_lab {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T)
    (h12 : T.card = 12) {B0 : Finset V} (h0 : B0 ∈ T) (hl : ∀ v ∈ B0, ¬Shared T v) {L N w : ℕ} (hC : ElevenThrough28.Complete L N w)
    (hc : ElevenThrough28.codesOk L w N = true) (hw : numShared T = w) : ∃ i < N, ∃ B ct, Lab T (dec w (gr L i)) B ct := by
  have hr := rays_of hx
  have hT' : ∀ t ∈ T, (orthGraph x).IsNClique 3 t := fun t ht => SharedOnce.basesOf hx hT t ht
  set S := T.erase B0 with hS
  have ST : S ⊆ T := Finset.erase_subset _ _
  have cS : S.card = 11 := by rw [hS, Finset.card_erase_of_mem h0, h12]
  let σ : Fin 11 ≃ S := (S.equivFinOfCardEq cS).symm
  have adjS : ∀ A ∈ S, ∀ {D}, D ∈ T → A ≠ D → (∃ v, v ∈ A ∧ v ∈ D) → D ∈ S := fun A hA D hD n ⟨v, h1, h2⟩ => Finset.mem_erase.2 ⟨by
    rintro rfl; exact hl v h2 ⟨A, ST hA, D, hD, n, h1, h2⟩, hD⟩
  let H : SimpleGraph (Fin 11) := ⟨fun i j => (GB V).Adj (σ i).1 (σ j).1, ⟨fun _ _ h => (GB V).symm.symm _ _ h⟩, ⟨fun i h => (GB V).loopless.irrefl _ h⟩⟩
  have hH : ∀ i j, H.Adj i j ↔ (GB V).Adj (σ i).1 (σ j).1 := fun _ _ => Iff.rfl
  have mS := fun i => (σ i).2
  have degH : ∀ i, (Finset.univ.filter fun j => H.Adj i j).card = (SharedOnce.nb (GB V) S (σ i).1).card := fun i => by
    refine Finset.card_bij (fun j _ => (σ j).1) (fun j hj => SharedOnce.mem_nb.2 ⟨mS j, (Finset.mem_filter.1 hj).2⟩)
      (fun a _ b _ h => σ.injective (Subtype.ext h)) fun A hA => ?_
    obtain ⟨h1, h2⟩ := SharedOnce.mem_nb.1 hA
    refine ⟨σ.symm ⟨A, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    rw [hH, Equiv.apply_symm_apply]; exact h2
  have th := thinT hr hT' hF
  have sp : Sparse H := ⟨fun i => by
      have := deg_three hr hT' hF ST (mS i)
      rw [← degH i] at this; convert this,
    fun i j k a b c => th.three _ (ST (mS i)) _ (ST (mS j)) _ (ST (mS k)) a b c,
    fun i j k l a b c d e f => th.four _ (ST (mS i)) _ (ST (mS j)) _ (ST (mS k)) _ (ST (mS l)) (fun h => a (σ.injective (Subtype.ext h)))
      (fun h => b (σ.injective (Subtype.ext h))) c d e f⟩
  have en : ends H = 2 * w := by
    have hs := handshake hr hT' hF ST
    have i1 : inner T S = Finset.univ.filter (Shared T) := by
      ext v; rw [mem_inner, Finset.mem_filter]
      refine ⟨fun h => ⟨Finset.mem_univ _, h.1⟩, fun h => ⟨h.2, fun t ht => Finset.mem_erase.2 ⟨?_, (mem_through.1 ht).1⟩⟩⟩
      rintro rfl; exact hl v (mem_through.1 ht).2 h.2
    rw [i1] at hs
    change _ = 2 * numShared T at hs
    rw [← hw, ← hs, ← Finset.sum_coe_sort S, ← σ.sum_comp]
    unfold ends
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← degH i, Finset.card_filter]
  obtain ⟨i, hi, e, R⟩ := hC H sp en
  have C := ElevenThrough28.codesOk_sound N hc i hi
  refine ⟨i, hi, fun k => if h : k < 11 then (σ (e ⟨k, h⟩)).1 else B0, ?_⟩
  set B : ℕ → Finset V := fun k => if h : k < 11 then (σ (e ⟨k, h⟩)).1 else B0 with hB
  have b1 : ∀ k (h : k < 11), B k = (σ (e ⟨k, h⟩)).1 := fun k h => by rw [hB]; simp only [dif_pos h]
  have b2 : B 11 = B0 := by rw [hB]; simp
  have bi : ∀ a < 11, ∀ b < 11, B a = B b → a = b := fun a ha b hb h => by
    rw [b1 a ha, b1 b hb] at h
    exact congrArg Fin.val (e.injective (σ.injective (Subtype.ext h)))
  have bS : ∀ a < 11, B a ∈ S := fun a ha => by rw [b1 a ha]; exact mS _
  have ad : ∀ a < 11, ∀ b < 11, AdjL (dec w (gr L i)) a b ↔ a ≠ b ∧ ∃ v, v ∈ B a ∧ v ∈ B b := fun a ha b hb => by
    rw [← R ⟨a, ha⟩ ⟨b, hb⟩, hH, gb_adj, b1 a ha, b1 b hb]
    refine and_congr_left fun _ => not_congr ⟨fun h => ?_, fun h => by subst h; rfl⟩
    exact bi a ha b hb (by rw [b1 a ha, b1 b hb]; exact h)
  have cv : ∀ c, ∃ v, c ∈ dec w (gr L i) → v ∈ B (c / 11) ∧ v ∈ B (c % 11) := fun c => by
    by_cases hc : c ∈ dec w (gr L i)
    · have := C.lt c hc
      obtain ⟨-, v, h⟩ := (ad (c / 11) (by omega) (c % 11) (by omega)).1 (Or.inl (by rwa [show 11 * (c / 11) + c % 11 = c by omega]))
      exact ⟨v, fun _ => h⟩
    · obtain ⟨v, -⟩ := Finset.card_pos.1 (show 0 < B0.card by rw [(hT B0 h0).card_eq]; norm_num)
      exact ⟨v, fun h => absurd h hc⟩
  choose ct hct using cv
  have split : ∀ a < 12, a < 11 ∨ a = 11 := fun a ha => by omega
  refine ⟨ct, ⟨fun a ha => ?_, fun a ha b hb h => ?_, fun t ht => ?_, by rw [b2]; exact hl, C, ad, hct⟩⟩
  · rcases split a ha with h | rfl
    exacts [ST (bS a h), by rw [b2]; exact h0]
  · rcases split a ha with h1 | rfl <;> rcases split b hb with h2 | rfl
    · exact bi a h1 b h2 h
    · exact absurd (h.trans b2) (Finset.ne_of_mem_erase (bS a h1))
    · exact absurd (h.symm.trans b2) (Finset.ne_of_mem_erase (bS b h2))
    · rfl
  · by_cases h : t = B0
    · exact ⟨11, by norm_num, b2.trans h.symm⟩
    · have tS : t ∈ S := Finset.mem_erase.2 ⟨h, ht⟩
      refine ⟨(e.symm (σ.symm ⟨t, tS⟩)).1, by omega, ?_⟩
      rw [b1 _ (Fin.is_lt _)]; simp

end BlockedCandidates
