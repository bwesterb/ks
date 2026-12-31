import TwoMoreLines.Contacts
import EndpointCaps.Centres

/-!
# The two structures, treated together (056i, section 2; 056h, section 1)

`Labelled x H c`: the centres are `c 0, …, c 3`, and `c i`, `c j` lie in a common base exactly if `i`, `j` are joined in `H`.
`Outer H`: `0 - 1` and `2 - 3` are joined, `0 - 2`, `0 - 3`, `1 - 3` are not, `1 - 2` may be.  Without the edge `1 - 2` this is
056i, with it 056h.  In both cases the bases of `0 - 1` and `2 - 3` are omitted, and their private rays have at most two extra
neighbours, so `E ≤ N + 2` if `N` bounds the contacts of nine disjoint bases (`Labelled.extra_le`).
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TwoMoreLines

open EndPrices
open SharedWinner (basesAt)
open ThreeLoose (numExtra)
open EndpointCaps (numWith Sh mem_Sh)

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

theorem fin4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide

/-- The centres with their names, and the graph `H` on the names. -/
structure Labelled (x : V → E) (H : SimpleGraph (Fin 4)) (c : Fin 4 → V) : Prop where
  inj : Function.Injective c
  shared : ∀ u, IsShared (orthGraph x) u ↔ ∃ i, c i = u
  joined : ∀ i j, H.Adj i j ↔ i ≠ j ∧ ∃ t ∈ bases (orthGraph x), c i ∈ t ∧ c j ∈ t

/-- The two outer pairs. -/
structure Outer (H : SimpleGraph (Fin 4)) : Prop where
  h01 : H.Adj 0 1
  h23 : H.Adj 2 3
  h02 : ¬H.Adj 0 2
  h03 : ¬H.Adj 0 3
  h13 : ¬H.Adj 1 3

theorem labelled_of_iso {H : SimpleGraph (Fin 4)} (φ : centreGraph x ≃g H) : Labelled x H fun i => (φ.symm i).1 := by
  refine ⟨fun i j h => φ.symm.injective (Subtype.ext h), fun u => ⟨fun h => ⟨φ ⟨u, h⟩, by simp⟩, ?_⟩, fun i j => ?_⟩
  · rintro ⟨i, rfl⟩; exact (φ.symm i).2
  · rw [← φ.symm.map_adj_iff]
    show _ ≠ _ ∧ _ ↔ _
    rw [φ.symm.injective.ne_iff]

namespace Labelled

variable {H : SimpleGraph (Fin 4)} {c : Fin 4 → V}

theorem adj (L : Labelled x H c) {i j : Fin 4} (h : H.Adj i j) : (𝔾).Adj (c i) (c j) := by
  obtain ⟨hij, t, ht, h1, h2⟩ := (L.joined i j).1 h
  exact adj_of ht h1 h2 fun e => hij (L.inj e)

/-- The base of an edge of `H` without a third centre. -/
theorem base (L : Labelled x H c) {i j : Fin 4} (h : H.Adj i j) (hn : ∀ l, ¬(H.Adj i l ∧ H.Adj j l)) :
    ∃ v, ¬IsShared 𝔾 v ∧ ({v, c i, c j} : Finset V) ∈ bases 𝔾 := by
  obtain ⟨hij, t, ht, h1, h2⟩ := (L.joined i j).1 h
  obtain ⟨p, q, ip, iq, pq, rfl⟩ := tri_mem (mem_bases.1 ht) h1
  have key : ∀ r, r ∈ ({c i, p, q} : Finset V) → r ≠ c i → r ≠ c j → ¬IsShared 𝔾 r := fun r hr r1 r2 hs => by
    obtain ⟨l, rfl⟩ := (L.shared _).1 hs
    exact hn l ⟨(L.joined i l).2 ⟨fun e => r1 (e ▸ rfl), _, ht, h1, hr⟩, (L.joined j l).2 ⟨fun e => r2 (e ▸ rfl), _, ht, h2, hr⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at h2
  rcases h2 with e | e | e
  · exact absurd (L.inj e).symm hij
  · subst e
    refine ⟨q, key q (by simp) iq.ne' pq.ne', ?_⟩
    have : ({q, c i, c j} : Finset V) = {c i, c j, q} := by ext; simp; tauto
    rwa [this]
  · subst e
    refine ⟨p, key p (by simp) ip.ne' pq.ne, ?_⟩
    rwa [Finset.insert_comm]

/-- The two omitted bases. -/
theorem cut (L : Labelled x H c) (hf : Flat 𝔾) (O : Outer H) : ∃ v w, Cut 𝔾 {v, c 0, c 1} {w, c 2, c 3} v w := by
  obtain ⟨v, pv, hv⟩ := L.base O.h01 fun l h => by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := fin4 l
    rcases this with rfl | rfl | rfl | rfl
    exacts [h.1.ne rfl, h.2.ne rfl, O.h02 h.1, O.h03 h.1]
  obtain ⟨w, pw, hw⟩ := L.base O.h23 fun l h => by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := fin4 l
    rcases this with rfl | rfl | rfl | rfl
    exacts [O.h02 h.1.symm, O.h13 h.2.symm, h.1.ne rfl, h.2.ne rfl]
  have sh : ∀ i, IsShared 𝔾 (c i) := fun i => (L.shared _).2 ⟨i, rfl⟩
  have nv : ∀ i, c i ≠ v := fun i e => pv (e ▸ sh i)
  have nw : ∀ i, c i ≠ w := fun i e => pw (e ▸ sh i)
  refine ⟨v, w, hv, hw, Finset.disjoint_left.2 fun u h1 h2 => ?_, by simp, by simp, pv, pw, ?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hvw : v ≠ w := by
      rintro rfl
      have := base_eq (by rw [numBases_eq hf, ite_eq_right pv]) hv hw (by simp) (by simp)
      have h2 : c 2 ∈ ({v, c 0, c 1} : Finset V) := this ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton, nv, L.inj.eq_iff, false_or] at h2
      revert h2; decide
    rcases h1 with rfl | rfl | rfl
    · rcases h2 with h | h | h
      exacts [hvw h, nv _ h.symm, nv _ h.symm]
    all_goals
      rcases h2 with h | h | h
      · exact nw _ h
      all_goals exact absurd (L.inj h) (by decide)
  · intro u hu hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    exacts [absurd rfl hne, sh _, sh _]
  · intro u hu hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    exacts [absurd rfl hne, sh _, sh _]
  · intro u hu
    obtain ⟨i, rfl⟩ := (L.shared u).1 hu
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := fin4 i
    rcases this with rfl | rfl | rfl | rfl <;> simp

/-- **Not both `k` and `l` are at right angles to `i` or `j`**, for two edges `i - j`, `k - l` of `H` and `i`, `j` not joined to `l`. -/
theorem not_both (L : Labelled x H c) (hN : NoSquare 𝔾) {i j k l : Fin 4} (hij : H.Adj i j) (hkl : H.Adj k l) (hil : ¬H.Adj i l)
    (hjl : ¬H.Adj j l) (e1 : i ≠ l) (e2 : j ≠ l) (e3 : i ≠ k) (e4 : j ≠ k)
    (h1 : (𝔾).Adj (c k) (c i) ∨ (𝔾).Adj (c k) (c j)) (h2 : (𝔾).Adj (c l) (c i) ∨ (𝔾).Adj (c l) (c j)) : False := by
  have a1 := L.adj hij
  have a2 := L.adj hkl
  have tri : ∀ m, m ≠ l → ¬H.Adj m l → (𝔾).Adj (c k) (c m) → (𝔾).Adj (c l) (c m) → False := fun m hm hn p q =>
    hn ((L.joined m l).2 ⟨hm, _, base_of p.symm q.symm a2, by simp, by simp⟩)
  have sq : ∀ m n, m ≠ l → n ≠ k → (𝔾).Adj (c m) (c n) → (𝔾).Adj (c k) (c m) → (𝔾).Adj (c l) (c n) → False := fun m n hm hn a p q =>
    hN (c m) (c l) (c k) (c n) (fun e => hm (L.inj e)) (fun e => hn (L.inj e).symm) p.symm a a2.symm q
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact tri i e1 hil h1 h2
  · exact sq i j e1 e4 a1 h1 h2
  · exact sq j i e2 e3 a1.symm h1 h2
  · exact tri j e2 hjl h1 h2

/-- A private ray whose two mates are the centres `i`, `j` has at most two extra neighbours, if not both `k` and `l` are at right angles to
its mates. -/
theorem mm_le_two (L : Labelled x H c) (S : Covered11 x) {v : V} (hv : ¬IsShared 𝔾 v) {i j k l : Fin 4} (hij : i ≠ j)
    (hb : ({v, c i, c j} : Finset V) ∈ bases 𝔾)
    (hn : ((𝔾).Adj (c k) (c i) ∨ (𝔾).Adj (c k) (c j)) → ((𝔾).Adj (c l) (c i) ∨ (𝔾).Adj (c l) (c j)) → False) : mm 𝔾 v ≤ 2 := by
  have sh : ∀ i, IsShared 𝔾 (c i) := fun i => (L.shared _).2 ⟨i, rfl⟩
  have nv : ∀ i, v ≠ c i := fun i e => hv (e ▸ sh i)
  by_contra hlt
  have mi := mem_mates hb (a := v) (b := c i) (by simp) (by simp) (nv i)
  have mj := mem_mates hb (a := v) (b := c j) (by simp) (by simp) (nv j)
  have hz : 2 ≤ zz 𝔾 v := by
    have : ({c i, c j} : Finset V) ⊆ {u ∈ mates 𝔾 v | IsShared 𝔾 u} := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      exacts [Finset.mem_filter.2 ⟨mi, sh _⟩, Finset.mem_filter.2 ⟨mj, sh _⟩]
    have := Finset.card_le_card this
    rwa [Finset.card_pair fun e => hij (L.inj e)] at this
  have only : ∀ u ∈ mates 𝔾 v, u = c i ∨ u = c j := fun u hu => by
    have n1 : numBases 𝔾 v = 1 := by rw [numBases_eq S.flat, ite_eq_right hv]
    rcases adj_cases (mates_adj hu) with p | ⟨t, ht, vt, ut⟩
    · simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact absurd p hu.2
    · rw [base_eq n1 ht hb vt (by simp)] at ut
      simp only [Finset.mem_insert, Finset.mem_singleton] at ut
      rcases ut with e | e
      exacts [absurd e.symm (mates_adj hu).ne, e]
  have near : ∀ m, (𝔾).Adj (c m) (c i) ∨ (𝔾).Adj (c m) (c j) := fun m => by
    obtain ⟨h, hh, ha⟩ := centre_near_mate S hv (by omega) (by omega) (sh m)
    rcases only h hh with rfl | rfl
    exacts [Or.inl ha, Or.inr ha]
  exact hn (near k) (near l)

/-- **`E ≤ N + 2`** for both structures. -/
theorem extra_le (L : Labelled x H c) (O : Outer H) (S : Covered11 x) {N : ℕ} (hC : ContactBound 9 N) : numExtra 𝔾 ≤ N + 2 := by
  obtain ⟨v, w, C⟩ := L.cut S.flat O
  have h1 := C.extra_le S.ks S.flat (k := 9) S.eleven hC
  have h2 : mm 𝔾 v ≤ 2 := L.mm_le_two S C.v_private (k := 2) (l := 3) (by decide) C.X_base
    fun p q => L.not_both S.square O.h01 O.h23 O.h03 O.h13 (by decide) (by decide) (by decide) (by decide) p q
  have h3 : mm 𝔾 w ≤ 2 := L.mm_le_two S C.w_private (k := 1) (l := 0) (by decide) C.Y_base
    fun p q => L.not_both S.square O.h23 O.h01.symm (fun h => O.h02 h.symm) (fun h => O.h03 h.symm) (by decide) (by decide) (by decide)
      (by decide) p q
  omega

/-! ### The numbers of the two types -/

theorem Sh_eq (L : Labelled x H c) : Sh 𝔾 = Finset.univ.image c := by
  ext u; rw [mem_Sh, L.shared]; simp

theorem card_Sh (L : Labelled x H c) : (Sh 𝔾).card = 4 := by
  rw [L.Sh_eq, Finset.card_image_of_injective _ L.inj]; simp

/-- **The number of rays is 29.** -/
theorem card_rays (L : Labelled x H c) (S : Covered11 x) : Fintype.card V = 29 := by
  obtain ⟨h1, h2⟩ := counts S.flat
  have h3 : numShared 𝔾 = 4 := L.card_Sh
  rw [S.eleven] at h2
  omega

theorem zz_eq (L : Labelled x H c) (i : Fin 4) : zz 𝔾 (c i) = ({j | H.Adj i j} : Finset (Fin 4)).card := by
  rw [← Finset.card_image_of_injective _ L.inj]
  unfold zz
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨j, rfl⟩ := (L.shared u).1 h2
    have h3 := mates_adj h1
    rcases adj_cases h3 with p | ⟨t, ht, a, b⟩
    · simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and] at h1; exact absurd p h1.2
    · exact ⟨j, (L.joined i j).2 ⟨fun e => h3.ne (e ▸ rfl), t, ht, a, b⟩, rfl⟩
  · rintro ⟨j, h, rfl⟩
    obtain ⟨hij, t, ht, a, b⟩ := (L.joined i j).1 h
    exact ⟨mem_mates ht a b fun e => hij (L.inj e), (L.shared _).2 ⟨j, rfl⟩⟩

theorem numWith_eq (L : Labelled x H c) (S : Covered11 x) :
    2 * numWith 𝔾 2 + 6 * numWith 𝔾 3 = ∑ i, ({j | H.Adj i j} : Finset (Fin 4)).card := by
  rw [← EndpointCaps.sum_zz S.square S.flat, L.Sh_eq, Finset.sum_image fun _ _ _ _ h => L.inj h]
  exact Finset.sum_congr rfl fun i _ => L.zz_eq i

/-- No base with three centres, if `H` has no triangle. -/
theorem no_three (L : Labelled x H c) (hH : ∀ i j l, H.Adj i j → H.Adj i l → H.Adj j l → False) : numWith 𝔾 3 = 0 := by
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t ht h3 => ?_)
  have hall : {u ∈ t | IsShared 𝔾 u} = t := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [(mem_bases.1 ht).card_eq, h3])
  obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 (mem_bases.1 ht)
  have sh : ∀ u ∈ ({p, q, r} : Finset V), ∃ i, c i = u := fun u hu => (L.shared u).1 (Finset.mem_filter.1 (hall ▸ hu)).2
  obtain ⟨i, rfl⟩ := sh p (by simp)
  obtain ⟨j, rfl⟩ := sh q (by simp)
  obtain ⟨l, rfl⟩ := sh r (by simp)
  exact hH i j l ((L.joined i j).2 ⟨fun e => pq.ne (e ▸ rfl), _, ht, by simp, by simp⟩)
    ((L.joined i l).2 ⟨fun e => pr.ne (e ▸ rfl), _, ht, by simp, by simp⟩)
    ((L.joined j l).2 ⟨fun e => qr.ne (e ▸ rfl), _, ht, by simp, by simp⟩)

end Labelled

/-! ### The two graphs -/

theorem twoEdges_adj (i j : Fin 4) : twoEdges.Adj i j ↔ (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 ∨ i = 2 ∧ j = 3 ∨ i = 3 ∧ j = 2) := by
  simp only [twoEdges, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
  revert i j; decide

theorem path4_adj (i j : Fin 4) : path4.Adj i j ↔
    (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 ∨ i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1 ∨ i = 2 ∧ j = 3 ∨ i = 3 ∧ j = 2) := by
  simp only [path4, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
  revert i j; decide

theorem outer_twoEdges : Outer twoEdges := by constructor <;> rw [twoEdges_adj] <;> decide
theorem outer_path4 : Outer path4 := by constructor <;> rw [path4_adj] <;> decide

theorem degrees_twoEdges (i : Fin 4) : ({j | twoEdges.Adj i j} : Finset (Fin 4)).card = 1 := by
  simp only [twoEdges_adj]; revert i; decide +kernel

theorem degrees_path4 : ∑ i, ({j | path4.Adj i j} : Finset (Fin 4)).card = 6 := by
  simp only [path4_adj]; decide +kernel

theorem path4_no_triangle (i j l : Fin 4) : path4.Adj i j → path4.Adj i l → path4.Adj j l → False := by
  simp only [path4_adj]; revert i j l; decide

end TwoMoreLines
