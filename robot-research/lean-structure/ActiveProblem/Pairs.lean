import ActiveProblem.Main

/-!
# The theorem of 056ba: extra pairs

* `all_pairs`: all right angles = extra pairs + three for each base.
* `codes_eq`: the codes of the ordinary rays, read from the table of the shape.
* `extra_pairs`: at least 27 extra pairs on 29 rays, at least 29 on 30 rays.  The searches used are those of 056bb and 056bc: the four records that the degree table
  leaves have all ordinary rays in one component.  So the search `active_five` of 056ba section 4 and the double-star argument of section 3 are not needed.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate HeightSupports
open TwoHighStars (AtMostOne)

set_option linter.unusedSectionVars false

namespace ActiveProblem

variable {V : Type} [Fintype V] {x : V → E} {o : V}

local notation "𝔾" => orthGraph x

/-- **All perpendicular pairs = extra pairs + 3 T.** -/
theorem all_pairs (h : IsKS x) : (𝔾).edgeFinset.card = extraPairs x + 3 * (bases 𝔾).card := by
  have a := Finset.card_filter_add_card_filter_not (s := (𝔾).edgeFinset) fun e => ∀ t ∈ bases 𝔾, ¬∀ v ∈ e, v ∈ t
  have b : (𝔾).edgeFinset.filter (fun e => ¬∀ t ∈ bases 𝔾, ¬∀ v ∈ e, v ∈ t) = (bases 𝔾).biUnion fun t => t.offDiag.image (fun p => s(p.1, p.2)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
      push Not
      constructor
      · rintro ⟨h1, t, ht, h2⟩
        exact ⟨t, ht, u, v, ⟨h2 u (by simp), h2 v (by simp), h1.ne⟩, rfl⟩
      · rintro ⟨t, ht, p, q, ⟨h1, h2, n⟩, e⟩
        have o := (mem_bases.1 ht).1 p h1 q h2 n
        rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨o, t, ht, by simp [h1, h2]⟩
        · exact ⟨o.symm, t, ht, by simp [h1, h2]⟩
  have c : ((bases 𝔾).biUnion fun t => t.offDiag.image (fun p => s(p.1, p.2))).card = 3 * (bases 𝔾).card := by
    have q : ∀ t ∈ bases 𝔾, (t.offDiag.image (fun p => s(p.1, p.2))).card = 3 := fun t ht => by
      have := Sym2.card_image_offDiag t
      rw [(mem_bases.1 ht).2] at this
      exact this
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl q, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro s hs t ht n
      have hs : s ∈ bases 𝔾 := hs
      have ht : t ∈ bases 𝔾 := ht
      refine Finset.disjoint_left.2 ?_
      rintro e h1 h2
      simp only [Finset.mem_image, Finset.mem_offDiag, Prod.exists] at h1 h2
      obtain ⟨p, q, ⟨p1, q1, n1⟩, rfl⟩ := h1
      obtain ⟨p', q', ⟨p2, q2, n2⟩, e⟩ := h2
      refine n (base_eq (noSquare h) hs ht n1 p1 q1 ?_ ?_) <;> rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  unfold extraPairs
  rw [b, c] at a
  exact a.symm

/-! ### Codes -/

/-- The code of a label. -/
def tableCode {m : ℕ} (T : Fin 9 → Fin 3 → Fin m) (a : Fin m) : Multiset ℕ :=
  (Finset.univ.filter fun i : Fin 9 => ∃ j, T i j = a).val.map fun i => (Finset.univ.filter fun j => T i j ≠ a ∧ cnt T (T i j) = 2).card

/-- The codes of a table. -/
def tableCodes {m : ℕ} (T : Fin 9 → Fin 3 → Fin m) : Multiset (Multiset ℕ) := (Finset.univ.filter fun a => cnt T a = 2).val.map (tableCode T)

section
variable {m : ℕ} {T : Fin 9 → Fin 3 → Fin m} {ι : Fin m → V} (S : Setting x o) (N : Names x o (triples T) ι)
include S N

lemma row_card (i : Fin 9) : Function.Injective (T i) := by
  have h : (Finset.univ.image (T i)).card = 3 := N.triple_card S (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  have := Finset.card_image_iff.1 (h.trans (by rfl : 3 = (Finset.univ : Finset (Fin 3)).card))
  exact fun a b e => this (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) e

lemma code_eq (a : Fin m) : code x o (ι a) = tableCode T a := by
  have e : (away 𝔾 o).filter (fun t => ι a ∈ t) = (Finset.univ.filter fun i : Fin 9 => ∃ j, T i j = a).image fun i => (Finset.univ.image (T i)).image ι := by
    ext t
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨s, hs, rfl⟩ := (N.bases t).1 h1
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (N.mem_image.1 h2)
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hj⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hi).2
      exact ⟨N.base (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩), N.mem_image.2 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)⟩
  unfold code tableCode
  rw [e, Finset.image_val_of_injOn (fun i _ j _ e => row_inj S N (Finset.image_injective N.inj e)), Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  symm
  refine Finset.card_bij (fun j _ => ι (T i j)) (fun j hj => ?_) (fun j _ k _ e => row_card S N i (N.inj e)) fun u hu => ?_
  · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hj).2
    exact Finset.mem_filter.2 ⟨N.mem_image.2 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩), N.inj.ne h1, (ordinary_iff S N _).2 h2⟩
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => h2 (congrArg ι e), (ordinary_iff S N _).1 h3⟩, rfl⟩

/-- **The codes of the system are those of the table.** -/
theorem codes_eq : (ordinary x o).val.map (code x o) = tableCodes T := by
  have e : ordinary x o = (Finset.univ.filter fun a => cnt T a = 2).image ι := by
    ext v
    rw [Finset.mem_image]
    constructor
    · intro h
      obtain ⟨a, rfl⟩ := N.name (v := v) (by rw [mem_ordinary.1 h]; omega)
      exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, (ordinary_iff S N a).1 h⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact (ordinary_iff S N a).2 (Finset.mem_filter.1 ha).2
  rw [e, Finset.image_val_of_injOn fun i _ j _ e => N.inj e, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => code_eq S N a

end

set_option maxRecDepth 100000 in
/-- The codes of the shapes in two components are not those of the pentagon and the double star. -/
lemma split_five_codes : (splitFive.all fun T => decide (tableCodes T ≠ {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}} ∧
    tableCodes T ≠ {{2, 0}, {2, 0}, {2, 0}, {2, 0}, {2, 2}})) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The same for the path and the fork. -/
lemma split_four_codes : (splitFour.all fun T => decide (tableCodes T ≠ {{1, 0}, {1, 0}, {1, 1}, {1, 1}} ∧
    tableCodes T ≠ {{1, 0}, {2, 0}, {2, 0}, {2, 1}})) = true := by decide +kernel

/-- **The theorem of 056ba**: a ray-critical uncolourable family with exactly twelve bases and a threefold ray all of whose neighbours are private has at least 27
extra pairs (63 right angles) on 29 rays, and at least 29 (65 right angles) on 30 rays. -/
theorem extra_pairs (A : AtMostOne) (D : DegreeRecords) (H₅ : ConnectedSearch) (H₄ : ConnectedSearchFour) (h : Twelve x) (h3 : mul 𝔾 o = 3)
    (hp : ∀ y, (𝔾).Adj o y → mul 𝔾 y = 1) :
    (Fintype.card V = 29 → 27 ≤ extraPairs x ∧ 63 ≤ (𝔾).edgeFinset.card) ∧ (Fintype.card V = 30 → 29 ≤ extraPairs x ∧ 65 ≤ (𝔾).edgeFinset.card) := by
  have al := all_pairs h.ks
  rw [h.twelve] at al
  constructor
  · intro n
    have lo := low A h n.ge h3
    have S := Setting.of_private h.ks h.twelve h3 lo hp
    have c := ordinary_private h.twelve h3 lo hp
    have key : 27 ≤ extraPairs x := by
      by_contra hE
      have r := (D x o h h3 (fun v hv => by rcases lo v hv with h | h <;> omega) hp).1 n (by omega)
      obtain ⟨T, hT, ι, N⟩ := names_five S (by omega)
      obtain ⟨F, -, hF⟩ := N.form S
      rcases List.mem_append.1 hT with q | q
      · exact H₅ T q _ F (by rw [N.card_slots S]; exact load_two_or_three h h3 lo hp) hF
      · have := of_decide_eq_true (List.all_eq_true.1 split_five_codes T q)
        rw [codes_eq S N] at r
        exact r.elim this.1 this.2
    exact ⟨key, by omega⟩
  · intro n
    have lo := low A h (by omega) h3
    have S := Setting.of_private h.ks h.twelve h3 lo hp
    have c := ordinary_private h.twelve h3 lo hp
    have key : 29 ≤ extraPairs x := by
      by_contra hE
      have r := (D x o h h3 (fun v hv => by rcases lo v hv with h | h <;> omega) hp).2 n (by omega)
      obtain ⟨T, hT, ι, N⟩ := names_four S (by omega)
      obtain ⟨F, -, hF⟩ := N.form S
      rcases List.mem_append.1 hT with q | q
      · exact H₄ T q _ F (by rw [N.card_slots S]; exact load_two_or_three h h3 lo hp) hF
      · have := of_decide_eq_true (List.all_eq_true.1 split_four_codes T q)
        rw [codes_eq S N] at r
        exact r.elim this.1 this.2
    exact ⟨key, by omega⟩

end ActiveProblem
