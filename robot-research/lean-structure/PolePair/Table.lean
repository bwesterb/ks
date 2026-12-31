import PolePair.Extend

/-!
# The list of forms (math-model 056u, sections 1 and 2), without vectors

For any extra pair with places (`Poled`):

* `Poled.split`: every base contains `p 0`, or contains `p 1`, or is a side in `H₁` or in `H₂`, or has a ray in the third plane, or is an
  interior triple, and exactly one of these holds;  `Poled.free_split`: the bases untouched by a pole.
* `Poled.lonely`: an unpaired normal is in sides only.

For a form: `Form.count`: four interior triples, `12 ≤ n ≤ 16`, `N = 14 + n + (number of unpaired normals)`, `26 ≤ N ≤ 32`.
-/

open Classical
open SixResidual (times pos)
open TwoThreefold

namespace PolePair

open Place

variable {V : Type} [Fintype V] {G : SimpleGraph V} {place : V → Place} {p : Fin 2 → V} {l : Fin 3 → V → ℝ}

/-- The interior triples. -/
noncomputable def inner3 (G : SimpleGraph V) (place : V → Place) : Finset (Finset V) := {t ∈ bases G | ∀ v ∈ t, ∃ q, place v = inner q}

/-- The bases with a ray of the third plane. -/
noncomputable def third3 (G : SimpleGraph V) (place : V → Place) : Finset (Finset V) := {t ∈ bases G | ∃ v ∈ t, ∃ s, place v = plane 2 s}

namespace Poled
variable (P : Poled G place p l)
include P

lemma sq : NoSquare G := P.square

lemma axis_place (i : Fin 2) : place (p i) = axis i.castSucc := (P.axis_iff i _).2 rfl

lemma inj {i j : Fin 2} (h : p i = p j) : i = j := by
  have := P.axis_place i; rw [h, P.axis_place j] at this; injection this with h; exact (Fin.castSucc_injective _ h).symm

lemma poles : G.Adj (p 0) (p 1) := (P.axis_adj 0 _).2 (Or.inl ⟨1, by decide, rfl⟩)

lemma poles' {i j : Fin 2} (h : i ≠ j) : G.Adj (p i) (p j) := (P.axis_adj i _).2 (Or.inl ⟨j, h.symm, rfl⟩)

lemma of_plane {v : V} {i : Fin 2} {s : Bool} (h : place v = plane i.castSucc s) : G.Adj (p i) v := (P.axis_adj i v).2 (Or.inr ⟨s, h⟩)

/-- The two poles have no common neighbour. -/
lemma apart (v : V) : ¬(G.Adj (p 0) v ∧ G.Adj (p 1) v) := by
  rintro ⟨h0, h1⟩
  rcases (P.axis_adj 0 v).1 h0 with ⟨j, hj, rfl⟩ | ⟨s, hs⟩
  · obtain rfl : j = 1 := by omega
    exact h1.ne rfl
  · rcases (P.axis_adj 1 v).1 h1 with ⟨j, hj, rfl⟩ | ⟨s', hs'⟩
    · rw [P.axis_place] at hs; cases hs
    · rw [hs] at hs'; injection hs' with h; exact absurd h (by decide)

/-- No base contains both poles. -/
lemma not_both {t : Finset V} (ht : t ∈ bases G) {i j : Fin 2} (hi : p i ∈ t) (hj : p j ∈ t) : i = j := by
  by_contra hij
  obtain ⟨v, hv, v1, v2⟩ := third ht (p i) (p j)
  have a := (mem_bases.1 ht).1 _ hi v hv v1.symm
  have b := (mem_bases.1 ht).1 _ hj v hv v2.symm
  have : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [P.apart v ⟨a, b⟩, P.apart v ⟨b, a⟩]

/-- The two mates of a pole are rays of its plane. -/
lemma mate {t : Finset V} (ht : t ∈ bases G) {i : Fin 2} (hi : p i ∈ t) {v : V} (hv : v ∈ t) (h : v ≠ p i) :
    ∃ s, place v = plane i.castSucc s := by
  rcases (P.axis_adj i v).1 ((mem_bases.1 ht).1 _ hi v hv h.symm) with ⟨j, hj, rfl⟩ | h
  · exact absurd (P.not_both ht hv hi) hj
  · exact h

/-- The rays of a base in coordinate planes lie in the same one. -/
lemma same_plane {t : Finset V} (ht : t ∈ bases G) {v w : V} {i j : Fin 3} {s s' : Bool} (hv : v ∈ t) (hw : w ∈ t)
    (h1 : place v = plane i s) (h2 : place w = plane j s') : i = j := by
  by_cases h : v = w
  · subst h; rw [h1] at h2; injection h2
  · exact (P.plane_adj v w i j s s' ((mem_bases.1 ht).1 v hv w hw h) h1 h2).1

/-- **Every base is of exactly one kind.** -/
theorem split : ∑ i, mul G (p i) + ∑ i, (side G place p i).card + (third3 G place).card + (inner3 G place).card = (bases G).card := by
  unfold mul times side third3 inner3
  simp only [Finset.card_filter, Fin.sum_univ_two]
  rw [Finset.card_eq_sum_ones (bases G)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ax : ∀ {v : V} {i : Fin 2}, v ∈ t → place v = axis i.castSucc → p i ∈ t := fun hv h => (P.axis_iff _ _).1 h ▸ hv
  by_cases h : ∃ i, p i ∈ t
  · obtain ⟨i, hi⟩ := h
    have a1 : ∀ j, (∀ k, p k ∉ t) ∧ (∃ v ∈ t, ∃ s, place v = plane (Fin.castSucc j) s) ↔ False := fun j => iff_of_false (fun h => h.1 i hi) id
    have a2 : (∃ v ∈ t, ∃ s, place v = plane 2 s) ↔ False := iff_of_false (by
      rintro ⟨v, hv, s, hs⟩
      obtain ⟨s', hs'⟩ := P.mate ht hi hv (by rintro rfl; rw [P.axis_place] at hs; cases hs)
      rw [hs] at hs'; injection hs' with h; have := congrArg Fin.val h; simp at this; omega) id
    have a3 : (∀ v ∈ t, ∃ q, place v = Place.inner q) ↔ False := iff_of_false (fun h => by
      obtain ⟨q, hq⟩ := h _ hi; rw [P.axis_place] at hq; cases hq) id
    simp only [a1, a2, a3, if_false]
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · rw [if_pos hi, if_neg fun h => absurd (P.not_both ht hi h) (by decide)]; rfl
    · rw [if_pos hi, if_neg fun h => absurd (P.not_both ht hi h) (by decide)]; rfl
  have h' : ∀ k, p k ∉ t := fun k hk => h ⟨k, hk⟩
  rw [if_neg (h' 0), if_neg (h' 1)]
  simp only [h', not_false_eq_true, implies_true, true_and]
  by_cases hin : ∀ v ∈ t, ∃ q, place v = Place.inner q
  · have no : ∀ i, (∃ v ∈ t, ∃ s, place v = plane i s) ↔ False := fun i => iff_of_false (by
      rintro ⟨v, hv, s, hs⟩; obtain ⟨q, hq⟩ := hin v hv; rw [hs] at hq; cases hq) id
    simp only [no, if_false, if_pos hin]; rfl
  · rw [if_neg hin]
    push Not at hin
    obtain ⟨u, hu, hn⟩ := hin
    rcases hp : place u with j | ⟨j, s⟩ | q
    · exfalso
      induction j using Fin.lastCases with
      | last => exact P.no_axis u hp
      | cast j => exact h' j (ax hu hp)
    · have e : ∀ i, (∃ v ∈ t, ∃ s, place v = plane i s) ↔ i = j := fun i =>
        ⟨fun ⟨v, hv, s', hs'⟩ => P.same_plane ht hv hu hs' hp, by rintro rfl; exact ⟨u, hu, s, hp⟩⟩
      simp only [e]
      revert j; intro j _ _; fin_cases j <;> rfl
    · exact absurd hp (hn q)

/-- **The bases untouched by a pole**: all without poles that are no side at this pole. -/
theorem free_split (i : Fin 2) : (free G (p i)).card + ∑ j, mul G (p j) + (side G place p i).card = (bases G).card := by
  unfold free mul times side
  simp only [Finset.card_filter, Fin.sum_univ_two]
  rw [Finset.card_eq_sum_ones (bases G)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  by_cases h : ∃ j, p j ∈ t
  · obtain ⟨j, hj⟩ := h
    have a1 : ¬∀ v ∈ t, ¬G.Adj (p i) v := fun h => by
      by_cases hij : i = j
      · subst hij
        obtain ⟨y, hy, h3⟩ := (mem_touched.1 (touched_of_mem ht hj)).2
        exact h y hy h3
      · exact h _ hj (P.poles' hij)
    have a2 : ¬((∀ k, p k ∉ t) ∧ ∃ v ∈ t, ∃ s, place v = plane i.castSucc s) := fun h => h.1 j hj
    rw [if_neg a1, if_neg a2]
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · rw [if_pos hj, if_neg fun h => absurd (P.not_both ht hj h) (by decide)]; rfl
    · rw [if_pos hj, if_neg fun h => absurd (P.not_both ht hj h) (by decide)]; rfl
  have h' : ∀ k, p k ∉ t := fun k hk => h ⟨k, hk⟩
  rw [if_neg (h' 0), if_neg (h' 1)]
  by_cases hf : ∀ v ∈ t, ¬G.Adj (p i) v
  · have a2 : ¬((∀ k, p k ∉ t) ∧ ∃ v ∈ t, ∃ s, place v = plane i.castSucc s) := by
      rintro ⟨-, v, hv, s, hs⟩; exact hf v hv (P.of_plane hs)
    rw [if_pos hf, if_neg a2]; rfl
  · suffices a2 : (∀ k, p k ∉ t) ∧ ∃ v ∈ t, ∃ s, place v = plane i.castSucc s by rw [if_neg hf, if_pos a2]; rfl
    push Not at hf
    obtain ⟨v, hv, a⟩ := hf
    refine ⟨h', v, hv, ?_⟩
    rcases (P.axis_adj i v).1 a with ⟨j, -, rfl⟩ | h
    exacts [absurd hv (h' j), h]

/-- A side has one normal. -/
lemma one_normal {t : Finset V} {i : Fin 2} (ht : t ∈ side G place p i) {v w : V} {s s' : Bool} (hv : v ∈ t) (hw : w ∈ t)
    (h1 : place v = plane i.castSucc s) (h2 : place w = plane i.castSucc s') : v = w := by
  by_contra hvw
  obtain ⟨tb, hax, -⟩ := Finset.mem_filter.1 ht
  exact hax i (close P.sq tb hv hw hvw (P.of_plane h1) (P.of_plane h2))

/-- **An unpaired normal is in sides only.** -/
theorem lonely {i : Fin 2} {h : V} (hu : Unpaired G place i.castSucc h) {t : Finset V} (ht : t ∈ bases G) (hh : h ∈ t) :
    t ∈ side G place p i := by
  obtain ⟨⟨s, hs⟩, hn⟩ := hu
  refine Finset.mem_filter.2 ⟨ht, fun j hj => ?_, h, hh, s, hs⟩
  have hhj : h ≠ p j := by rintro rfl; rw [P.axis_place] at hs; cases hs
  obtain ⟨s', hs'⟩ := P.mate ht hj hh hhj
  obtain ⟨w, hw, w1, w2⟩ := third ht (p j) h
  obtain ⟨s'', hw'⟩ := P.mate ht hj hw w1
  rw [hs] at hs'; injection hs' with e
  exact hn w s'' ((mem_bases.1 ht).1 h hh w hw w2.symm) (e ▸ hw')

/-- An unpaired normal is private, if there is one side at its axis. -/
lemma lonely_mul {i : Fin 2} (h1 : (side G place p i).card = 1) {h : V} (hu : Unpaired G place i.castSucc h) (hm : 1 ≤ mul G h) :
    mul G h = 1 := by
  refine le_antisymm ?_ hm
  rw [← h1]
  exact Finset.card_le_card fun t ht => P.lonely hu (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2

/-- With one more vertex in place of the missing axis, all conditions of `Placed` hold, if the third plane is empty. -/
theorem placed (n3 : ∀ v s, place v ≠ plane 2 s) : ∃ G' : SimpleGraph (Option V), Ext G p G' ∧
    Placed G' (fun o => o.elim (axis 2) place) ![some (p 0), some (p 1), none] (fun i o => o.elim 0 (l i)) := by
  let G' : SimpleGraph (Option V) := {
    Adj := fun a b => match a, b with
      | some v, some w => G.Adj v w
      | none, some v => ∃ i, v = p i
      | some v, none => ∃ i, v = p i
      | none, none => False
    symm := ⟨fun a b h => by rcases a with _ | a <;> rcases b with _ | b; exacts [h, h, h, SimpleGraph.Adj.symm h]⟩
    loopless := ⟨fun a h => by rcases a with _ | a; exacts [h, G.loopless.irrefl _ h]⟩ }
  have a00 : ∀ v w, G'.Adj (some v) (some w) ↔ G.Adj v w := fun _ _ => Iff.rfl
  have a01 : ∀ v, G'.Adj none (some v) ↔ ∃ i, v = p i := fun _ => Iff.rfl
  have a10 : ∀ v, G'.Adj (some v) none ↔ ∃ i, v = p i := fun _ => Iff.rfl
  have a11 : ¬G'.Adj none none := id
  have H : Ext G p G' := ⟨a00, a01, P.poles, P.apart⟩
  refine ⟨G', H, ?_⟩
  have np : ∀ i, place (p i) = axis i.castSucc := P.axis_place
  -- a vertex joined to `none` and with a neighbour `w`
  have two : ∀ {i j : Fin 2} {v : V}, i ≠ j → G.Adj (p i) v → ¬G.Adj (p j) v := fun {i j v} hij h1 h2 => by
    have : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [P.apart v ⟨h1, h2⟩, P.apart v ⟨h2, h1⟩]
  have sqn : ∀ {b c d : V}, b ≠ d → (∃ i, b = p i) → G.Adj b c → G.Adj c d → ¬∃ i, d = p i := by
    rintro _ c _ hbd ⟨i, rfl⟩ h1 h2 ⟨j, rfl⟩
    exact two (fun h => hbd (by rw [h])) h1 h2.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | a) (_ | b) (_ | c) (_ | d) ac bd h1 h2 h3 h4
    all_goals try exact absurd rfl ac
    all_goals try exact absurd rfl bd
    all_goals try exact a11 h1
    all_goals try exact a11 h2
    all_goals try exact a11 h3
    all_goals try exact a11 h4
    · exact sqn (fun e => bd (by rw [e])) h1 h2 h3 h4
    · exact sqn (fun e => ac (by rw [e])) h2 h3 h4 h1
    · exact sqn (fun e => bd (by rw [e])) h3 h4 h1 h2
    · exact sqn (fun e => ac (by rw [e])) h4 h1 h2 h3
    · exact P.square a b c d (fun e => ac (by rw [e])) (fun e => bd (by rw [e])) h1 h2 h3 h4
  · intro i v
    rcases v with _ | v
    · fin_cases i <;> simp
    · fin_cases i
      · simpa using P.axis_iff 0 v
      · simpa using P.axis_iff 1 v
      · simpa using P.no_axis v
  · intro i v
    have e0 := P.axis_adj 0
    have e1 := P.axis_adj 1
    simp only [Fin.exists_fin_two, Fin.exists_fin_succ, Fin.isValue] at e0 e1
    fin_cases i <;> rcases v with _ | v
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, a10]
      exact iff_of_true ⟨0, rfl⟩ (Or.inl ⟨2, by decide, rfl⟩)
    · change G.Adj (p 0) v ↔ _
      rw [e0]
      simp [Fin.exists_fin_succ]
    · change G'.Adj (some (p 1)) none ↔ _
      exact iff_of_true ⟨1, rfl⟩ (Or.inl ⟨2, by decide, rfl⟩)
    · change G.Adj (p 1) v ↔ _
      rw [e1]
      simp [Fin.exists_fin_succ]
    · exact iff_of_false a11 (by
        rintro (⟨j, hj, h⟩ | ⟨s, h⟩)
        · fin_cases j
          exacts [Option.some_ne_none _ h.symm, Option.some_ne_none _ h.symm, hj rfl]
        · cases h)
    · change (∃ i, v = p i) ↔ _
      simp [Fin.exists_fin_succ, n3 v, -Bool.exists_bool]
  · rintro (_ | v) (_ | w) i j s s' h h1 h2
    · cases h1
    · cases h1
    · cases h2
    · exact P.plane_adj v w i j s s' h h1 h2
  · rintro (_ | v) (_ | w) i s q h h1 h2
    · cases h1
    · cases h1
    · cases h2
    · exact P.normal_adj v w i s q h h1 h2
  · rintro (_ | v) (_ | w) q q' h h1 h2
    · cases h1
    · cases h1
    · cases h2
    · exact P.inner_adj v w q q' h h1 h2
  · rintro (_ | v) q h
    · cases h
    · exact P.sum_zero v q h
  · rintro (_ | u) (_ | v) q q' i h h1 h2
    · cases h1
    · cases h1
    · cases h2
    · exact P.edge u v q q' i h h1 h2
  · intro u v u' v' q q' r r' i h h1 h2 h3 h' h1' h2'
    rcases u with _ | u
    · cases h1
    rcases v with _ | v
    · cases h2
    rcases u' with _ | u'
    · cases h1'
    rcases v' with _ | v'
    · cases h2'
    exact P.order u v u' v' q q' r r' i h h1 h2 h3 h' h1' h2'
  · intro h u v i s q q' h1 h2 h3
    rcases h with _ | h
    · cases h1
    rcases u with _ | u
    · cases h2
    rcases v with _ | v
    · cases h3
    exact P.same h u v i s q q' h1 h2 h3
  · intro h h' u v i s s' q q' h1 h2 h3 h4
    rcases h with _ | h
    · cases h1
    rcases h' with _ | h'
    · cases h2
    rcases u with _ | u
    · cases h3
    rcases v with _ | v
    · cases h4
    exact P.opposite h h' u v i s s' q q' h1 h2 h3 h4

end Poled
end PolePair
