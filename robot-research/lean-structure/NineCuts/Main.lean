import NineCuts.Uses
import NineCuts.Trees

/-!
# Nine bases that force a zero, and composing pair obstructions: main theorems (math-model 027h, 027i)

No hypothesis is left; the arc table of 027h and the table of 027i are evaluated by the kernel.
Further main theorems, stated where they are proved: `six_bases` (`Six.lean`), `budget`, `two_sum`, `three_sum` (`Budget.lean`),
`TreeSuffices.add`, `six_tree` (`Add.lean`), `tree_table`, `thirteen`, `six_optimal` (`Trees.lean`).
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open EightMargin (ForcesPole)
open SevenApart (Uncolourable)
open TwoTerminals (absCos Extends)

namespace NineCuts

section nine
variable {V : Type} {x : V → E} {v : E} {F : Finset (Finset V)} (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hf : ForcesPole x v F)
  (h9 : F.card = 9)
include hx hv hF hf h9

/-- **027h, assertion 1.**  Nine bases force the direction `v` to 0.  Split them into two nonempty parts `C`, `D`: there are two crossing edges with four
different ends. -/
theorem two_crossing_edges [DecidableEq V] {C D : Finset (Finset V)} (hCD : C ∪ D = F) (hd : Disjoint C D) (nC : C.Nonempty) (nD : D.Nonempty) :
    ∃ a b a' b', Crossing x v C D a b ∧ Crossing x v C D a' b' ∧ a ≠ a' ∧ a ≠ b' ∧ b ≠ a' ∧ b ≠ b' := by
  subst hCD
  rw [Finset.card_union_of_disjoint hd] at h9
  exact crossing_edges level_nine hx hv (fun t ht => hF t (Finset.mem_union_left _ ht)) (fun t ht => hF t (Finset.mem_union_right _ ht)) nC nD h9.le hf
    fun t ht => Finset.mem_union.1 ht

/-- **027h, assertion 2.**  The graph on the nine bases is connected, and stays connected without any one of them. -/
theorem connected_after_deletion : (contextGraph x v F).Connected ∧ ∀ A : {t // t ∈ F}, ((contextGraph x v F).induce {t | t ≠ A}).Connected :=
  ⟨connected_all level_nine hx hv hF hf (by omega) h9.le, fun A => connected_without level_nine hx hv hF hf (by omega) h9.le A⟩

/-- **027h, assertion 3.**  `A` is one of the nine bases.  For every active ray `a` of `A` let `H a` be a list of other bases over which `v` and `a` cannot
both be 1.  Together the lists are the eight other bases; `A` has two or three active rays; the lengths add up to at least 10 for two and to at least
11 for three.  So at least 2 or 3 uses are repeats. -/
theorem ten_or_eleven_uses [DecidableEq V] {A : Finset V} (hA : A ∈ F) (H : V → Finset (Finset V)) (h1 : ∀ a ∈ activeRays x v A, H a ⊆ F.erase A)
    (h2 : ∀ a ∈ activeRays x v A, ¬Both x v (x a) (H a)) :
    (activeRays x v A).biUnion H = F.erase A ∧ (F.erase A).card = 8 ∧
      ((activeRays x v A).card = 2 ∧ 10 ≤ ∑ a ∈ activeRays x v A, (H a).card ∨
        (activeRays x v A).card = 3 ∧ 11 ≤ ∑ a ∈ activeRays x v A, (H a).card) := by
  have h := uses hx hv hF hf h9.le hA H h1 h2
  exact ⟨h.2.1, by rw [Finset.card_erase_of_mem hA, h9], h.2.2⟩

/-- The nine bases miss the line of `v`. -/
theorem nine_miss {t : Finset V} (ht : t ∈ F) {a : V} (ha : a ∈ t) (r : ℝ) : x a ≠ r • v := misses hx hv hF hf h9.le ht ha r

end nine

section
variable {V : Type} {x : V → E} {F : Finset (Finset V)}

open Classical in
/-- **Where nine such bases come from**: in an uncolourable list the bases that miss the ray `a` force it to 0.  For a ray in `T - 9` of the `T` bases these are
nine. -/
theorem forced_of_uncolourable (hU : Uncolourable x F) (a : V) : ForcesPole x (x a) {t ∈ F | a ∉ t} := by
  intro c c1 c2
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, h⟩ := hU ({a} ∪ c) (noRight_union (by rintro p rfl q rfl hne; exact absurd rfl hne) c1 (by rintro q rfl y hy; exact hcon y hy))
  by_cases h1 : a ∈ t
  · exact h a h1 (Or.inl rfl)
  · obtain ⟨y, h2, h3⟩ := c2 t (Finset.mem_filter.2 ⟨ht, h1⟩); exact h y h2 (Or.inr h3)

open Classical in
/-- **Uncolourable lists.**  For a ray `a` in all but nine of the bases the nine others form a graph that stays connected without any one of them. -/
theorem uncolourable_connected (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) {a : V} (h9 : {t ∈ F | a ∈ t}.card + 9 = F.card)
    (A : {t // t ∈ F.filter fun t => a ∉ t}) : ((contextGraph x (x a) {t ∈ F | a ∉ t}).induce {t | t ≠ A}).Connected :=
  (connected_after_deletion hx (hx.ne_zero a) (fun t ht => hF t (Finset.mem_filter.1 ht).1) (forced_of_uncolourable hU a) (by
    have := Finset.card_filter_add_card_filter_not (s := F) (fun t => a ∈ t); omega)).2 A

/-- **Pairs in an uncolourable list**: two rays missed together by at most six bases have `|cos| < 7/8`. -/
theorem uncolourable_six [DecidableEq V] (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) {a b : V} (h : {t ∈ F | a ∉ t ∧ b ∉ t}.card ≤ 6) :
    absCos (x a) (x b) < 7 / 8 := by
  by_contra hcon
  obtain ⟨c, c1, ha, hb, c2⟩ := six_bases hx (F := {t ∈ F | a ∉ t ∧ b ∉ t}) (fun t ht => hF t (Finset.mem_filter.1 ht).1) h (not_lt.1 hcon)
  obtain ⟨t, ht, h'⟩ := hU c c1
  by_cases h1 : a ∈ t
  · exact h' a h1 ha
  by_cases h2 : b ∈ t
  · exact h' b h2 hb
  obtain ⟨y, y1, y2⟩ := c2 t (Finset.mem_filter.2 ⟨ht, h1, h2⟩)
  exact h' y y1 y2

end

/-- **027i: the first failure at 45 degrees.**  For any two lines at 45 degrees some six bases exclude that both are 1, and no five do. -/
theorem first_at_45 (a b : Line) (h : absCos (vec a) (vec b) = 1 / √2) :
    (∃ F : Finset (Finset Line), F.card = 6 ∧ Obstructs F a b) ∧ ∀ F : Finset (Finset Line), Obstructs F a b → 6 ≤ F.card := by
  have hab : a ≠ b := by
    rintro rfl
    unfold TwoTerminals.absCos at h
    rw [cosSq_self (vec_ne a), Real.sqrt_one, eq_div_iff (by positivity), one_mul] at h
    exact absurd h (ne_of_gt (Real.lt_sqrt_of_sq_lt (by norm_num)))
  have low : ∀ F : Finset (Finset Line), Obstructs F a b → 6 ≤ F.card := fun F o => by
    by_contra h5
    exact o.2 (TwoTerminals.five_bases_sqrt_two isRays_vec o.1 (by omega) hab h.ge)
  obtain ⟨F, hF, o⟩ := six_at_45.suffices a b h
  exact ⟨⟨F, le_antisymm hF (low F o), o⟩, low⟩

/-- **027i: six bases at every overlap up to `2 (1 + √2) / (3 √5)`.** -/
theorem six_suffice {q : ℝ} (q0 : 0 ≤ q) (hq : q ≤ p6) : Suffices 6 q := (six_tree q0 hq).suffices

/-- **027i: a zero from thirteen bases**: every line is forced to 0 by some list of at least nine and at most thirteen bases. -/
theorem zero_from_thirteen (a : Line) : ∃ F : Finset (Finset Line), 9 ≤ F.card ∧ F.card ≤ 13 ∧ (∀ t ∈ F, IsBase vec t) ∧ ForcesPole vec (vec a) F := by
  obtain ⟨F, hF, o⟩ := (thirteen a).1.sound
  have hf : ForcesPole vec (vec a) F := by
    by_contra h
    exact o.2 ((both_iff isRays_vec a a).1 ((both_self (vec_ne a)).2 h))
  exact ⟨F, nine_le isRays_vec (vec_ne a) o.1 hf, hF, o.1, hf⟩

end NineCuts
