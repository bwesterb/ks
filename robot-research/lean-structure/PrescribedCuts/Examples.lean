import PrescribedCuts.Main
import QuadrantSwitches.Examples

/-!
# Controls

* `pair_met`: 33 whole-number rays, a Kochen-Specker system with 17 bases, meet all hypotheses of section 5 (`X = (2,-1,0)`, `h = (0,0,1)`, `k(X) + k(h) = 13 = T − 4`).  `t = 14` untouched bases, ten of them
  with a neighbour of `h`: this is also **an instance of section 4 with exactly four bases left**.
* `free_met`: 36 rays for which `(1,0,0)` cannot be zero, `t = 5`, and `(1,-1,2)` has no horizontal neighbour and lies in one untouched basis: section 4 for a free ray.
* `deleted_met`: 35 rays, `t = 6`: deleting two untouched bases forces an active ray to one, and colourings are left: the hypotheses of section 3.
* `short_list`: 16 bases on 39 rays, no colouring with `X = (0,0,1)` zero, `h = (0,1,0)`, no basis **of the list** contains both, but `k(X) + k(h) = T − 3`.  So in section 5 "no common basis" is not enough
  for a short list; what is used is that no ray is perpendicular to both.
* `one_on_axis`: a one requested on the line of `p` (`h1` missing in `penalties`): `K = −4`.
* `no_hypothesis`: twelve rays without the hypothesis "no assignment": a free ray in all five untouched bases, `K = 1`.
-/

open scoped InnerProductSpace
open TriangleRules BowTies QuadrantSwitches TypeCosts
open QuadrantSwitches.Examples (Z3 pt sys ob sys_orth raysOK isRays sets good full mem_all free_eq mult_eq)

namespace PrescribedCuts.Examples

section generic
variable {n : ℕ} (L : List Z3) (T : List (Fin n × Fin n × Fin n))

/-- No choice of a ray in every base, none of them in `Z`, pairwise not orthogonal, extends `one`. -/
def miss (Z : List (Fin n)) : List (Fin n × Fin n × Fin n) → List (Fin n) → Bool
  | [], _ => false
  | (a, b, d) :: ts, one =>
    (Z.contains a || (one.any (fun i => i != a && ob L i a) || miss Z ts (a :: one))) &&
    ((Z.contains b || (one.any (fun i => i != b && ob L i b) || miss Z ts (b :: one))) &&
    (Z.contains d || (one.any (fun i => i != d && ob L i d) || miss Z ts (d :: one))))

theorem miss_sound {Z : List (Fin n)} {c : Set (Fin n)} (hv : ∀ v ∈ Z, v ∉ c)
    (hc : ∀ i ∈ c, ∀ j ∈ c, i ≠ j → ⟪sys L i, sys L j⟫_ℝ ≠ 0) (ts : List (Fin n × Fin n × Fin n)) :
    ∀ one : List (Fin n), miss L Z ts one = true → (∀ i ∈ one, i ∈ c) → ∃ t ∈ sets ts, ∀ u ∈ t, u ∉ c := by
  induction ts with
  | nil => intro one h; simp [miss] at h
  | cons t ts ih =>
    obtain ⟨a, b, d⟩ := t
    intro one h h1
    have up : (∃ t ∈ sets ts, ∀ u ∈ t, u ∉ c) → ∃ t ∈ sets ((a, b, d) :: ts), ∀ u ∈ t, u ∉ c := by
      rintro ⟨t, ht, k⟩
      refine ⟨t, ?_, k⟩
      unfold sets at ht ⊢
      rw [List.mem_toFinset] at ht ⊢
      exact List.mem_cons_of_mem _ ht
    have go : ∀ e, (Z.contains e || (one.any (fun i => i != e && ob L i e) || miss L Z ts (e :: one))) = true → e ∈ c → ∃ t ∈ sets ts, ∀ u ∈ t, u ∉ c := by
      intro e he hec
      rw [Bool.or_eq_true, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem] at he
      rcases he with k | ⟨i, hi, hie⟩ | he
      · exact absurd hec (hv e k)
      · simp only [Bool.and_eq_true, bne_iff_ne, ob, decide_eq_true_eq] at hie
        exact absurd ((sys_orth L).2 hie.2) (hc i (h1 i hi) e hec hie.1)
      · exact ih _ he fun i hi => by
          rcases List.mem_cons.1 hi with rfl | hi
          · exact hec
          · exact h1 i hi
    simp only [miss, Bool.and_eq_true] at h
    by_cases ha : a ∈ c
    · exact up (go a h.1 ha)
    by_cases hb : b ∈ c
    · exact up (go b h.2.1 hb)
    by_cases hd : d ∈ c
    · exact up (go d h.2.2 hd)
    refine ⟨{a, b, d}, by unfold sets; rw [List.mem_toFinset]; exact List.mem_cons_self, fun u hu => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption

theorem bases_of (hg : good L T = true) : Bases (sys L : Fin n → E) (sets T) := by
  intro t h
  obtain ⟨t', hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
  have h := List.all_eq_true.1 hg _ hm
  simp only [Bool.and_eq_true, bne_iff_ne, ob, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ⟨h1, (sys_orth L).2 h4⟩, ⟨h2, (sys_orth L).2 h5⟩, ⟨h3, (sys_orth L).2 h6⟩, rfl⟩

theorem all_eq (hg : good L T = true) (hf : full L T = true) : allBases (sys L : Fin n → E) = sets T := Finset.ext (mem_all L T hg hf)

theorem beside_eq (S : Finset (Finset (Fin n))) (v : Fin n) :
    beside (sys L : Fin n → E) S v = (S.filter fun t => v ∉ t ∧ ∃ u ∈ t, Exchange.Examples.dot (pt L v) (pt L u) = 0).card := by
  unfold beside; congr 1; ext t
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => and_congr_right fun _ => exists_congr fun u => and_congr_right fun _ => sys_orth L

theorem untouched_eq (S : Finset (Finset (Fin n))) (v : Fin n) :
    untouched (sys L : Fin n → E) S (sys L v) = S.filter fun t => ∀ u ∈ t, Exchange.Examples.dot (pt L v) (pt L u) ≠ 0 := by
  ext t; rw [mem_untouched, Finset.mem_filter]
  exact and_congr_right fun _ => forall₂_congr fun u _ => not_congr (sys_orth L)

theorem blocks_of {v : Fin n} (h : miss L [v] T [] = true) : Blocks (sys L : Fin n → E) (sets T) (sys L v) := fun c h1 h2 =>
  miss_sound L (Z := [v]) (fun u hu => by rw [List.mem_singleton.1 hu]; exact fun k => h2 v k 1 (one_smul ℝ _).symm) h1 T [] h fun i hi => absurd hi List.not_mem_nil

theorem active_iff (hx : IsRays (sys L : Fin n → E)) {v u : Fin n} (n1 : u ≠ v) (n2 : Exchange.Examples.dot (pt L v) (pt L u) ≠ 0) : Active (sys L : Fin n → E) (sys L v) u :=
  ⟨(sys_orth L).not.2 n2, hx.not_parallel v u n1.symm⟩

open Classical in
theorem through_zero {W : Type} {S : Finset (Finset W)} {v : W} (h : ∀ t ∈ S, v ∉ t) : through S v = 0 := by
  unfold through; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun t ht => h t ht

/-- For the evaluation: a statement on all members of a finite set as a count. -/
theorem all_of {W : Type} {P : W → Prop} [DecidablePred P] {S : Finset W} (h : (S.filter fun t => ¬P t).card = 0) : ∀ t ∈ S, P t := fun t ht => by
  by_contra n
  exact absurd (Finset.mem_filter.2 ⟨ht, n⟩) (by rw [Finset.card_eq_zero.1 h]; exact Finset.notMem_empty t)

end generic

/-- 33 rays, a Kochen-Specker system with 17 bases; member 0 is (0,0,1), member 26 is (2,-1,0) -/
def LP : List Z3 :=
  [(0, 0, 1), (0, 1, -2), (0, 1, -1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, -1), (0, 2, 1), (1, -2, -1), (1, -2, 0), (1, -2, 1), (1, -1, -2), (1, -1, -1), (1, -1, 0),
   (1, -1, 1), (1, -1, 2), (1, 0, -2), (1, 0, -1), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, -2), (1, 1, -1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (2, -1, 0), (2, 0, -1),
   (2, 0, 1), (2, 1, -2), (2, 1, -1), (2, 1, 0), (2, 1, 1)]

/-- its bases -/
def TP : List (Fin 33 × Fin 33 × Fin 33) :=
  [(0, 3, 18), (2, 4, 18), (2, 12, 32), (0, 13, 23), (12, 15, 23), (0, 9, 31), (3, 20, 27), (8, 19, 22), (3, 17, 19), (1, 7, 18), (10, 17, 24), (11, 14, 23), (4, 14, 30),
   (5, 6, 18), (3, 16, 28), (13, 22, 25), (13, 21, 24)]

/-- the same bases in another order -/
def TP2 : List (Fin 33 × Fin 33 × Fin 33) :=
  [(0, 9, 31), (0, 3, 18), (2, 4, 18), (3, 17, 19), (2, 12, 32), (4, 14, 30), (10, 17, 24), (0, 13, 23), (5, 6, 18), (3, 16, 28), (12, 15, 23), (13, 21, 24), (8, 19, 22),
   (11, 14, 23), (13, 22, 25), (3, 20, 27), (1, 7, 18)]

/-- 36 rays, member 16 is the direction, member 13 the free ray -/
def LF : List Z3 :=
  [(0, 0, 1), (0, 1, -1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, -1), (1, -2, -2), (1, -2, 0), (1, -2, 1), (1, -1, -2), (1, -1, -1), (1, -1, 0), (1, -1, 1), (1, -1, 2),
   (1, 0, -2), (1, 0, -1), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, -1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, -1), (1, 2, 0), (2, -2, -1), (2, -1, -1), (2, -1, 0),
   (2, -1, 1), (2, 0, -1), (2, 0, 1), (2, 1, -1), (2, 1, 0), (2, 1, 1), (2, 2, -1), (2, 2, 1)]

/-- all bases -/
def TF : List (Fin 36 × Fin 36 × Fin 36) :=
  [(0, 2, 16), (0, 11, 20), (4, 5, 16), (2, 15, 17), (11, 19, 22), (10, 17, 23), (0, 24, 27), (1, 3, 16), (9, 12, 20), (3, 19, 28), (8, 15, 21), (0, 7, 32), (3, 12, 31),
   (2, 18, 29), (1, 21, 26), (10, 13, 20), (1, 10, 33), (2, 14, 30)]

/-- 35 rays, member 15 is (1,0,0), member 9 is (1,-1,-2) -/
def LQ : List Z3 :=
  [(0, 0, 1), (0, 1, -1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, -1), (1, -2, 0), (1, -2, 1), (1, -2, 2), (1, -1, -2), (1, -1, -1), (1, -1, 0), (1, -1, 1), (1, 0, -2),
   (1, 0, -1), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, -1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, -2), (1, 2, -1), (1, 2, 0), (2, -2, -1), (2, -1, -2), (2, -1, 0),
   (2, -1, 1), (2, 0, -1), (2, 0, 1), (2, 1, -1), (2, 1, 0), (2, 1, 2), (2, 2, 1)]

/-- all bases -/
def TQ : List (Fin 35 × Fin 35 × Fin 35) :=
  [(4, 5, 15), (0, 2, 15), (0, 11, 19), (11, 18, 21), (2, 14, 16), (7, 14, 20), (9, 12, 19), (2, 17, 29), (0, 24, 27), (10, 16, 23), (2, 13, 30), (1, 3, 15), (0, 6, 32),
   (22, 25, 33), (3, 18, 28), (8, 26, 34), (3, 12, 31)]

/-- without two untouched ones -/
def TQ2 : List (Fin 35 × Fin 35 × Fin 35) :=
  [(4, 5, 15), (9, 12, 19), (0, 2, 15), (10, 16, 23), (0, 11, 19), (1, 3, 15), (11, 18, 21), (2, 17, 29), (7, 14, 20), (3, 12, 31), (2, 14, 16), (0, 6, 32), (0, 24, 27),
   (3, 18, 28), (2, 13, 30)]

/-- the two -/
def DQ : List (Fin 35 × Fin 35 × Fin 35) :=
  [(8, 26, 34), (22, 25, 33)]

/-- 39 rays -/
def LS : List Z3 :=
  [(0, 0, 1), (0, 1, -2), (0, 1, -1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, -1), (0, 2, 1), (1, -2, -2), (1, -2, 2), (1, -1, -1), (1, -1, 0), (1, -1, 1), (1, 0, -2),
   (1, 0, -1), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, -1), (1, 1, 0), (1, 1, 1), (1, 2, -2), (1, 2, -1), (1, 2, 0), (1, 2, 1), (1, 2, 2), (2, -2, -1), (2, -2, 1),
   (2, -1, -2), (2, -1, -1), (2, -1, 0), (2, -1, 1), (2, -1, 2), (2, 0, -1), (2, 0, 1), (2, 1, -2), (2, 1, 2), (2, 2, -1), (2, 2, 1)]

/-- 16 of their bases; the basis of members 0, 3, 15 is not in the list -/
def TS : List (Fin 39 × Fin 39 × Fin 39) :=
  [(0, 23, 30), (0, 11, 19), (25, 27, 35), (2, 20, 29), (10, 16, 22), (2, 4, 15), (4, 18, 31), (3, 14, 16), (5, 6, 15), (9, 28, 38), (1, 7, 15), (3, 13, 34), (21, 26, 36),
   (3, 17, 33), (8, 32, 37), (12, 14, 24)]

/-! ### Section 5, and section 4 with four bases left -/

set_option maxRecDepth 100000 in
theorem okP : good LP TP = true ∧ full LP TP = true ∧ raysOK LP 33 = true ∧ miss LP [26] TP [] = true ∧ miss LP [0] TP2 [26] = true ∧ sets TP2 = sets TP := by decide +kernel

/-- The 33 rays have no colouring. -/
theorem noneP : NoColours (orthGraph (sys LP : Fin 33 → E)) (allBases (sys LP)) := by
  obtain ⟨g, f, r, m1, m2, e⟩ := okP
  intro c hc
  have h1 : ∀ i ∈ c, ∀ j ∈ c, i ≠ j → ⟪sys LP i, sys LP j⟫_ℝ ≠ 0 := fun i hi j hj n k => hc.indep i hi j hj ⟨n, k⟩
  have k : ∃ t ∈ sets TP, ∀ u ∈ t, u ∉ c := by
    by_cases h : (26 : Fin 33) ∈ c
    · rw [← e]
      refine miss_sound LP (Z := [0]) (fun u hu => ?_) h1 TP2 [26] m2 fun i hi => by rw [List.mem_singleton.1 hi]; exact h
      rw [List.mem_singleton.1 hu]
      exact fun k => h1 _ h _ k (by decide) ((sys_orth LP).2 (by decide))
    · exact miss_sound LP (Z := [26]) (fun u hu => by rw [List.mem_singleton.1 hu]; exact h) h1 TP [] m1 fun i hi => absurd hi List.not_mem_nil
  obtain ⟨t, ht, k⟩ := k
  obtain ⟨u, hu, hc'⟩ := hc.meets t ((mem_all LP TP g f t).2 ht)
  exact k u hu hc'

set_option maxRecDepth 100000 in
/-- **Section 5 can happen**, in a Kochen-Specker system of 33 rays and 17 bases, and with it section 4: `t = 14`, ten untouched bases with a neighbour of `h`, four without. -/
theorem pair_met : IsRays (sys LP : Fin 33 → E) ∧ NoColours (orthGraph (sys LP : Fin 33 → E)) (allBases (sys LP)) ∧ Orth (sys LP : Fin 33 → E) 26 0 ∧
    (∀ t ∈ allBases (sys LP : Fin 33 → E), ¬((26 : Fin 33) ∈ t ∧ (0 : Fin 33) ∈ t)) ∧ (allBases (sys LP : Fin 33 → E)).card = 17 ∧
    beside (sys LP : Fin 33 → E) (allBases (sys LP)) 26 = 3 ∧ beside (sys LP : Fin 33 → E) (allBases (sys LP)) 0 = 10 ∧
    (untouched (sys LP : Fin 33 → E) (allBases (sys LP)) (sys LP (26 : Fin 33))).card = 14 ∧ meeting (sys LP : Fin 33 → E) (allBases (sys LP)) (sys LP (26 : Fin 33)) 0 = 10 := by
  have h := noneP
  obtain ⟨g, f, r, -⟩ := okP
  have hx := isRays LP r
  have o : Orth (sys LP : Fin 33 → E) 26 0 := (sys_orth LP).2 (by decide)
  have e := all_eq LP TP g f
  have nc : ∀ t ∈ allBases (sys LP : Fin 33 → E), ¬((26 : Fin 33) ∈ t ∧ (0 : Fin 33) ∈ t) := by rw [e]; exact all_of (by decide +kernel)
  have b0 : beside (sys LP : Fin 33 → E) (allBases (sys LP)) 0 = 10 := by rw [e, beside_eq]; decide +kernel
  have t0 : through (allBases (sys LP : Fin 33 → E)) 26 = 0 := by
    have q : ∀ t ∈ sets TP, (26 : Fin 33) ∉ t := all_of (by decide +kernel)
    rw [e]; exact through_zero q
  have m := meeting_count hx (allBases_bases _) o (no_common (fun t ht => mem_allBases.2 ht) hx o nc)
  refine ⟨hx, h, o, nc, ?_, ?_, b0, ?_, by omega⟩
  · rw [e]; decide +kernel
  · rw [e, beside_eq]; decide +kernel
  · rw [e, untouched_eq]; decide +kernel

/-! ### Section 4, a free ray -/

set_option maxRecDepth 100000 in
theorem okF : good LF TF = true ∧ full LF TF = true ∧ raysOK LF 36 = true ∧ miss LF [16] TF [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem free_met : IsRays (sys LF : Fin 36 → E) ∧ Blocks (sys LF : Fin 36 → E) (allBases (sys LF)) (sys LF (16 : Fin 36)) ∧ Active (sys LF : Fin 36 → E) (sys LF (16 : Fin 36)) 13 ∧
    (∀ h, Horizontal (sys LF : Fin 36 → E) (sys LF (16 : Fin 36)) h → ¬Orth (sys LF) h 13) ∧ mult (sys LF : Fin 36 → E) (allBases (sys LF)) (sys LF (16 : Fin 36)) 13 = 1 ∧
    (untouched (sys LF : Fin 36 → E) (allBases (sys LF)) (sys LF (16 : Fin 36))).card = 5 := by
  obtain ⟨g, f, r, m⟩ := okF
  have hx := isRays LF r
  have e := all_eq LF TF g f
  refine ⟨hx, e ▸ blocks_of LF TF m, active_iff LF hx (by decide) (by decide), fun h h1 h2 => ?_, ?_, ?_⟩
  · have k1 := (sys_orth LF).1 h1
    have k2 := (sys_orth LF).1 h2
    clear h1 h2
    revert h; decide +kernel
  · rw [mult_eq LF TF g f]; decide +kernel
  · rw [e, untouched_eq]; decide +kernel

/-! ### Section 3 -/

set_option maxRecDepth 100000 in
theorem okQ : good LQ TQ = true ∧ full LQ TQ = true ∧ raysOK LQ 35 = true ∧ miss LQ [15] TQ [] = true ∧ miss LQ [15, 9] TQ2 [] = true ∧ sets TQ \ sets DQ = sets TQ2 := by decide +kernel

/-- Some 1s that meet the remaining bases. -/
def cQ : Finset (Fin 35) := {0, 3, 4, 9, 10, 13, 14, 17, 21}

set_option maxRecDepth 100000 in
/-- **Section 3 can happen**: `X` cannot be zero, `t = 6`, two untouched bases `D`, and without them `X` can be zero and forces the active ray `y` to one. -/
theorem deleted_met : IsRays (sys LQ : Fin 35 → E) ∧ Blocks (sys LQ : Fin 35 → E) (allBases (sys LQ)) (sys LQ (15 : Fin 35)) ∧
    (untouched (sys LQ : Fin 35 → E) (allBases (sys LQ)) (sys LQ (15 : Fin 35))).card = 6 ∧ sets DQ ⊆ untouched (sys LQ : Fin 35 → E) (allBases (sys LQ)) (sys LQ (15 : Fin 35)) ∧
    (sets DQ).card = 2 ∧ Active (sys LQ : Fin 35 → E) (sys LQ (15 : Fin 35)) 9 ∧ Forces (sys LQ : Fin 35 → E) (allBases (sys LQ) \ sets DQ) (sys LQ (15 : Fin 35)) 9 ∧
    ∃ c, Colours (orthGraph (sys LQ : Fin 35 → E)) (allBases (sys LQ) \ sets DQ) c ∧ 15 ∉ c := by
  obtain ⟨g, f, r, m1, m2, d⟩ := okQ
  have hx := isRays LQ r
  have e := all_eq LQ TQ g f
  refine ⟨hx, e ▸ blocks_of LQ TQ m1, ?_, ?_, by decide +kernel, active_iff LQ hx (by decide) (by decide), ?_, (cQ : Set (Fin 35)), ⟨?_, ?_⟩, ?_⟩
  · rw [e, untouched_eq]; decide +kernel
  · rw [e, untouched_eq]; decide +kernel
  · rw [e, d]
    intro c h1 h2 h3
    by_contra n
    obtain ⟨t, ht, k⟩ := miss_sound LQ (Z := [15, 9]) (c := c) (fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact fun k => h2 _ k 1 (one_smul ℝ _).symm
      · exact n) h1 TQ2 [] m2 fun i hi => absurd hi List.not_mem_nil
    obtain ⟨u, hu, hc⟩ := h3 t ht
    exact k u hu hc
  · intro u hu w hw a
    have k : ∀ u ∈ cQ, ∀ w ∈ cQ, u ≠ w → Exchange.Examples.dot (pt LQ u) (pt LQ w) ≠ 0 := by decide +kernel
    exact k u (Finset.mem_coe.1 hu) w (Finset.mem_coe.1 hw) a.1 ((sys_orth LQ).1 a.2)
  · rw [e, d]
    have : ∀ t ∈ sets TQ2, ∃ u ∈ t, u ∈ cQ := all_of (by decide +kernel)
    exact this
  · simp only [Finset.mem_coe]; decide +kernel

/-! ### Hypotheses that are needed -/

set_option maxRecDepth 100000 in
theorem okS : good LS TS = true ∧ raysOK LS 39 = true ∧ miss LS [0] TS [] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **For a short list "no common basis" does not suffice in section 5**: no basis of the list contains both `X` and `h`, `X` cannot be zero, and yet `k(X) + k(h) = T − 3`.
(The ray 15 is perpendicular to both.) -/
theorem short_list : IsRays (sys LS : Fin 39 → E) ∧ Bases (sys LS : Fin 39 → E) (sets TS) ∧ Blocks (sys LS : Fin 39 → E) (sets TS) (sys LS (0 : Fin 39)) ∧
    Orth (sys LS : Fin 39 → E) 0 3 ∧ (∀ t ∈ sets TS, ¬((0 : Fin 39) ∈ t ∧ (3 : Fin 39) ∈ t)) ∧
    beside (sys LS : Fin 39 → E) (sets TS) 0 + beside (sys LS : Fin 39 → E) (sets TS) 3 + 3 = (sets TS).card := by
  obtain ⟨g, r, m⟩ := okS
  refine ⟨isRays LS r, bases_of LS TS g, blocks_of LS TS m, (sys_orth LS).2 (by decide), all_of (by decide +kernel), ?_⟩
  rw [beside_eq, beside_eq]; decide +kernel

/-- **`h1` is needed**: a request for a one on the line of `p` cannot be met, but marks no slot.  One ray, no basis: `K = −4`. -/
theorem one_on_axis {e : E} (he : e ≠ 0) (a b : E) : IsRays (fun _ : Fin 1 => e) ∧ Bases (fun _ : Fin 1 => e) ∅ ∧ Blocked (fun _ : Fin 1 => e) ∅ e ∅ {0} ∧
    budgetK (fun _ : Fin 1 => e) ∅ e a b ∅ {0} = -4 := by
  refine ⟨⟨fun _ => he, fun v w n => absurd (Subsingleton.elim v w) n⟩, fun t ht => absurd ht (Finset.notMem_empty t), fun c _ h2 h3 => ?_, ?_⟩
  · exact absurd (one_smul ℝ e).symm (h2 0 (h3.2 0 rfl) 1)
  · have m : marks (fun _ : Fin 1 => e) e a b ∅ {0} = 0 := by
      unfold marks
      refine Finset.sum_eq_zero fun g hg => ?_
      obtain ⟨u, hu, -⟩ := of_mem_blocks hg
      exact absurd (one_smul ℝ e).symm (hu 1)
    unfold budgetK; rw [m]
    simp [untouched]

/-- **Without "no assignment"** the bounds fail: `t = 5`, so `K = 1` without prescriptions, and one ray lies in all five untouched bases. -/
theorem no_hypothesis : ∃ (x : Fin 12 → E) (p : E), IsRays x ∧ (untouched x (allBases x) p).card = 5 ∧ mult x (allBases x) p 1 = 5 :=
  ⟨_, _, QuadrantSwitches.Examples.forced_needed.1, QuadrantSwitches.Examples.forced_needed.2.1, QuadrantSwitches.Examples.forced_needed.2.2.2⟩

end PrescribedCuts.Examples
