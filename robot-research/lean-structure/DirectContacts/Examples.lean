import DirectContacts.Main
import PathsGenerate.IntSys
import SixPaths.Examples

/-!
# Controls and the examples of section 4

* `Six.six_example`: six supporting bases with twelve contacts, 18 rays; `Seven.seven_example`: seven supporting bases with six direct paths, 21 rays.  So the bounds
  six and seven are sharp for the path problem.  Both systems have a selection.
* `ck_meets`: the 31 rays of Conway and Kochen meet the hypotheses of `ks_supporting_bases` for some frame.
* `octants_needed`: twelve real rays with a proper labelling by four labels that is NOT the labelling by the octants of a frame, and six direct paths on FOUR
  bases.  So the bounds six and seven are false for proper labellings in general.
* `sum_sharp`: equality in `D_r + D_r ≥ 1` and in the sum `-3` for the base (-1,2,2), (2,-1,2), (2,2,-1).
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open FrameRings SixPaths Fields PathsGenerate PathsGenerate.IntSys

set_option maxRecDepth 100000

namespace DirectContacts.Examples

/-- The coordinate frame. -/
def std : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

theorem ok_std : ∀ i j, zdot (std i) (std j) = 0 ↔ i ≠ j := by decide +kernel

/-- From checks in whole numbers to `Setting`. -/
theorem build {n : ℕ} [NeZero n] {z : Fin n → Fin 3 → ℤ} {T : List (Finset (Fin n))} {data : Pairs 4 → Data n} (h1 : ∀ v, zdot (z v) (z v) ≠ 0)
    (h2 : ∀ v w, v ≠ w → crossSq (z v) (z w) ≠ 0) (h3 : ∀ v j, zdot (z v) (std j) ≠ 0) (h4 : Bases (zG z) T)
    (h5 : ∀ p, Ok (zG z) T (fun v => zoct std (z v)) p.1.1 p.1.2 (data p)) :
    Setting (axes std) (sys z) {t | t ∈ T} (fun p => (data p).k) (fun p => (data p).a) (fun p => (data p).b) fun p => (data p).F where
  rays := isRays h1 h2
  axes := isAxes ok_std
  off v := off_int (h3 v)
  triples t ht := by rw [graph_eq]; exact h4.clique ht
  paths p := by
    have e : (fun v => zoct std (z v)) = (coloring (isAxes ok_std) (x := sys z) fun v => off_int (h3 v) : (orthGraph (sys z)).Coloring (Fin 4)) :=
      funext fun v => (octant_int std (z v)).symm
    have := (h5 p).isPath
    rw [← graph_eq, e] at this
    exact this

/-! ### Six bases, twelve contacts -/

namespace Six

/-- The rays, three for each of the 6 bases. -/
def rays : Fin 18 → Fin 3 → ℤ := ![![-165, 13, 12], ![-773, 3, -10632], ![246, 3138, -17], ![12, -165, 13], ![-10632, -773, 3], ![-17, 246, 3138], ![13, 12, -165], ![3, -10632, -773], ![3138, -17, 246], ![2, 6, 21], ![138, -67, 6], ![3, 6, -2], ![21, 2, 6], ![6, 138, -67], ![-2, 3, 6], ![6, 21, 2], ![-67, 6, 138], ![6, -2, 3]]

/-- The supporting bases. -/
def bases : List (Finset (Fin 18)) := [{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {9, 10, 11}, {12, 13, 14}, {15, 16, 17}]

/-- All bases of the 18 rays. -/
def every : List (Finset (Fin 18)) := bases ++ [{11, 14, 17}]

/-- The six paths. -/
def data (p : Pairs 4) : Data 18 :=
  match p.1 with
  | (0, 1) => ([12], [3], [{12, 13, 14}, {3, 4, 5}])
  | (0, 2) => ([9], [0], [{9, 10, 11}, {0, 1, 2}])
  | (0, 3) => ([15], [6], [{15, 16, 17}, {6, 7, 8}])
  | (1, 2) => ([10, 3, 17], [5, 16, 14], [{9, 10, 11}, {3, 4, 5}, {15, 16, 17}, {12, 13, 14}])
  | (1, 3) => ([17, 10, 8], [11, 6, 13], [{15, 16, 17}, {9, 10, 11}, {6, 7, 8}, {12, 13, 14}])
  | (2, 3) => ([16, 0, 14], [2, 13, 11], [{15, 16, 17}, {0, 1, 2}, {12, 13, 14}, {9, 10, 11}])
  | _ => ([], [], [])

/-- A selection. -/
def sel : Finset (Fin 18) := {0, 3, 7, 10, 14, 15}

theorem ok_off : ∀ v j, zdot (rays v) (std j) ≠ 0 := by decide +kernel
theorem ok_ne : ∀ v, zdot (rays v) (rays v) ≠ 0 := by decide +kernel
theorem ok_cross : ∀ v w, v ≠ w → Fields.crossSq (rays v) (rays w) ≠ 0 := by decide +kernel
theorem ok_bases : Bases (zG rays) every := by decide +kernel
theorem ok_every : ∀ a b, (zG rays).Adj a b → ∀ c, (zG rays).Adj a c → (zG rays).Adj b c → ({a, b, c} : Finset (Fin 18)) ∈ every := by decide +kernel
theorem ok_paths : ∀ p, Ok (zG rays) bases (fun v => zoct std (rays v)) p.1.1 p.1.2 (data p) := by decide +kernel
theorem ok_sel : (∀ u ∈ sel, ∀ w ∈ sel, ¬(zG rays).Adj u w) ∧ (every.all fun t => decide (∃ u ∈ t, u ∈ sel)) = true := by decide +kernel
theorem ok_edges : ((Finset.univ : Finset (Fin 18 × Fin 18)).filter fun q => q.1 < q.2 ∧ (zG rays).Adj q.1 q.2).card = 30 := by decide +kernel
theorem ok_count : (Setting.bases (fun p => (data p).k) fun p => (data p).F).card = 6 ∧ ∑ p, (data p).k = 12 := by decide +kernel

theorem setting : Setting (axes std) (sys rays) {t | t ∈ bases} (fun p => (data p).k) (fun p => (data p).a) (fun p => (data p).b) fun p => (data p).F :=
  build ok_ne ok_cross ok_off (fun t ht => ok_bases t (List.mem_append_left _ ht)) ok_paths

/-- **Six supporting bases are possible**: `Six.setting` is a choice of six paths with six supporting bases and twelve contacts; the 18 rays have exactly 30 right
angles and seven bases (one more than the supporting ones), and there is a selection for all seven. -/
theorem six_example : supporting (fun p => (data p).k) (fun p => (data p).F) = {t | t ∈ bases} ∧ (supporting (fun p => (data p).k) fun p => (data p).F).ncard = 6 ∧
    (contacts (fun p => (data p).k) (fun p => (data p).a) fun p => (data p).b).ncard = 12 ∧
    {q : Fin 18 × Fin 18 | q.1 < q.2 ∧ (orthGraph (sys rays)).Adj q.1 q.2}.ncard = 30 ∧
    allBases (orthGraph (sys rays)) = {t | t ∈ every} ∧ every.length = 7 ∧ every.Nodup ∧ ¬Uncolourable (orthGraph (sys rays)) (allBases (orthGraph (sys rays))) := by
  have e2 : allBases (orthGraph (sys rays)) = {t | t ∈ every} := by
    rw [graph_eq]
    ext t
    constructor
    · intro ht
      obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
      exact ok_every a b h1 c h2 h3
    · exact fun ht => ok_bases.clique ht
  refine ⟨?_, ?_, (contacts_ncard setting).trans ok_count.2, ?_, e2, rfl, by decide +kernel, ?_⟩
  · ext t
    rw [Setting.supporting_eq]
    have h : Setting.bases (fun p => (data p).k) (fun p => (data p).F) = bases.toFinset := by decide +kernel
    rw [h]; simp
  · rw [Setting.supporting_eq, Set.ncard_coe_finset]; exact ok_count.1
  · rw [graph_eq, ← ok_edges, ← Set.ncard_coe_finset]; congr 1; ext q; simp
  · rw [e2, graph_eq]
    intro h
    obtain ⟨t, ht, h1⟩ := h (sel : Set (Fin 18)) ok_sel.1
    obtain ⟨u, hu, hs⟩ := of_decide_eq_true (List.all_eq_true.1 ok_sel.2 t ht)
    exact h1 u hu hs

end Six

/-! ### Seven bases, six direct paths -/

namespace Seven

/-- The rays, three for each of the 7 bases. -/
def rays : Fin 21 → Fin 3 → ℤ := ![![-1, 2, 2], ![2, -1, 2], ![2, 2, -1], ![4, 1, 1], ![-5, -1, 21], ![-22, 89, -1], ![2, 6, 1], ![43, -14, -2], ![-2, -47, 286], ![1, 3, 8], ![-3, 73, -27], ![665, -3, -82], ![1, -4, -378], ![-4, -143263, 1516], ![54159478, 4, 143279], ![5, -46, -1], ![2163, 235, 5], ![-5, 2188, -100673], ![-1763, 2, -12], ![21168, -24, -3109936], ![6220160, 5483071184, 24]]

/-- The supporting bases. -/
def bases : List (Finset (Fin 21)) := [{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {9, 10, 11}, {12, 13, 14}, {15, 16, 17}, {18, 19, 20}]

/-- All bases of the 21 rays. -/
def every : List (Finset (Fin 21)) := bases ++ []

/-- The six paths. -/
def data (p : Pairs 4) : Data 21 :=
  match p.1 with
  | (0, 1) => ([6], [1], [{6, 7, 8}, {0, 1, 2}])
  | (0, 2) => ([3], [0], [{3, 4, 5}, {0, 1, 2}])
  | (0, 3) => ([9], [2], [{9, 10, 11}, {0, 1, 2}])
  | (1, 2) => ([5], [12], [{3, 4, 5}, {12, 13, 14}])
  | (1, 3) => ([18], [8], [{18, 19, 20}, {6, 7, 8}])
  | (2, 3) => ([15], [4], [{15, 16, 17}, {3, 4, 5}])
  | _ => ([], [], [])

/-- A selection. -/
def sel : Finset (Fin 21) := {0, 4, 6, 9, 12, 16, 18}

theorem ok_off : ∀ v j, zdot (rays v) (std j) ≠ 0 := by decide +kernel
theorem ok_ne : ∀ v, zdot (rays v) (rays v) ≠ 0 := by decide +kernel
theorem ok_cross : ∀ v w, v ≠ w → Fields.crossSq (rays v) (rays w) ≠ 0 := by decide +kernel
theorem ok_bases : Bases (zG rays) every := by decide +kernel
theorem ok_every : ∀ a b, (zG rays).Adj a b → ∀ c, (zG rays).Adj a c → (zG rays).Adj b c → ({a, b, c} : Finset (Fin 21)) ∈ every := by decide +kernel
theorem ok_paths : ∀ p, Ok (zG rays) bases (fun v => zoct std (rays v)) p.1.1 p.1.2 (data p) := by decide +kernel
theorem ok_sel : (∀ u ∈ sel, ∀ w ∈ sel, ¬(zG rays).Adj u w) ∧ (every.all fun t => decide (∃ u ∈ t, u ∈ sel)) = true := by decide +kernel
theorem ok_edges : ((Finset.univ : Finset (Fin 21 × Fin 21)).filter fun q => q.1 < q.2 ∧ (zG rays).Adj q.1 q.2).card = 27 := by decide +kernel
theorem ok_count : (Setting.bases (fun p => (data p).k) fun p => (data p).F).card = 7 ∧ ∑ p, (data p).k = 6 := by decide +kernel

theorem setting : Setting (axes std) (sys rays) {t | t ∈ bases} (fun p => (data p).k) (fun p => (data p).a) (fun p => (data p).b) fun p => (data p).F :=
  build ok_ne ok_cross ok_off (fun t ht => ok_bases t (List.mem_append_left _ ht)) ok_paths

/-- **Seven supporting bases with six direct paths**: `Seven.setting`; the 21 rays have exactly 27 right angles and seven bases, and there is a selection. -/
theorem seven_example : supporting (fun p => (data p).k) (fun p => (data p).F) = {t | t ∈ bases} ∧ (supporting (fun p => (data p).k) fun p => (data p).F).ncard = 7 ∧
    (contacts (fun p => (data p).k) (fun p => (data p).a) fun p => (data p).b).ncard = 6 ∧
    {q : Fin 21 × Fin 21 | q.1 < q.2 ∧ (orthGraph (sys rays)).Adj q.1 q.2}.ncard = 27 ∧
    allBases (orthGraph (sys rays)) = {t | t ∈ every} ∧ every.length = 7 ∧ every.Nodup ∧ ¬Uncolourable (orthGraph (sys rays)) (allBases (orthGraph (sys rays))) := by
  have e2 : allBases (orthGraph (sys rays)) = {t | t ∈ every} := by
    rw [graph_eq]
    ext t
    constructor
    · intro ht
      obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
      exact ok_every a b h1 c h2 h3
    · exact fun ht => ok_bases.clique ht
  refine ⟨?_, ?_, (contacts_ncard setting).trans ok_count.2, ?_, e2, rfl, by decide +kernel, ?_⟩
  · ext t
    rw [Setting.supporting_eq]
    have h : Setting.bases (fun p => (data p).k) (fun p => (data p).F) = bases.toFinset := by decide +kernel
    rw [h]; simp
  · rw [Setting.supporting_eq, Set.ncard_coe_finset]; exact ok_count.1
  · rw [graph_eq, ← ok_edges, ← Set.ncard_coe_finset]; congr 1; ext q; simp
  · rw [e2, graph_eq]
    intro h
    obtain ⟨t, ht, h1⟩ := h (sel : Set (Fin 21)) ok_sel.1
    obtain ⟨u, hu, hs⟩ := of_decide_eq_true (List.all_eq_true.1 ok_sel.2 t ht)
    exact h1 u hu hs

end Seven

/-! ### Without octants -/

namespace Tetra

/-- Twelve rays in four bases. -/
def rays : Fin 12 → Fin 3 → ℤ := ![![5, 4, 2], ![2, -2, -1], ![0, 1, -2], ![2, -5, 5], ![5, 1, -1], ![0, 1, 1], ![2, 1, 2], ![1, -4, 1], ![1, 0, -1], ![1, -2, -1], ![1, 1, -1], ![1, 0, 1]]

def bases : List (Finset (Fin 12)) := [{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {9, 10, 11}]

/-- A proper labelling: the base number `i` misses the label `i`. -/
def lab (v : Fin 12) : Fin 4 := [1, 2, 3, 0, 2, 3, 0, 1, 3, 0, 1, 2].getD v.1 0

def data (p : Pairs 4) : Data 12 :=
  match p.1 with
  | (0, 1) => ([3], [0], [{3, 4, 5}, {0, 1, 2}])
  | (0, 2) => ([6], [1], [{6, 7, 8}, {0, 1, 2}])
  | (0, 3) => ([9], [2], [{9, 10, 11}, {0, 1, 2}])
  | (1, 2) => ([7], [4], [{6, 7, 8}, {3, 4, 5}])
  | (1, 3) => ([10], [5], [{9, 10, 11}, {3, 4, 5}])
  | (2, 3) => ([11], [8], [{9, 10, 11}, {6, 7, 8}])
  | _ => ([], [], [])

theorem ok_ne : ∀ v, zdot (rays v) (rays v) ≠ 0 := by decide +kernel
theorem ok_cross : ∀ v w, v ≠ w → crossSq (rays v) (rays w) ≠ 0 := by decide +kernel
theorem ok_bases : Bases (zG rays) bases := by decide +kernel
theorem ok_paths : ∀ p, Ok (zG rays) bases lab p.1.1 p.1.2 (data p) := by decide +kernel
theorem ok_lab : ∀ v w, (zG rays).Adj v w → lab v ≠ lab w := by decide +kernel
theorem ok_count : (Setting.bases (fun p => (data p).k) fun p => (data p).F).card = 4 ∧ ∀ p, (data p).k = 1 := by decide +kernel

end Tetra

open Tetra in
/-- **The octants are needed**: different real rays, a list of bases, a proper labelling with four labels and a choice of six direct paths with only four
supporting bases.  So `supporting_bases` is false for proper labellings in general. -/
theorem octants_needed : IsRays (sys Tetra.rays) ∧ (∀ t ∈ Tetra.bases, (orthGraph (sys Tetra.rays)).IsNClique 3 t) ∧
    ∃ l : (orthGraph (sys Tetra.rays)).Coloring (Fin 4), ∃ k a b F, Choice (orthGraph (sys Tetra.rays)) {t | t ∈ Tetra.bases} l k a b F ∧ (∀ p, k p = 1) ∧
      (supporting k F).ncard = 4 := by
  refine ⟨isRays Tetra.ok_ne Tetra.ok_cross, fun t ht => by rw [graph_eq]; exact Tetra.ok_bases.clique ht,
    SimpleGraph.Coloring.mk lab fun {v w} o => Tetra.ok_lab v w (by rwa [graph_eq] at o),
    fun p => (Tetra.data p).k, fun p => (Tetra.data p).a, fun p => (Tetra.data p).b, fun p => (Tetra.data p).F, fun p => ?_, Tetra.ok_count.2, ?_⟩
  · have := (Tetra.ok_paths p).isPath
    rw [← graph_eq] at this
    exact this
  · rw [Setting.supporting_eq, Set.ncard_coe_finset]; exact Tetra.ok_count.1

/-! ### Conway and Kochen -/

/-- **The hypotheses are met**: for the 31 rays there is a generic frame, and for it choices of six paths. -/
theorem ck_meets : IsKS Exchange.Examples.ck ∧ ∃ (f : Fin 3 → E) (hf : IsAxes f) (h0 : ∀ v, Off f (Exchange.Examples.ck v)), ∃ k a b F,
    Choice (orthGraph Exchange.Examples.ck) (allBases (orthGraph Exchange.Examples.ck)) (coloring hf h0) k a b F := by
  have ks := Exchange.Examples.ck_isKS
  obtain ⟨f, hf, h⟩ := exists_generic Exchange.Examples.ck ks.isRays.ne_zero
  exact ⟨ks, f, hf, h, (ks_supporting_bases ks hf h).1⟩

/-! ### Equality -/

/-- **Equality**: for the base (-1,2,2), (2,-1,2), (2,2,-1), which misses the octant 0, all three numbers `d` are `-1`: their sum is `-3`. -/
theorem sum_sharp : let u : Fin 3 → E := fun i => intRay ((![![-1, 2, 2], ![2, -1, 2], ![2, 2, -1]] : Fin 3 → Fin 3 → ℤ) i)
    (∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ = 0) ∧ ∀ i, Off (axes std) (u i) ∧ octant (axes std) (u i) ≠ 0 ∧ d (axes std) 0 (u i) = -1 := by
  intro u
  have ar : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2 := by decide
  have o : ∀ i, octant (axes std) (u i) = ![2, 1, 3] i := fun i => (octant_int _ _).trans (by revert i; decide)
  have off : ∀ i, Off (axes std) (u i) := fun i => off_int (by revert i; decide)
  have nr : ∀ j, ‖axes std j‖ = 1 := fun j => by
    have h : ⟪axes std j, axes std j⟫_ℝ = 1 := by unfold axes; rw [inner_int, show zdot (std j) (std j) = 1 by revert j; decide]; norm_num
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (axes std j)]
  have sz : ∀ i j, size (axes std) (u i) j = if i = j then 1 else 2 := fun i j => by
    unfold PathsGenerate.size
    rw [nr, div_one]
    show |⟪intRay _, intRay _⟫_ℝ| = _
    rw [inner_int]
    fin_cases i <;> fin_cases j <;> norm_num [zdot, std]
  refine ⟨fun i j hij => ?_, fun i => ⟨off i, by rw [o]; revert i; decide, ?_⟩⟩
  · show ⟪intRay _, intRay _⟫_ℝ = 0
    rw [inner_int]; exact_mod_cast (by revert i j; decide : ∀ i j : Fin 3, i ≠ j → zdot ((![![-1, 2, 2], ![2, -1, 2], ![2, 2, -1]] : Fin 3 → Fin 3 → ℤ) i) ((![![-1, 2, 2], ![2, -1, 2], ![2, 2, -1]] : Fin 3 → Fin 3 → ℤ) j) = 0) i j hij
  · have s : slot 0 (octant (axes std) (u i)) = i := by rw [o]; revert i; decide
    unfold d
    rw [s, D_eq (isAxes ok_std) (off i) (s := i + 1) (t := i + 2) (ar i).1 (ar i).2.1 (ar i).2.2, sz, sz, sz]
    rw [ite_eq_left rfl, ite_eq_right (ar i).1.symm, ite_eq_right (ar i).2.1.symm, Real.logb_one, Real.logb_self_eq_one (by norm_num)]
    norm_num

end DirectContacts.Examples
