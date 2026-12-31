import PathsGenerate.IntSys
import PathsGenerate.Checker

/-!
# The reference frame matters: a system and a generic frame for which six paths do not generate (math-model 060i, section 4)

The 36 rays in whole numbers that can move (`Fields.moving36`); the frame `frame` belongs to the quaternion (0, 1, 3, 4)
of the text.  With the second frame `frame'`, of (0, 1, 3, 5), every choice of six paths generates everything (`every_choice`).
-/

open TriangleRules hiding cross
open BowTies hiding cross
open FrameRings SixPaths SevenStarts Fields

namespace PathsGenerate.Moving

open IntSys

/-- The frame, in whole numbers. -/
def frame : Fin 3 → Fin 3 → ℤ := ![![6, -24, 8], ![24, 8, 6], ![-8, 6, 24]]

/-- The thirty rays. -/
def thirty (v : Fin 36) : Prop := v ∉ ({27, 29, 30, 31, 34, 35} : Finset (Fin 36))

instance (v : Fin 36) : Decidable (thirty v) := by unfold thirty; infer_instance

/-- The supporting bases. -/
def bases : List (Finset (Fin 36)) := [{0, 3, 8}, {1, 2, 5}, {2, 3, 12}, {3, 7, 16}, {5, 11, 24}, {6, 10, 25}, {6, 14, 26}, {7, 14, 23}, {8, 10, 19}, {8, 13, 22}, {9, 10, 11}, {9, 12, 17}, {12, 32, 33}, {13, 14, 17}, {17, 20, 28}]

/-- The six paths. -/
def data (p : Pairs 4) : Data 36 :=
  match p.1 with
  | (0, 1) => ([12, 5, 10], [2, 11, 8], [{9, 12, 17}, {1, 2, 5}, {9, 10, 11}, {0, 3, 8}])
  | (0, 2) => ([5], [13], [{1, 2, 5}, {13, 14, 17}])
  | (0, 3) => ([10], [6], [{9, 10, 11}, {6, 14, 26}])
  | (1, 2) => ([8, 14, 16], [13, 7, 20], [{8, 10, 19}, {13, 14, 17}, {3, 7, 16}, {17, 20, 28}])
  | (1, 3) => ([8, 2, 25], [3, 6, 32], [{8, 13, 22}, {2, 3, 12}, {6, 10, 25}, {12, 32, 33}])
  | (2, 3) => ([24, 33, 7], [32, 23, 3], [{5, 11, 24}, {12, 32, 33}, {7, 14, 23}, {2, 3, 12}])
  | _ => ([], [], [])

/-- The graph by the bit patterns of `Fields.joined`. -/
def jG : SimpleGraph (Fin 36) where
  Adj v w := joined v w = true
  symm := ⟨fun v w h => by
    have h := (int_orth v w).1 h
    exact (int_orth w v).2 ⟨h.1.symm, by linarith [h.2]⟩⟩
  loopless := ⟨fun v h => ((int_orth v v).1 h).1 rfl⟩

instance : DecidableRel jG.Adj := fun v w => inferInstanceAs (Decidable (joined v w = true))

theorem jG_eq : orthGraph (sys moving36) = jG := by
  rw [graph_eq]; ext v w; exact (int_orth v w).symm

/-- The octants of the 36 rays. -/
def lab (v : Fin 36) : Fin 4 := [2, 3, 1, 3, 0, 0, 3, 2, 1, 2, 0, 1, 0, 2, 1, 1, 1, 3, 2, 3, 2, 1, 0, 3, 2, 1, 2, 0, 0, 0, 3, 2, 3, 2, 1, 1].getD v.1 0

theorem ok_lab : ∀ v, zoct frame (moving36 v) = lab v := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_bases : Bases jG bases := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_inside : ∀ t ∈ bases, ∀ u ∈ t, thirty u := by
  have h : (bases.all fun t => decide (∀ u ∈ t, thirty u)) = true := by decide +kernel
  exact fun t ht => of_decide_eq_true (List.all_eq_true.1 h t ht)
set_option maxRecDepth 100000 in
theorem ok_closed : ∀ v, ¬thirty v → (Finset.univ.filter fun a => thirty a ∧ jG.Adj v a).card ≤ 1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_paths : ∀ p, Ok jG bases lab p.1.1 p.1.2 (data p) := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok_off : ∀ v j, zdot (moving36 v) (frame j) ≠ 0 := by decide +kernel
theorem ok_axes : ∀ i j, zdot (frame i) (frame j) = 0 ↔ i ≠ j := by decide +kernel

/-- **Six paths that do not generate.**  The 36 rays form a system; in the frame `frame` no ray has a zero coordinate; for the labelling by its octants
there is a choice of six paths all of whose supporting bases lie in a closed set of 30 rays, so they do not generate the system. -/
theorem not_every_choice : IsKS (sys moving36) ∧ ∃ (hf : IsAxes (axes frame)) (h : ∀ v, Off (axes frame) (sys moving36 v)),
    ∃ k a b F, Choice (orthGraph (sys moving36)) (allBases (orthGraph (sys moving36))) (coloring hf h) k a b F ∧
      Closed (orthGraph (sys moving36)) {v | thirty v} ∧ {v | thirty v}.ncard = 30 ∧ supports k F ⊆ {v | thirty v} ∧
      ¬Generates (orthGraph (sys moving36)) (supports k F) := by
  refine ⟨moving36_isKS, isAxes ok_axes, fun v => off_int (ok_off v), fun p => (data p).k, fun p => (data p).a, fun p => (data p).b, fun p => (data p).F, ?_⟩
  have e : lab = (coloring (isAxes ok_axes) fun v => off_int (ok_off v) : (orthGraph (sys moving36)).Coloring (Fin 4)) :=
    funext fun v => ((octant_int frame (moving36 v)).trans (ok_lab v)).symm
  have hp := fun p => (ok_paths p).isPath
  have cl : Closed (orthGraph (sys moving36)) {v | thirty v} := by
    rw [jG_eq]
    intro v a b ha hb ab va vb
    by_contra hv
    exact ab (Finset.card_le_one.1 (ok_closed v hv) a (by simpa using ⟨ha, va⟩) b (by simpa using ⟨hb, vb⟩))
  have sub : supports (fun p => (data p).k) (fun p => (data p).F) ⊆ {v | thirty v} := by
    rintro u ⟨p, i, hi, hu⟩
    exact ok_inside _ ((hp p).base i hi) u hu
  refine ⟨fun p => ?_, cl, ?_, sub, fun h => ?_⟩
  · have := isPath_mono (T := allBases jG) (fun t ht => ok_bases.clique ht) (hp p)
    rw [← jG_eq, e] at this; exact this
  · rw [Set.ncard_eq_toFinset_card']; decide +kernel
  · have := generates_iff.1 h _ cl sub
    have h27 : (27 : Fin 36) ∈ {v | thirty v} := by rw [this]; trivial
    exact absurd h27 (by decide)

/-! ### The second frame: every choice generates (three selections, each missing one base only) -/

/-- The frame of the quaternion (0, 1, 3, 5), in whole numbers. -/
def frame' : Fin 3 → Fin 3 → ℤ := ![![15, -30, 10], ![30, 17, 6], ![-10, 6, 33]]

/-- The octants of the 36 rays in this frame. -/
def lab' (v : Fin 36) : Fin 4 := [0, 3, 1, 3, 0, 0, 3, 2, 1, 2, 0, 3, 0, 2, 1, 1, 1, 3, 2, 2, 2, 1, 0, 3, 2, 1, 0, 1, 1, 0, 3, 2, 3, 2, 3, 1].getD v.1 0

theorem ok_lab' : ∀ v, zoct frame' (moving36 v) = lab' v := by decide +kernel
theorem ok_off' : ∀ v j, zdot (moving36 v) (frame' j) ≠ 0 := by decide +kernel
theorem ok_axes' : ∀ i j, zdot (frame' i) (frame' j) = 0 ↔ i ≠ j := by decide +kernel

/-- Three selections, each with two labels only. -/
def sel : Fin 3 → Finset (Fin 36) := ![{5, 8, 12, 14, 15, 16, 21, 25, 27, 28, 29}, {3, 4, 5, 10, 17, 22, 23, 26, 32, 34}, {3, 4, 5, 10, 17, 22, 23, 26, 29, 32}]

/-- The only base that the selection misses. -/
def miss : Fin 3 → Finset (Fin 36) := ![{9, 10, 11}, {29, 30, 35}, {27, 31, 34}]

theorem sel_labels : ∀ m, ∃ i j, ∀ u ∈ sel m, lab' u = i ∨ lab' u = j := by decide +kernel
theorem sel_indep : ∀ m, ∀ u ∈ sel m, ∀ w ∈ sel m, ¬jG.Adj u w := by decide +kernel
theorem sel_miss : ∀ a b, jG.Adj a b → ∀ c, jG.Adj a c → jG.Adj b c → ∀ m, a ∈ sel m ∨ b ∈ sel m ∨ c ∈ sel m ∨ ({a, b, c} : Finset (Fin 36)) = miss m := by
  decide +kernel

/-- The neighbours, as bit patterns. -/
def adj : List (ℕ × ℕ) :=
  [(1, 33032), (2, 32820), (4, 4202), (8, 70021), (16, 2163202), (32, 34376525830), (64, 100680708), (128, 8472584), (256, 4727817), (512,
   2235408), (1024, 34081600), (2048, 16778912), (4096, 12885033484), (8192, 4342048), (16384, 75636928), (32768, 393219), (65536, 1048728),
   (131072, 269808128), (262144, 33718272), (524288, 268436736), (1048576, 268632064), (2097152, 71303696), (4194304, 8592040192), (8388608,
   8589951104), (16777216, 4563404832), (33554432, 4295230528), (67108864, 1210073152), (134217728, 19394461696), (268435456, 18481152),
   (536870912, 52613349376), (1073741824, 34963718144), (2147483648, 21609054208), (4294967296, 10787753984), (8589934592, 4307554304),
   (17179869184, 2818572288), (34359738368, 1610612768)]

theorem adj_ok : Checker.Lists jG adj := by
  have h : ∀ i : Fin 36, (adj.getD i.1 (0, 0)).1 = 2 ^ i.1 ∧ (∀ j : Fin 36, (adj.getD i.1 (0, 0)).2.testBit j.1 = true → jG.Adj i j) ∧
      (adj.getD i.1 (0, 0)).2 < 2 ^ 36 := by decide +kernel
  exact Checker.lists_of h rfl

theorem close_all : Checker.close adj 40 55431925248 = 2 ^ 36 - 1 := by decide +kernel

theorem mem_missed : ∀ v : Fin 36, (55431925248 : ℕ).testBit v.1 = true → ∃ m, v ∈ miss m := by decide +kernel

/-- **In the second frame every choice generates.**  The same 36 rays, labelled by the octants of the frame `frame'` (no zero coordinate): every choice of the
six paths and of their supporting bases generates all rays; choices exist. -/
theorem every_choice : ∃ (hf : IsAxes (axes frame')) (h : ∀ v, Off (axes frame') (sys moving36 v)),
    (∃ k a b F, Choice (orthGraph (sys moving36)) (allBases (orthGraph (sys moving36))) (coloring hf h) k a b F) ∧
    ∀ k a b F, Choice (orthGraph (sys moving36)) (allBases (orthGraph (sys moving36))) (coloring hf h) k a b F →
      Generates (orthGraph (sys moving36)) (supports k F) := by
  have hf := isAxes ok_axes'
  have h : ∀ v, Off (axes frame') (sys moving36 v) := fun v => off_int (ok_off' v)
  have e : ∀ v, coloring hf h v = lab' v := fun v => (octant_int frame' (moving36 v)).trans (ok_lab' v)
  have ks : IsKS (sys moving36) := moving36_isKS
  have cr := criterion_rays (x := sys moving36) (T := allBases (orthGraph (sys moving36))) ks.isRays (fun _ ht => ht) (uncolourable_of_isKS ks) (coloring hf h)
  refine ⟨hf, h, cr.1, cr.2.1.2 fun C hC hne => ?_⟩
  by_contra no
  have key : ∀ m, ∀ u ∈ miss m, u ∈ C := fun m => by
    obtain ⟨i, j, h1⟩ := sel_labels m
    obtain ⟨t, ht, h2, h3⟩ := (branch (T := allBases (orthGraph (sys moving36))) (c := (sel m : Set (Fin 36))) (l := coloring hf h) (i := i) (j := j)
      (fun u hu => by rw [e]; exact h1 u hu) (by rw [jG_eq]; exact fun u hu w hw => sel_indep m u hu w hw) C).resolve_left no
    rw [jG_eq] at ht
    obtain ⟨a, b, c, q1, q2, q3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    rcases sel_miss a b q1 c q2 q3 m with q | q | q | q
    · exact (h2 a (by simp) q).elim
    · exact (h2 b (by simp) q).elim
    · exact (h2 c (by simp) q).elim
    · exact q ▸ h3
  rw [jG_eq] at hC
  refine hne (Set.eq_univ_of_forall fun v => Checker.close_sub adj_ok hC 40 55431925248 (fun u hu => ?_) ?_)
  · obtain ⟨m, hm⟩ := mem_missed u hu
    exact key m u hm
  · show (Checker.close adj 40 55431925248).testBit v.1 = true
    rw [close_all, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true v.2

end PathsGenerate.Moving
