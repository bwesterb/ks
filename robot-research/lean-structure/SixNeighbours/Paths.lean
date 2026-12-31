import SixNeighbours.Statement
import FifthNeighbour.Completion

/-! Section 2 in general: a choice that does not extend has a path of binary pairs between two of its roots; the shortest one uses
different rays, and no root.  Any number of horizontals, of roots and of rays. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches FifthNeighbour

namespace SixNeighbours

variable {V : Type} {x : V → E} {p a b : E} {S : Set V}

theorem Pair.symm {g u w : V} (h : Pair x p S g u w) : Pair x p S g w u := ⟨h.hor, h.free, h.aw, h.au, h.gw, h.gu, osymm h.uw⟩

/-! ### The two propagations as one path -/

/-- Two chains of forced steps that end at a right angle are one chain. -/
theorem steps_join {q' r' : V} {l : ℕ} (h' : Steps x p S q' l r') : ∀ {q r : V} {m : ℕ}, Steps x p S q m r → Orth x r r' →
    ∃ w, Steps x p S q (m + l) w ∧ Orth x w q' := by
  induction h' with
  | zero => exact fun h o => ⟨_, h, o⟩
  | succ _ f ih =>
    intro q r m h o
    obtain ⟨g, u, P, o'⟩ := f
    obtain ⟨w, h1, h2⟩ := ih (h.succ ⟨g, _, P.symm, o⟩) (osymm o')
    exact ⟨w, by convert h1 using 1; omega, h2⟩

/-- **A path can be read backwards**, with the same number of pairs. -/
theorem steps_reverse {q q' w : V} {m : ℕ} (h : Steps x p S q m w) (o : Orth x w q') : ∃ w', Steps x p S q' m w' ∧ Orth x w' q := by
  obtain ⟨w', h1, h2⟩ := steps_join h (Steps.zero (q := q')) (osymm o)
  exact ⟨w', by simpa using h1, h2⟩

/-- **Section 2: completion by forced steps.**  `S` selects one horizontal of each perpendicular pair, `Q` is a set of active rays compatible with
`S`.  If no chain of forced steps leads from a root to a ray perpendicular to a root, then `Q` and `S` can be completed to a choice of 1s
that meets every base with a horizontal ray.  (`FifthNeighbour.completion` follows all projections, here only the rays of the system count.) -/
theorem forced_completion (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) {Q : Set V} (hS : Selects x p S)
    (hQ : ∀ u ∈ Q, Active x p u) (hc : ∀ u ∈ Q, ∀ s ∈ S, ¬Orth x s u)
    (hR : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ m w, Steps x p S q m w → ¬Orth x w q') :
    ∃ c : Set V, (∀ u ∈ c, ∀ w ∈ c, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) ∧ (∀ u ∈ c, ∀ r : ℝ, x u ≠ r • p) ∧ S ⊆ c ∧ Q ⊆ c ∧
      ∀ t, (orthGraph x).IsNClique 3 t → (∃ u ∈ t, Horizontal x p u) → ∃ u ∈ t, u ∈ c := by
  let F : Set V := {u | ∃ q ∈ Q, ∃ m, Steps x p S q m u}
  have F0 : ∀ u ∈ F, Active x p u ∧ ∀ s ∈ S, ¬Orth x s u := by
    rintro u ⟨q, hq, m, h⟩
    cases h with
    | zero => exact ⟨hQ _ hq, hc _ hq⟩
    | succ _ f =>
      obtain ⟨g, u', P, -⟩ := f
      exact ⟨P.aw, compatible hx hp hS P.hor P.free P.aw P.gw⟩
  let G : Set V := {u | Short (slope p a b (x u)) ∧ ∃ h w, Pair x p S h u w ∧ w ∉ F}
  have FG : ∀ r ∈ F, ∀ u ∈ G, ¬Orth x r u := by
    rintro r ⟨q, hq, m, h⟩ u ⟨-, g, w, P, hw⟩ o
    exact hw ⟨q, hq, m + 1, h.succ ⟨g, u, P, o⟩⟩
  obtain ⟨h1, h2, h3⟩ := choice hx hp (c := F ∪ G) hS (by rintro u (h | ⟨-, h, w, P, -⟩); exacts [(F0 u h).1, P.au])
    (by
      rintro u (hu | hu) w (hw | hw) o
      · obtain ⟨q, hq, m, h⟩ := hu
        obtain ⟨q', hq', l, h'⟩ := hw
        obtain ⟨y, y1, y2⟩ := steps_join h' h o
        exact hR q hq q' hq' _ y y1 y2
      · exact FG u hu w hw o
      · exact FG w hw u hu (osymm o)
      · obtain ⟨s, g, y, P, -⟩ := hu
        obtain ⟨s', g', y', P', -⟩ := hw
        exact short_short s s' ((orth_iff hp X P.au P'.au).1 o))
    (by
      rintro u (hu | ⟨-, h, w, P, -⟩)
      · exact (F0 u hu).2
      · exact compatible hx hp hS P.hor P.free P.au P.gu)
    (by
      intro h u w hh hhS au aw o1 o2 o3
      by_cases hu : u ∈ F
      · exact Or.inl (Or.inl hu)
      by_cases hw : w ∈ F
      · exact Or.inr (Or.inl hw)
      have P : Pair x p S h u w := ⟨hh, hhS, au, aw, o1, o2, o3⟩
      have fn := flat_ne hx hp X hh
      obtain ⟨s, hs⟩ := on_normal fn ((flat_iff hp X hh au).1 o1)
      obtain ⟨t, ht⟩ := on_normal fn ((flat_iff hp X hh aw).1 o2)
      have q1 := (orth_iff hp X au aw).1 o3
      rw [hs, ht] at q1
      rcases short_or q1 with c | c
      · exact Or.inl (Or.inr ⟨by rw [hs]; exact c, h, w, P, hw⟩)
      · exact Or.inr (Or.inr ⟨by rw [ht]; exact c, h, u, P.symm, hu⟩))
  exact ⟨_, h1, h2, Set.subset_union_left, fun u hu => Or.inr (Or.inl ⟨u, hu, 0, Steps.zero⟩), h3⟩

/-! ### Shortest paths -/

/-- The rays of a chain. -/
theorem steps_path {q w q' : V} {m : ℕ} (h : Steps x p S q m w) (o : Orth x w q') : ∃ g u w, IsPath x p S q q' m g u w := by
  suffices ∃ (g u w' : ℕ → V), w' 0 = q ∧ (∀ i < m, Pair x p S (g i) (u i) (w' (i + 1))) ∧ (∀ i < m, Orth x (w' i) (u i)) ∧ w' m = w by
    obtain ⟨g, u, w', h0, h1, h2, h3⟩ := this
    exact ⟨g, u, w', h0, h1, h2, h3 ▸ o⟩
  clear o
  induction h with
  | zero => exact ⟨fun _ => q, fun _ => q, fun _ => q, rfl, by simp, by simp, rfl⟩
  | @succ m r w _ f ih =>
    obtain ⟨g, u, w', h0, h1, h2, h3⟩ := ih
    obtain ⟨g', u', P, o⟩ := f
    refine ⟨fun i => if i < m then g i else g', fun i => if i < m then u i else u', fun i => if i ≤ m then w' i else w, by simp [h0], ?_, ?_, by simp⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
      · simpa [c, Nat.succ_le_of_lt c] using h1 i c
      · simpa using P
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
      · simpa [c, c.le] using h2 i c
      · simpa [h3] using o

namespace IsPath
variable {q q' : V} {m : ℕ} {g u w : ℕ → V}

/-- A later part of a path. -/
theorem from_to (h : IsPath x p S q q' m g u w) {r : V} {n i : ℕ} (hr : Steps x p S r n (w i)) :
    ∀ j, i + j ≤ m → Steps x p S r (n + j) (w (i + j))
  | 0, _ => hr
  | j + 1, hj => (h.from_to hr j (by omega)).succ ⟨_, _, h.pair (i + j) (by omega), h.next (i + j) (by omega)⟩

theorem steps (h : IsPath x p S q q' m g u w) {i : ℕ} (hi : i ≤ m) : Steps x p S q i (w i) := by
  have := h.from_to (i := 0) (by rw [h.start]; exact Steps.zero) i (by omega)
  simpa using this

end IsPath

/-- `m` is the least number of pairs on a path from `P` to `N`. -/
def Least (x : V → E) (p : E) (S P N : Set V) (m : ℕ) : Prop :=
  ∀ q ∈ P, ∀ q' ∈ N, ∀ n w, Steps x p S q n w → Orth x w q' → m ≤ n

/-- **The facts on a shortest path.**  `d g` is a direction on the line of the unselected horizontal `g`, no two more than 90 degrees apart;
the roots `P` are on the side of all `d g`, the roots `N` on the other side. -/
structure Shortest (x : V → E) (p a b : E) (S P N : Set V) (d : V → ℝ × ℝ) (q q' : V) (m : ℕ) (g u w : ℕ → V) : Prop where
  path : IsPath x p S q q' m g u w
  hq : q ∈ P
  hq' : q' ∈ N
  least : Least x p S P N m
  /-- all `w` are on the positive side, all `u` on the negative side -/
  pos : ∀ i < m, ∃ t : ℝ, 0 < t ∧ slope p a b (x (w (i + 1))) = t • d (g i)
  neg : ∀ i < m, ∃ t : ℝ, 0 < t ∧ slope p a b (x (u i)) = -(t • d (g i))

/-- **A choice that does not extend has a shortest path from a positive to a negative root.** -/
theorem shortest [Fintype V] {T : Finset (Finset V)} (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b)
    (hS : Selects x p S) (d : V → ℝ × ℝ) (hd : ∀ g, Horizontal x p g → g ∉ S → d g ≠ 0 ∧ dot (flat a b (x g)) (d g) = 0)
    (hdd : ∀ g g', Horizontal x p g → g ∉ S → Horizontal x p g' → g' ∉ S → 0 ≤ dot (d g) (d g')) {P N : Set V}
    (hQ : ∀ u, u ∈ P ∨ u ∈ N → Active x p u ∧ ∀ s ∈ S, ¬Orth x s u)
    (hP : ∀ u ∈ P, ∀ g, Horizontal x p g → g ∉ S → 0 ≤ dot (slope p a b (x u)) (d g))
    (hN : ∀ u ∈ N, ∀ g, Horizontal x p g → g ∉ S → dot (slope p a b (x u)) (d g) ≤ 0)
    (hPP : ∀ u ∈ P, ∀ w ∈ P, ¬Orth x u w) (hNN : ∀ u ∈ N, ∀ w ∈ N, ¬Orth x u w)
    (hm : ∀ t ∈ untouched x T p, ∃ u ∈ t, u ∈ P ∨ u ∈ N) :
    ∃ q q' m g u w, Shortest x p a b S P N d q q' m g u w := by
  -- one sign is kept
  have line : ∀ g y, Horizontal x p g → g ∉ S → Active x p y → Orth x g y → ∃ t : ℝ, slope p a b (x y) = t • d g := by
    intro g y hg gS ay o
    have fn := flat_ne hx hp X hg
    obtain ⟨n0, n1⟩ := hd g hg gS
    obtain ⟨s, hs⟩ := on_normal fn ((flat_iff hp X hg ay).1 o)
    obtain ⟨t, ht⟩ := on_normal fn n1
    have t0 : t ≠ 0 := by rintro rfl; exact n0 (by rw [ht, zero_smul])
    exact ⟨s / t, by rw [hs, ht, smul_smul, div_mul_cancel₀ _ t0]⟩
  have one : ∀ r w g u, (∀ g, Horizontal x p g → g ∉ S → 0 ≤ dot (slope p a b (x r)) (d g)) → Active x p r → Pair x p S g u w → Orth x r u →
      (∃ t : ℝ, 0 < t ∧ slope p a b (x w) = t • d g) ∧ ∃ t : ℝ, 0 < t ∧ slope p a b (x u) = -(t • d g) := by
    intro r w g u hr ar F o
    obtain ⟨s, hs⟩ := line g u F.hor F.free F.au F.gu
    obtain ⟨t, ht⟩ := line g w F.hor F.free F.aw F.gw
    have e1 := (orth_iff hp X ar F.au).1 o
    have e2 := (orth_iff hp X F.au F.aw).1 F.uw
    have r0 := hr g F.hor F.free
    have E0 := dot_self_pos (hd g F.hor F.free).1
    rw [hs, dot_smul'] at e1
    rw [hs, ht, dot_smul, dot_smul'] at e2
    have s0 : s < 0 := by by_contra! c; nlinarith [mul_nonneg c r0]
    refine ⟨⟨t, ?_, ht⟩, -s, by linarith, by rw [hs, neg_smul, neg_neg]⟩
    by_contra! c
    have := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos s0.le c) E0.le
    linarith
  have two : ∀ t : ℝ, 0 < t → ∀ g, Horizontal x p g → g ∉ S → ∀ g', Horizontal x p g' → g' ∉ S → 0 ≤ dot (t • d g) (d g') := by
    intro t t0 g h1 h2 g' h3 h4
    rw [dot_smul]; exact mul_nonneg t0.le (hdd g g' h1 h2 h3 h4)
  have key : ∀ q ∈ P, ∀ m w, Steps x p S q m w → Active x p w ∧ (∀ g, Horizontal x p g → g ∉ S → 0 ≤ dot (slope p a b (x w)) (d g)) ∧
      (w ∈ P ∨ ∃ g, Horizontal x p g ∧ g ∉ S ∧ ∃ t : ℝ, 0 < t ∧ slope p a b (x w) = t • d g) := by
    intro q hq m w h
    induction h with
    | zero => exact ⟨(hQ q (Or.inl hq)).1, hP q hq, Or.inl hq⟩
    | @succ m r w _ f ih =>
      obtain ⟨g, u, F, o⟩ := f
      obtain ⟨⟨t, t0, ht⟩, -⟩ := one r w g u ih.2.1 ih.1 F o
      exact ⟨F.aw, fun g' h1 h2 => by rw [ht]; exact two t t0 g F.hor F.free g' h1 h2, Or.inr ⟨g, F.hor, F.free, t, t0, ht⟩⟩
  have same : ∀ q ∈ P, ∀ q' ∈ P, ∀ m w, Steps x p S q m w → ¬Orth x w q' := by
    intro q hq q' hq' m w h o
    obtain ⟨aw, -, c | ⟨g, h1, h2, t, t0, ht⟩⟩ := key q hq m w h
    · exact hPP w c q' hq' o
    · have e := (orth_iff hp X aw (hQ q' (Or.inl hq')).1).1 o
      rw [ht, dot_smul, dot_comm] at e
      have := mul_nonneg t0.le (hP q' hq' g h1 h2)
      linarith
  have key' : ∀ q ∈ N, ∀ m w, Steps x p S q m w → Active x p w ∧ (∀ g, Horizontal x p g → g ∉ S → dot (slope p a b (x w)) (d g) ≤ 0) ∧
      (w ∈ N ∨ ∃ g, Horizontal x p g ∧ g ∉ S ∧ ∃ t : ℝ, t < 0 ∧ slope p a b (x w) = t • d g) := by
    intro q hq m w h
    induction h with
    | zero => exact ⟨(hQ q (Or.inr hq)).1, hN q hq, Or.inl hq⟩
    | @succ m r w _ f ih =>
      obtain ⟨g, u, F, o⟩ := f
      obtain ⟨s, hs⟩ := line g u F.hor F.free F.au F.gu
      obtain ⟨t, ht⟩ := line g w F.hor F.free F.aw F.gw
      have e1 := (orth_iff hp X ih.1 F.au).1 o
      have e2 := (orth_iff hp X F.au F.aw).1 F.uw
      have r0 := ih.2.1 g F.hor F.free
      have E0 := dot_self_pos (hd g F.hor F.free).1
      rw [hs, dot_smul'] at e1
      rw [hs, ht, dot_smul, dot_smul'] at e2
      have s0 : 0 < s := by by_contra! c; nlinarith [mul_nonneg_of_nonpos_of_nonpos c r0]
      have t0 : t < 0 := by
        by_contra! c
        have := mul_nonneg (mul_nonneg s0.le c) E0.le
        linarith
      refine ⟨F.aw, fun g' h1 h2 => ?_, Or.inr ⟨g, F.hor, F.free, t, t0, ht⟩⟩
      rw [ht, dot_smul]; exact mul_nonpos_of_nonpos_of_nonneg t0.le (hdd g g' F.hor F.free h1 h2)
  have same' : ∀ q ∈ N, ∀ q' ∈ N, ∀ m w, Steps x p S q m w → ¬Orth x w q' := by
    intro q hq q' hq' m w h o
    obtain ⟨aw, -, c | ⟨g, h1, h2, t, t0, ht⟩⟩ := key' q hq m w h
    · exact hNN w c q' hq' o
    · have e := (orth_iff hp X aw (hQ q' (Or.inr hq')).1).1 o
      rw [ht, dot_smul, dot_comm] at e
      have := mul_nonneg_of_nonpos_of_nonpos t0.le (hN q' hq' g h1 h2)
      linarith
  -- there is a conflict
  have ex : ∃ m, ∃ q ∈ P, ∃ q' ∈ N, ∃ w, Steps x p S q m w ∧ Orth x w q' := by
    by_contra! con
    obtain ⟨c, h1, h2, -, h3, h4⟩ := forced_completion hx hp X hS (Q := {u | u ∈ P ∨ u ∈ N}) (fun u hu => (hQ u hu).1) (fun u hu => (hQ u hu).2)
      (by
        rintro q (hq | hq) q' (hq' | hq') m w h o
        · exact same q hq q' hq' m w h o
        · exact con m q hq q' hq' w h o
        · obtain ⟨w', h', o'⟩ := steps_reverse h o
          exact con m q' hq' q hq w' h' o'
        · exact same' q hq q' hq' m w h o)
    obtain ⟨t, ht, hn⟩ := hB c h1 h2
    by_cases ut : ∃ u ∈ t, Horizontal x p u
    · obtain ⟨u, hu, hc⟩ := h4 t (hT t ht) ut
      exact hn u hu hc
    · push Not at ut
      obtain ⟨u, hu, hq⟩ := hm t (mem_untouched.2 ⟨ht, ut⟩)
      exact hn u hu (h3 hq)
  obtain ⟨q, hq, q', hq', w, h, o⟩ := Nat.find_spec ex
  obtain ⟨g, u, w, path⟩ := steps_path h o
  have sg := fun i (hi : i < Nat.find ex) => one (w i) (w (i + 1)) (g i) (u i) (key q hq i _ (path.steps hi.le)).2.1 (key q hq i _ (path.steps hi.le)).1
    (path.pair i hi) (path.next i hi)
  exact ⟨q, q', _, g, u, w, path, hq, hq', fun q hq q' hq' n w h o => Nat.find_min' ex ⟨q, hq, q', hq', w, h, o⟩,
    fun i hi => (sg i hi).1, fun i hi => (sg i hi).2⟩

namespace Shortest
variable {P N : Set V} {d : V → ℝ × ℝ} {q q' : V} {m : ℕ} {g u w : ℕ → V}

/-- A positive root perpendicular to `u i` would start a path that is shorter by `i`. -/
theorem root_first (h : Shortest x p a b S P N d q q' m g u w) {r : V} (hr : r ∈ P) {i : ℕ} (hi : i < m) (o : Orth x r (u i)) : i = 0 := by
  have s := h.path.from_to (i := i + 1) (Steps.succ Steps.zero ⟨_, _, h.path.pair i hi, o⟩) (m - (i + 1)) (by omega)
  rw [show i + 1 + (m - (i + 1)) = m by omega] at s
  have := h.least r hr q' h.hq' _ _ s h.path.stop
  omega

/-- A negative root perpendicular to `w i` ends the path. -/
theorem root_last (h : Shortest x p a b S P N d q q' m g u w) {r : V} (hr : r ∈ N) {i : ℕ} (hi : i ≤ m) (o : Orth x (w i) r) : i = m := by
  have := h.least q h.hq r hr _ _ (h.path.steps hi) o
  omega

/-- No positive root is reached. -/
theorem no_root (h : Shortest x p a b S P N d q q' m g u w) {i : ℕ} (hi : i < m) : w (i + 1) ∉ P := by
  intro hr
  have s := h.path.from_to (i := i + 1) (Steps.zero (q := w (i + 1))) (m - (i + 1)) (by omega)
  rw [show i + 1 + (m - (i + 1)) = m by omega] at s
  have := h.least _ hr q' h.hq' _ _ s h.path.stop
  omega

/-- No negative root is excluded. -/
theorem no_root' (h : Shortest x p a b S P N d q q' m g u w) {i : ℕ} (hi : i < m) : u i ∉ N := fun hr => by
  have := h.root_last hr hi.le (h.path.next i hi)
  omega

theorem w_inj (h : Shortest x p a b S P N d q q' m g u w) {i j : ℕ} (hij : i < j) (hj : j ≤ m) : w i ≠ w j := by
  intro e
  have s := h.path.from_to (i := j) (e ▸ h.path.steps (by omega : i ≤ m)) (m - j) (by omega)
  rw [show j + (m - j) = m by omega] at s
  have := h.least q h.hq q' h.hq' _ _ s h.path.stop
  omega

/-- The other member of a pair is determined. -/
theorem _root_.SixNeighbours.partner (hx : IsRays x) (hp : p ≠ 0) {g g' u w w' : V} (h : Pair x p S g u w) (h' : Pair x p S g' u w') :
    g = g' ∧ w = w' := by
  have e := foot_unique hx hp h.au h.hor h'.hor h.gu h'.gu
  subst e
  exact ⟨rfl, common_unique hx (orth_ne hx h.gu) h.gw h.uw h'.gw h'.uw⟩

theorem u_inj (h : Shortest x p a b S P N d q q' m g u w) (hx : IsRays x) (hp : p ≠ 0) {i j : ℕ} (hij : i < j) (hj : j < m) : u i ≠ u j := by
  intro e
  have := (partner hx hp (h.path.pair i (by omega)) (e ▸ h.path.pair j hj)).2
  exact h.w_inj (i := i + 1) (j := j + 1) (by omega) (by omega) this

/-- **The lines change at every step.** -/
theorem turn (h : Shortest x p a b S P N d q q' m g u w) (hx : IsRays x) {i : ℕ} (hi : i + 1 < m) : g i ≠ g (i + 1) := by
  intro e
  have P1 := h.path.pair i (by omega)
  have P2 := h.path.pair (i + 1) hi
  have o := h.path.next (i + 1) hi
  rw [← e] at P2
  exact h.w_inj (i := i + 1) (j := i + 1 + 1) (by omega) (by omega)
    (common_unique hx (orth_ne hx P2.gu) P1.gw (osymm o) P2.gw P2.uw)

/-- The first line is not that of the root `q`. -/
theorem turn_first (h : Shortest x p a b S P N d q q' m g u w) (hx : IsRays x) (hm : 0 < m) : ¬Orth x (g 0) q := by
  intro o'
  have P2 := h.path.pair 0 hm
  have o := h.path.next 0 hm
  have e : w 0 = w (0 + 1) := common_unique hx (orth_ne hx P2.gu) (by rw [h.path.start]; exact o') (osymm o) P2.gw P2.uw
  exact h.w_inj (i := 0) (j := 1) (by omega) (by omega) e

/-- The last line is not that of the root `q'`. -/
theorem turn_last (h : Shortest x p a b S P N d q q' m g u w) (hx : IsRays x) {i : ℕ} (hi : i + 1 = m) : ¬Orth x (g i) q' := by
  intro o'
  have P2 := h.path.pair i (by omega)
  have o := h.path.stop
  rw [← hi] at o
  have e : q' = u i := common_unique hx (orth_ne hx P2.gw) o' o P2.gu (osymm P2.uw)
  exact h.no_root' (i := i) (by omega) (e ▸ h.hq')

/-- `w` and `u` lie on different sides. -/
theorem w_ne_u (h : Shortest x p a b S P N d q q' m g u w) (hx : IsRays x) (hp : p ≠ 0) (hd : ∀ g, Horizontal x p g → g ∉ S → d g ≠ 0)
    {i j : ℕ} (hi : i < m) (hj : j < m) : w (i + 1) ≠ u j := by
  intro e
  have P1 := h.path.pair i hi
  have P2 := h.path.pair j hj
  obtain ⟨t, t0, ht⟩ := h.pos i hi
  obtain ⟨s, s0, hs⟩ := h.neg j hj
  have eg := foot_unique hx hp P1.aw P1.hor P2.hor P1.gw (by rw [e]; exact P2.gu)
  rw [e, hs, eg] at ht
  have E0 := dot_self_pos (hd _ P2.hor P2.free)
  have := congrArg (fun z => dot z (d (g j))) ht
  simp only [← neg_smul, dot_smul] at this
  nlinarith

/-- The rays of the pairs. -/
noncomputable def rays (m : ℕ) (u w : ℕ → V) : Finset V := (Finset.range m).image u ∪ (Finset.range m).image fun i => w (i + 1)

theorem mem_rays {r : V} : r ∈ rays m u w ↔ (∃ i < m, u i = r) ∨ ∃ i < m, w (i + 1) = r := by simp [rays]

/-- **`m` pairs on a shortest path have `2m` different rays.** -/
theorem card_rays (h : Shortest x p a b S P N d q q' m g u w) (hx : IsRays x) (hp : p ≠ 0)
    (hd : ∀ g, Horizontal x p g → g ∉ S → d g ≠ 0) : (rays m u w).card = 2 * m := by
  have inj : ∀ f : ℕ → V, (∀ i j, i < j → j < m → f i ≠ f j) → ((Finset.range m).image f).card = m := by
    intro f hf
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with c | c | c
    · exact absurd e (hf i j c hj)
    · exact c
    · exact absurd e.symm (hf j i c hi)
  unfold rays
  rw [Finset.card_union_of_disjoint, inj u fun i j c hj => h.u_inj hx hp c hj,
    inj (fun i => w (i + 1)) fun i j c hj => h.w_inj (by omega) (by omega)]
  · omega
  · refine Finset.disjoint_left.2 fun r h1 h2 => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h2
    exact h.w_ne_u hx hp hd (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) e

/-- **Section 2, the count**: if only the first pair may contain a ray of `B`, and at most one, then there are at least `|B| + 2m - 1` rays. -/
theorem count [Fintype V] (h : Shortest x p a b S P N d q q' m g u w) (hx : IsRays x) (hp : p ≠ 0)
    (hd : ∀ g, Horizontal x p g → g ∉ S → d g ≠ 0) {B : Finset V} (h1 : ∀ i < m, w (i + 1) ∉ B) (h2 : ∀ i < m, u i ∈ B → i = 0) :
    B.card + 2 * m ≤ Fintype.card V + 1 := by
  have c := h.card_rays hx hp hd
  have k : (B ∩ rays m u w).card ≤ 1 := by
    refine Finset.card_le_one.2 fun r hr r' hr' => ?_
    have go : ∀ r ∈ B ∩ rays m u w, r = u 0 := by
      intro r hr
      obtain ⟨b, hr⟩ := Finset.mem_inter.1 hr
      rcases mem_rays.1 hr with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · rw [h2 i hi b]
      · exact absurd b (h1 i hi)
    rw [go r hr, go r' hr']
  have := Finset.card_union_add_card_inter B (rays m u w)
  have := Finset.card_le_univ (B ∪ rays m u w)
  omega

end Shortest

end SixNeighbours
