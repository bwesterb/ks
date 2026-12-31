import TwoRings.Incidence
import ThreeLoose.Forest
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# From cores to cycles and induced polygons

`core_iff_cycle`: a finite set of points contains a core iff the graph on it has a cycle.
`exists_polygon`: a core of the graph of rays and frames contains the rays of an induced polygon with at least five sides.
-/

open Classical Finset
open scoped InnerProductSpace
open SimpleGraph TriangleRules BowTies FrameRings

namespace TwoRings

/-! ### Cores and cycles -/

theorem degree_induce {W : Type*} {H : SimpleGraph W} (X : Finset W) (v : X) :
    (H.induce (X : Set W)).degree v = deg (tab H) X v := by
  rw [deg_tab, ← card_neighborFinset_eq_degree]
  refine card_bij (fun u _ => u.1) (fun u hu => ?_) (fun u _ w _ h => Subtype.ext h) fun p hp => ?_
  · rw [mem_neighborFinset] at hu
    exact mem_filter.2 ⟨u.2, hu⟩
  · rw [mem_filter] at hp
    exact ⟨⟨p, hp.1⟩, by rw [mem_neighborFinset]; exact hp.2, rfl⟩

theorem not_acyclic_of_degree {W : Type*} [Fintype W] [Nonempty W] {H : SimpleGraph W} (h : ∀ v, 2 ≤ H.degree v) : ¬H.IsAcyclic := by
  intro hH
  have h2 := H.sum_degrees_eq_twice_card_edges
  have h1 : H.edgeFinset.card + 1 ≤ Fintype.card W := by convert ThreeLoose.acyclic_card hH
  have h3 := card_nsmul_le_sum univ (fun v => H.degree v) 2 fun v _ => h v
  simp only [smul_eq_mul, card_univ] at h3
  omega

/-- The graph on a core has a cycle. -/
theorem IsCore.not_acyclic {W : Type*} {H : SimpleGraph W} {X : Finset W} (cX : IsCore (tab H) X) :
    ¬(H.induce (X : Set W)).IsAcyclic :=
  have : Nonempty (X : Set W) := cX.nonempty.to_subtype
  not_acyclic_of_degree fun v => (cX.two v.1 v.2).trans (degree_induce X v).ge

/-- A copy of the cycle graph gives a core. -/
theorem isCore_of_copy {W : Type*} {H : SimpleGraph W} {n : ℕ} (f : Fin (n + 3) → W) (hf : Function.Injective f)
    (h : ∀ i j, (cycleGraph (n + 3)).Adj i j → H.Adj (f i) (f j)) : IsCore (tab H) (univ.image f) := by
  refine ⟨⟨f 0, mem_image_of_mem f (mem_univ _)⟩, fun v hv => ?_⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 hv
  have h1 : (cycleGraph (n + 3)).Adj i (i + 1) := by rw [cycleGraph_adj]; simp
  have h2 : (cycleGraph (n + 3)).Adj i (i - 1) := by rw [cycleGraph_adj]; simp
  refine two_le_deg (mem_image_of_mem f (mem_univ (i + 1))) (mem_image_of_mem f (mem_univ (i - 1))) (fun e => ?_)
    (one_le_tab.2 (h _ _ h1)) (one_le_tab.2 (h _ _ h2))
  have e1 := hf e
  have e2 : (1 : Fin (n + 3)) + 1 = 0 := by
    have : i + 1 + 1 = i := by rw [e1]; simp
    simpa [add_assoc] using this
  have := congrArg Fin.val e2
  simp [Fin.val_add] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- **A set contains a core iff it contains a cycle.** -/
theorem core_iff_cycle {W : Type*} [Fintype W] {H : SimpleGraph W} (S : Set W) :
    (∃ X : Finset W, IsCore (tab H) X ∧ (X : Set W) ⊆ S) ↔ ¬(H.induce S).IsAcyclic := by
  constructor
  · rintro ⟨X, cX, hX⟩ h
    exact cX.not_acyclic (h.comap (induceHomOfLE H hX).toHom (induceHomOfLE H hX).injective)
  · intro h
    rw [isAcyclic_iff_free_cycleGraph] at h
    push Not at h
    obtain ⟨n, hn, h⟩ := h
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    obtain ⟨f⟩ := h
    refine ⟨_, isCore_of_copy (H := H) (fun i => (f i).1) (fun i j e => f.injective (Subtype.ext e)) fun i j k => f.toHom.map_adj k, ?_⟩
    intro w hw
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hw)
    exact (f i).2

/-! ### Induced polygons -/

/-- In a graph in which every point of the nonempty finite set `B` has exactly two neighbours in `B`, some of the points of `B` form an
induced cycle. -/
theorem exists_induced {V : Type} {G : SimpleGraph V} {B : Finset V} (hne : B.Nonempty)
    (h2 : ∀ v ∈ B, ∃ p q, p ≠ q ∧ ∀ w, w ∈ B ∧ G.Adj v w ↔ w = p ∨ w = q) :
    ∃ n, 3 ≤ n ∧ ∃ e : cycleGraph n ↪g G, ∀ i, e i ∈ B := by
  have cB : IsCore (tab G) B := ⟨hne, fun v hv => by
    obtain ⟨p, q, hpq, h⟩ := h2 v hv
    have hp := (h p).2 (.inl rfl)
    have hq := (h q).2 (.inr rfl)
    exact two_le_deg hp.1 hq.1 hpq (one_le_tab.2 hp.2) (one_le_tab.2 hq.2)⟩
  have h := cB.not_acyclic
  rw [isAcyclic_iff_free_cycleGraph] at h
  push Not at h
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  obtain ⟨f⟩ := h
  have inj : Function.Injective fun i => (f i).1 := fun i j e => f.injective (Subtype.ext e)
  refine ⟨n + 3, hn, ⟨⟨fun i => (f i).1, inj⟩, fun {i j} => ⟨fun k => ?_, fun k => f.toHom.map_adj k⟩⟩, fun i => (f i).2⟩
  -- a neighbour of `f i` in `B` is `f (i + 1)` or `f (i - 1)`
  have k : G.Adj (f i).1 (f j).1 := k
  obtain ⟨p, q, hpq, h⟩ := h2 _ (f i).2
  have h1 : (cycleGraph (n + 3)).Adj i (i + 1) := by rw [cycleGraph_adj]; simp
  have h3 : (cycleGraph (n + 3)).Adj i (i - 1) := by rw [cycleGraph_adj]; simp
  have a1 := (h (f (i + 1)).1).1 ⟨(f (i + 1)).2, f.toHom.map_adj h1⟩
  have a2 := (h (f (i - 1)).1).1 ⟨(f (i - 1)).2, f.toHom.map_adj h3⟩
  have a3 := (h (f j).1).1 ⟨(f j).2, k⟩
  have ne : (f (i + 1)).1 ≠ (f (i - 1)).1 := fun e => by
    have e1 := inj e
    have e2 : (1 : Fin (n + 3)) + 1 = 0 := by
      have : i + 1 + 1 = i := by rw [e1]; simp
      simpa [add_assoc] using this
    have := congrArg Fin.val e2
    simp [Fin.val_add] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  have : (f j).1 = (f (i + 1)).1 ∨ (f j).1 = (f (i - 1)).1 := by
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3 <;> simp_all
  rcases this with e | e
  · rw [inj e]; exact h1
  · rw [inj e]; exact h3

section graph
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- **A core of the graph of rays and frames contains the rays of an induced polygon.**  `hc`: two different frames have at most one
ray in common. -/
theorem exists_polygon (hc : ∀ F F' : Frame G, F ≠ F' → ∀ v w, v ∈ F → v ∈ F' → w ∈ F → w ∈ F' → v = w)
    {X : Finset (V ⊕ Frame G)} (cX : IsCore (tab (rayFrameGraph G)) X) :
    ∃ n, 4 ≤ n ∧ ∃ e : cycleGraph n ↪g G, ∀ i, .inl (e i) ∈ X := by
  -- a smallest core with rays from `X`; its frames need not be in `X`
  obtain ⟨C, hC, hmin⟩ := exists_min_image ({Y | IsCore (tab (rayFrameGraph G)) Y ∧ ∀ v, .inl v ∈ Y → .inl v ∈ X} : Finset (Finset (V ⊕ Frame G)))
    card ⟨X, by simp [cX]⟩
  simp only [mem_filter, mem_univ, true_and] at hC hmin
  obtain ⟨cC, CX⟩ := hC
  have dC := min_core_deg (tab_symm (rayFrameGraph G)) cC (fun Y hY cY => hmin Y ⟨cY, fun v hv => CX v (hY hv)⟩) (tab_loop _)
    fun a b => by unfold tab; split_ifs <;> omega
  -- a frame of `C` has exactly two rays in `C`
  have two : ∀ F : Frame G, .inr F ∈ C → {v ∈ F.1 | .inl v ∈ C}.card = 2 := fun F hF => by rw [← deg_frame]; exact dC _ hF
  -- the frames of `C` at a ray of `C`
  have fr : ∀ v, .inl v ∈ C → ∃ F F' : Frame G, F ≠ F' ∧ .inr F ∈ C ∧ .inr F' ∈ C ∧ v ∈ F ∧ v ∈ F' ∧ ∀ D : Frame G, .inr D ∈ C → v ∈ D →
      D = F ∨ D = F' := by
    intro v hv
    have h := dC _ hv
    rw [deg_tab] at h
    obtain ⟨p, q, hpq, e⟩ := card_eq_two.1 h
    have hp : p ∈ ({p, q} : Finset (V ⊕ Frame G)) := by simp
    have hq : q ∈ ({p, q} : Finset (V ⊕ Frame G)) := by simp
    rw [← e, mem_filter] at hp hq
    rcases p with p | F
    · exact hp.2.elim
    rcases q with q | F'
    · exact hq.2.elim
    refine ⟨F, F', fun k => hpq (by rw [k]), hp.1, hq.1, hp.2, hq.2, fun D hD hvD => ?_⟩
    have : (.inr D : V ⊕ Frame G) ∈ ({.inr F, .inr F'} : Finset (V ⊕ Frame G)) := by rw [← e, mem_filter]; exact ⟨hD, hvD⟩
    simpa using this
  -- a frame with two rays in `C` is in `C`: otherwise there is a smaller core
  have inC : ∀ D : Frame G, ∀ a b, a ≠ b → a ∈ D → b ∈ D → .inl a ∈ C → .inl b ∈ C → .inr D ∈ C := by
    intro D a b hab haD hbD ha hb
    by_contra hD
    -- a ray of `C` that is not in `D`, with a frame of `C`; or `a`, `b` are the only rays
    have key : ∀ v, .inl v ∈ C → (v ∈ D → 3 ≤ deg (tab (rayFrameGraph G)) C (.inr D)) → False := by
      intro v hv h3
      obtain ⟨F, -, -, hF, -, hvF, -, -⟩ := fr v hv
      have k2 : 2 ≤ deg (tab (rayFrameGraph G)) C (.inr D) :=
        two_le_deg ha hb (fun e => hab (Sum.inl_injective e)) (one_le_tab.2 (show (rayFrameGraph G).Adj (.inr D) (.inl a) from haD))
          (one_le_tab.2 (show (rayFrameGraph G).Adj (.inr D) (.inl b) from hbD))
      obtain ⟨Y, cY, hlt, hY⟩ := core_exchange (tab_symm (rayFrameGraph G)) (tab_loop _) dC hD hv hF (by simp) (by
        have h1 : tab (rayFrameGraph G) (.inl v) (.inr F) = 1 := by simp [tab, show (rayFrameGraph G).Adj (.inl v) (.inr F) from hvF]
        have h2 : tab (rayFrameGraph G) (.inr F) (.inr D) = 0 := by simp [tab, rayFrameGraph]
        rw [h1, h2]
        by_cases hvD : v ∈ D
        · have : tab (rayFrameGraph G) (.inl v) (.inr D) ≤ 1 := by unfold tab; split_ifs <;> omega
          have := h3 hvD
          omega
        · have : tab (rayFrameGraph G) (.inl v) (.inr D) = 0 := by
            simp [tab, show ¬(rayFrameGraph G).Adj (.inl v) (.inr D) from hvD]
          omega)
      have := hmin Y ⟨cY, fun w hw => CX w ((hY _ hw).resolve_left (by simp))⟩
      omega
    obtain ⟨F, F', hne, hF, hF', haF, haF', -⟩ := fr a ha
    obtain ⟨c, hcF, hca, hcC⟩ : ∃ c ∈ F, c ≠ a ∧ .inl c ∈ C := by
      obtain ⟨c, hc, hca⟩ := exists_mem_ne (by rw [two F hF]; omega) a
      rw [mem_filter] at hc
      exact ⟨c, hc.1, hca, hc.2⟩
    obtain ⟨d, hdF, hda, hdC⟩ : ∃ c ∈ F', c ≠ a ∧ .inl c ∈ C := by
      obtain ⟨c, hc, hca⟩ := exists_mem_ne (by rw [two F' hF']; omega) a
      rw [mem_filter] at hc
      exact ⟨c, hc.1, hca, hc.2⟩
    have hcd : c ≠ d := fun e => hca (hc F F' hne c a hcF (e ▸ hdF) haF haF')
    have h3 : c ∈ D → d ∈ D → 3 ≤ deg (tab (rayFrameGraph G)) C (.inr D) := fun h h' => by
      rw [deg_frame]
      refine (card_eq_three.2 ⟨a, c, d, hca.symm, hda.symm, hcd, rfl⟩).ge.trans (card_le_card fun w hw => ?_)
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [mem_filter.2 ⟨haD, ha⟩, mem_filter.2 ⟨h, hcC⟩, mem_filter.2 ⟨h', hdC⟩]
    by_cases h : c ∈ D
    · by_cases h' : d ∈ D
      · exact key c hcC fun _ => h3 h h'
      · exact key d hdC fun k => (h' k).elim
    · exact key c hcC fun k => (h k).elim
  let B : Finset V := {v | .inl v ∈ C}
  have mB : ∀ v, v ∈ B ↔ .inl v ∈ C := fun v => by simp [B]
  have hB : B.Nonempty := by
    obtain ⟨p, hp⟩ := cC.nonempty
    rcases p with v | F
    · exact ⟨v, (mB v).2 hp⟩
    · obtain ⟨v, hv⟩ := card_pos.1 (by rw [two F hp]; omega : 0 < {v ∈ F.1 | .inl v ∈ C}.card)
      exact ⟨v, (mB v).2 (mem_filter.1 hv).2⟩
  -- a frame of `C` has besides `v` exactly one ray in `B`
  have mate : ∀ F : Frame G, .inr F ∈ C → ∀ v ∈ F, v ∈ B → ∃ w, w ≠ v ∧ w ∈ F ∧ w ∈ B ∧ ∀ u ∈ F, u ∈ B → u = v ∨ u = w := by
    intro F hF v hv hvB
    obtain ⟨p, q, hpq, e⟩ := card_eq_two.1 (two F hF)
    have me : ∀ u, u ∈ F ∧ u ∈ B ↔ u = p ∨ u = q := fun u => by
      have : u ∈ ({v ∈ F.1 | .inl v ∈ C} : Finset V) ↔ u ∈ ({p, q} : Finset V) := by rw [e]
      simpa [mB, mem_frame] using this
    have hp := (me p).2 (.inl rfl)
    have hq := (me q).2 (.inr rfl)
    rcases (me v).1 ⟨hv, hvB⟩ with rfl | rfl
    · exact ⟨q, hpq.symm, hq.1, hq.2, fun u h h' => (me u).1 ⟨h, h'⟩⟩
    · exact ⟨p, hpq, hp.1, hp.2, fun u h h' => ((me u).1 ⟨h, h'⟩).symm⟩
  obtain ⟨n, hn, e, he⟩ := exists_induced (G := G) hB fun v hv => by
    obtain ⟨F, F', hne, hF, hF', hvF, hvF', hall⟩ := fr v ((mB v).1 hv)
    obtain ⟨p, hpv, hpF, hpB, hp⟩ := mate F hF v hvF hv
    obtain ⟨q, hqv, hqF, hqB, hq⟩ := mate F' hF' v hvF' hv
    refine ⟨p, q, fun e => hpv (hc F F' hne p v hpF (e ▸ hqF) hvF hvF'), fun w => ⟨?_, ?_⟩⟩
    · rintro ⟨hwB, hvw⟩
      obtain ⟨D, h1, h2⟩ := exists_frame hvw
      rcases hall D (inC D v w hvw.ne h1 h2 ((mB v).1 hv) ((mB w).1 hwB)) h1 with rfl | rfl
      · exact .inl ((hp w h2 hwB).resolve_left hvw.ne')
      · exact .inr ((hq w h2 hwB).resolve_left hvw.ne')
    · rintro (rfl | rfl)
      exacts [⟨hpB, F.adj hvF hpF hpv.symm⟩, ⟨hqB, F'.adj hvF' hqF hqv.symm⟩]
  refine ⟨n, ?_, e, fun i => CX _ ((mB _).1 (he i))⟩
  -- not a triangle: its frame would have three rays in `C`
  by_contra h4
  obtain rfl : n = 3 := by omega
  have ad : ∀ i j : Fin 3, i ≠ j → G.Adj (e i) (e j) := fun i j hij => e.map_adj_iff.2 (by rw [cycleGraph_three_eq_top]; exact hij)
  let F : Frame G := ⟨{e 0, e 1, e 2}, .inl (is3Clique_iff.2 ⟨_, _, _, ad 0 1 (by decide), ad 0 2 (by decide), ad 1 2 (by decide), rfl⟩)⟩
  have m0 : e 0 ∈ F := mem_frame.2 (by simp [F])
  have m1 : e 1 ∈ F := mem_frame.2 (by simp [F])
  have m2 : e 2 ∈ F := mem_frame.2 (by simp [F])
  have hF := inC F (e 0) (e 1) (ad 0 1 (by decide)).ne m0 m1 ((mB _).1 (he 0)) ((mB _).1 (he 1))
  obtain ⟨w, -, -, -, h⟩ := mate F hF (e 0) m0 (he 0)
  have h1 := (h _ m1 (he 1)).resolve_left (ad 1 0 (by decide)).ne
  have h2 := (h _ m2 (he 2)).resolve_left (ad 2 0 (by decide)).ne
  exact (ad 1 2 (by decide)).ne (h1.trans h2.symm)

end graph

/-! ### Systems of rays -/

variable {V : Type} [Fintype V] {x : V → E}

/-- **Two disjoint induced polygons** with at least five sides, in the graph of right angles of a ray-critical system. -/
theorem two_polygons_of_critical (hx : OneCut.RayCritical x) :
    ∃ m n, 5 ≤ m ∧ 5 ≤ n ∧ ∃ (e : cycleGraph m ↪g orthGraph x) (f : cycleGraph n ↪g orthGraph x), ∀ i j, e i ≠ f j := by
  have hr := hx.ks.isRays
  obtain ⟨X, Y, cX, cY, hd⟩ := two_cores_of_critical hx
  have hc : ∀ F F' : Frame (orthGraph x), F ≠ F' → ∀ v w, v ∈ F → v ∈ F' → w ∈ F → w ∈ F' → v = w :=
    fun F F' h v w h1 h2 h3 h4 => common_unique hr h h1 h2 h3 h4
  have five : ∀ n, 4 ≤ n → (cycleGraph n ↪g orthGraph x) → 5 ≤ n := fun n hn e => by
    by_contra h5
    obtain rfl : n = 4 := by omega
    have ad : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → (orthGraph x).Adj (e i) (e j) := fun i j h => e.map_adj_iff.2 h
    exact OneCut.noSquare_orthGraph hr (e 0) (e 1) (e 2) (e 3) (fun h => absurd (e.injective h) (by decide))
      (fun h => absurd (e.injective h) (by decide)) (ad 0 1 (by rw [cycleGraph_adj]; decide)) (ad 1 2 (by rw [cycleGraph_adj]; decide))
      (ad 2 3 (by rw [cycleGraph_adj]; decide)) (ad 3 0 (by rw [cycleGraph_adj]; decide))
  obtain ⟨m, hm, e, he⟩ := exists_polygon hc cX
  obtain ⟨n, hn, f, hf⟩ := exists_polygon hc cY
  exact ⟨m, n, five m hm e, five n hn f, e, f, fun i j h => disjoint_left.1 hd (he i) (h ▸ hf j)⟩

end TwoRings
