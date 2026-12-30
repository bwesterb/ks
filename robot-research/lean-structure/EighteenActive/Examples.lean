import EighteenActive.Main
import SeventeenActive.Examples

/-! # Controls: a selection exists, for a GHZ proof on sixteen active rays -/

open scoped InnerProductSpace
open TriangleRules FifteenActive SeventeenActive

namespace EighteenActive

/-- From the conditions of `SeventeenActive.Zero` (used there for exact coordinates) to a selection. -/
theorem selection_of_zero {X : ℕ → E} {p : E} {N : ℕ} {S K : Finset ℕ}
    (h : Zero X p (Finset.range N) S K)
    (hn : ∀ i < N, ∀ j < N, i ≠ j → ∀ r : ℝ, X j ≠ r • X i) :
    Selection (fun i : Fin N => X i) p {i | (i : ℕ) ∈ S} := by
  have act : ∀ i < N, ⟪X i, p⟫_ℝ ≠ 0 := fun i hi => h.active i (Finset.mem_range.2 hi)
  have ne : ∀ i < N, X i ≠ 0 := fun i hi e => act i hi (by rw [e, inner_zero_left])
  -- the third ray of an outside pair
  have third : ∀ b d : Fin N, SpanPair (fun i : Fin N => X i) p b d → (b : ℕ) ∉ S → (d : ℕ) ∉ S →
      ∀ u : E, u ≠ 0 → ⟪u, X b⟫_ℝ = 0 → ⟪u, X d⟫_ℝ = 0 → ∃ k ∈ K, Dir u (X k) := by
    intro b d hs hb hd u hu ub ud
    rcases h.cover b (Finset.mem_range.2 b.2) d (Finset.mem_range.2 d.2) hs.2.2.1 with e | e | ⟨k, hk, k1, k2⟩
    · exact absurd e hb
    · exact absurd e hd
    · have hor : ⟪X k, p⟫_ℝ = 0 := hs.hor k1 k2
      rcases hk with hk | hk
      · exact absurd hor (h.active k (h.sub hk))
      · exact ⟨k, hk, dir_perp (ne b b.2) (ne d d.2) hs.2.2.1 hu (h.ne k hk) ub ud k1 k2⟩
  refine ⟨fun a ha => ⟨act a a.2, fun r e => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- a ray of `S` is not on the line of `p`: the state has a direction at a right angle to both
    obtain ⟨u, hu, u1, u2⟩ : ∃ u : E, u ≠ 0 ∧ ⟪u, p⟫_ℝ = 0 ∧ ⟪u, X a⟫_ℝ = 0 := by
      have : ∃ u : E, u ≠ 0 ∧ ⟪p, u⟫_ℝ = 0 := by
        have h1 : (ℝ ∙ p)ᗮ ≠ ⊥ := by
          intro h2
          have h3 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ p)
          rw [h2, finrank_bot, finrank_span_singleton h.state, finrank_euclideanSpace] at h3
          simp at h3
        obtain ⟨u, hu, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
        exact ⟨u, h0, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hu⟩
      obtain ⟨u, h0, h1⟩ := this
      refine ⟨u, h0, symm0 h1, ?_⟩
      have e : X a = r • p := e
      rw [e, real_inner_smul_right, symm0 h1, mul_zero]
    -- then every direction at a right angle to `p` is forbidden, also two at a right angle
    obtain ⟨w, hw, w1, w2⟩ : ∃ w : E, w ≠ 0 ∧ ⟪w, p⟫_ℝ = 0 ∧ ⟪w, u⟫_ℝ = 0 := by
      refine ⟨!₂[u 1 * p 2 - u 2 * p 1, u 2 * p 0 - u 0 * p 2, u 0 * p 1 - u 1 * p 0], ?_, ?_, ?_⟩
      · intro h0
        have hs : ⟪u, p⟫_ℝ = u 0 * p 0 + u 1 * p 1 + u 2 * p 2 := inner_eq_dot u p
        rw [u1] at hs
        have a0 : u 1 * p 2 - u 2 * p 1 = 0 := by simpa using congrFun (congrArg WithLp.ofLp h0) 0
        have a1 : u 2 * p 0 - u 0 * p 2 = 0 := by simpa using congrFun (congrArg WithLp.ofLp h0) 1
        have a2 : u 0 * p 1 - u 1 * p 0 = 0 := by simpa using congrFun (congrArg WithLp.ofLp h0) 2
        have nu : ⟪u, u⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hu
        have np : ⟪p, p⟫_ℝ ≠ 0 := inner_self_ne_zero.2 h.state
        apply mul_ne_zero nu np
        have e1 : ⟪u, u⟫_ℝ = u 0 * u 0 + u 1 * u 1 + u 2 * u 2 := inner_eq_dot u u
        have e2 : ⟪p, p⟫_ℝ = p 0 * p 0 + p 1 * p 1 + p 2 * p 2 := inner_eq_dot p p
        rw [e1, e2]
        linear_combination (u 1 * p 2 - u 2 * p 1) * a0 + (u 2 * p 0 - u 0 * p 2) * a1 +
          (u 0 * p 1 - u 1 * p 0) * a2 - (u 0 * p 0 + u 1 * p 1 + u 2 * p 2) * hs
      · rw [inner_eq_dot]; simp [dot]; ring
      · rw [inner_eq_dot]; simp [dot]; ring
    have w3 : ⟪w, X a⟫_ℝ = 0 := by
      have e : X a = r • p := e
      rw [e, real_inner_smul_right, w1, mul_zero]
    exact h.blocked a ha a ha w u hw hu w1 u1 w3 u2 w2
  · rintro t ⟨h3, ho⟩ hact
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
    have o1 := ho a (by simp) b (by simp) hab
    have o2 := ho a (by simp) c (by simp) hac
    have o3 := ho b (by simp) c (by simp) hbc
    rcases h.cover a (Finset.mem_range.2 a.2) b (Finset.mem_range.2 b.2) o1 with e | e | ⟨k, hk, k1, k2⟩
    · exact ⟨a, by simp, e⟩
    · exact ⟨b, by simp, e⟩
    · have hk0 : X k ≠ 0 := by
        rcases hk with hk | hk
        · intro e; exact h.active k (h.sub hk) (by rw [e, inner_zero_left])
        · exact h.ne k hk
      have d : Dir (X c) (X k) := dir_perp (ne a a.2) (ne b b.2) o1 (ne c c.2) hk0 (symm0 o2) (symm0 o3) k1 k2
      rcases hk with hk | hk
      · refine ⟨c, by simp, ?_⟩
        have : (c : ℕ) = k := by
          by_contra hne
          obtain ⟨r, -, e⟩ := d
          exact hn k (Finset.mem_range.1 (h.sub hk)) c c.2 (Ne.symm hne) r e
        simpa [this] using hk
      · exact absurd ((d.zero_iff _).2 (h.hor k hk)) (act c c.2)
  · exact fun a ha b hb hab => h.ss a ha b hb fun e => hab (Fin.ext e)
  · exact fun a ha b hb _ u k hu hk up kp ua kb => h.blocked a ha b hb u k hu hk up kp ua kb
  · intro a ha b d hs hb hd u hu ub ud
    obtain ⟨k, hk, dk⟩ := third b d hs hb hd u hu ub ud
    rw [Ne, dk.zero_iff]; exact h.sk a ha k hk
  · intro b d b' d' hs hs' hb hd hb' hd' _ _ _ _ u w hu hw ub ud wb wd
    obtain ⟨k, hk, dk⟩ := third b d hs hb hd u hu ub ud
    obtain ⟨m, hm, dm⟩ := third b' d' hs' hb' hd' w hw wb wd
    rw [Ne, dk.inner dm]
    by_cases e : k = m
    · subst e; exact inner_self_ne_zero.2 (h.ne k hk)
    · exact h.kk k hk m hm e

/-- **A selection exists beside a contradiction with the state at 1**: the second graph (sixteen active
rays, a GHZ proof) has the selection `{0, 3, 9, 12, 15}`.  So the conditions of `Selection` can be met by
a proof, and a proof on active rays alone is no obstacle to a colouring with the state at 0. -/
theorem second_graph_selection : ∃ (y : Fin 16 → E) (p : E) (C : Set (Finset (Fin 16))),
    IsGHZ y p C ∧ (∀ w, Active y p w) ∧ ∃ S, Selection y p S := by
  obtain ⟨y, p, hg, ha, -, -, hP⟩ := second_graph
  let z : ℕ → E := fun i => if h : i < 16 then y ⟨i, h⟩ else 0
  have ev : ∀ i : Fin 16, z i = y i := fun i => by simp [z]
  have hact : ∀ i ∈ Finset.range 16, ⟪z i, p⟫_ℝ ≠ 0 := fun i hi => by
    have hi := Finset.mem_range.1 hi
    rw [show z i = y ⟨i, hi⟩ from ev ⟨i, hi⟩]; exact (ha ⟨i, hi⟩).1
  obtain ⟨e, m, hG, hp, d⟩ := Placement16.rigid (z := z) hP hact
  have h : Zero (gr e) p (Finset.range 16) {0, 3, 9, 12, 15} {18, 19} :=
    goodG.zero (fun i hi => gr_ne hG hi) (fun i hi j hj => gr_zero hG hi hj)
      (by rw [hp]; exact Dir.refl _)
  have hS : {0, 3, 9, 12, 15} ⊆ Finset.range 16 := by decide
  have h' : Zero (fun i => if i < 16 then z i else gr e i) p (Finset.range 16) {0, 3, 9, 12, 15} {18, 19} := by
    have dd : ∀ i, Dir (if i < 16 then z i else gr e i) (gr e i) := fun i => by
      split_ifs with hi
      · exact d i (Finset.mem_range.2 hi)
      · exact Dir.refl _
    refine ⟨h.state, h.sub, fun i hi => ?_, fun k hk => ?_, fun k hk => ?_, fun i hi j hj hij => ?_,
      fun i hi k hk => ?_, fun k hk m hm hkm => ?_, ?_, ?_⟩
    · rw [Ne, (dd i).zero_iff]; exact h.active i hi
    · exact (dd k).symm.ne (h.ne k hk)
    · rw [(dd k).zero_iff]; exact h.hor k hk
    · rw [Ne, (dd i).inner (dd j)]; exact h.ss i hi j hj hij
    · rw [Ne, (dd k).inner (dd i)]; exact h.sk i hi k hk
    · rw [Ne, (dd k).inner (dd m)]; exact h.kk k hk m hm hkm
    · intro i hi j hj a b ha hb ap bp ai bj
      exact h.blocked i hi j hj a b ha hb ap bp (((Dir.refl a).inner (dd i)).1 ai)
        (((Dir.refl b).inner (dd j)).1 bj)
    · intro i hi j hj hij
      rcases h.cover i hi j hj (((dd i).inner (dd j)).1 hij) with g | g | ⟨k, hk, k1, k2⟩
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr ⟨k, hk, ((dd k).inner (dd i)).2 k1, ((dd k).inner (dd j)).2 k2⟩)
  have hf : (fun i : Fin 16 => (fun i => if i < 16 then z i else gr e i) (i : ℕ)) = y := by
    funext i; simp [ev i]
  have hsel := selection_of_zero (N := 16) h' (fun i hi j hj hij r => by
    simp only [hi, hj, ite_true]
    rw [show z i = y ⟨i, hi⟩ from ev ⟨i, hi⟩, show z j = y ⟨j, hj⟩ from ev ⟨j, hj⟩]
    exact hg.not_parallel _ _ (fun e => hij (congrArg Fin.val e)) r)
  rw [hf] at hsel
  exact ⟨y, p, ctx16, hg, ha, _, hsel⟩

end EighteenActive
