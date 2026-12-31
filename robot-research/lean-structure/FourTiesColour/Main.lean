import FourTiesColour.Count
import WeightedWinners.Main

/-! # The statements of `Statement.lean` -/

open Classical TriangleRules

namespace FourTiesColour

/-- **The theorem of 043c from the local bounds.** -/
theorem noSystem_of (H : LocalBounds) : NoSystem := fun _ h _ _ hP => by
  have S := WeightedWinners.sys_of_pieces h hP
  exact not_left S (left_of S (total_int S h H))

theorem hasColouring_of (H : LocalBounds) : HasColouring := by
  intro V _ x hx L W hP
  by_contra hn
  push Not at hn
  refine noSystem_of H x ⟨hx.ne_zero, hx.not_parallel, fun c hc => ?_⟩ L W hP
  obtain ⟨t, ht, h⟩ := hn c fun v hv u hu a => hc v hv u hu a.1 a.2
  have ht := (SimpleGraph.mem_cliqueFinset_iff.1 ht)
  obtain ⟨u, v, w, h1, h2, h3, rfl⟩ := Finset.card_eq_three.1 ht.card_eq
  have o : ∀ a ∈ ({u, v, w} : Finset V), ∀ b ∈ ({u, v, w} : Finset V), a ≠ b → inner ℝ (x a) (x b) = 0 :=
    fun a ha b hb hab => (ht.isClique ha hb hab).2
  exact ⟨u, v, w, h1, h2, h3, o u (by simp) v (by simp) h1, o u (by simp) w (by simp) h2, o v (by simp) w (by simp) h3,
    h u (by simp), h v (by simp), h w (by simp)⟩

theorem notThreeLoose_of (H : LocalBounds) : NotThreeLoose := by
  intro V _ x h hn hT hl
  obtain ⟨b, L, W, hP, hb⟩ := ThreeLoose.pieces_of_count h hl (by omega)
  obtain rfl : b = 4 := by omega
  exact noSystem_of H x h.ks L W hP

end FourTiesColour
