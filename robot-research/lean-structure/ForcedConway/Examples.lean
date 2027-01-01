import ForcedConway.Main

/-!
# Controls

* `ck_isCK`, `ck_lists`: Conway and Kochen's rays themselves, with all the numbers of section 2.
* `attained`: the values 31 and 38 occur, so `Forced` speaks of something, and the entries for nine and ten bases on 31 rays are exact.
* `nineteen_met`: the nineteen positions are in Conway and Kochen's system: the premise of `NineteenFixed` can be met.
* `colouring_needed`: without "no colouring" `Forced` is false: the 25 rays of the nine bases alone.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks Finset

namespace ForcedConway

open Exchange.Examples

theorem ck_by : IsCKBy ck (Equiv.refl _) := ⟨LinearIsometryEquiv.refl ℝ E, fun v => ⟨1, one_ne_zero, by simp⟩⟩
theorem ck_isCK : IsCK ck := ⟨_, ck_by⟩
theorem ck_lists : KochenLists ck (Equiv.refl _) := main_lists ck_rays ck_by

theorem attained : SharpContacts.Attained 31 9 31 ∧ SharpContacts.Attained 31 10 38 :=
  ⟨⟨ck, b9 (del (ten.erase 2)), ck_isKS, b9_bases _, (b9_values _ (by simp [nines])).2.1⟩, ck, b10, ck_isKS, b10_bases, b10_values.2.1⟩

theorem nineteen_met : IsKS ck ∧ Function.Injective labels ∧ ∀ i j, dot (z (labels i)) (z (labels j)) = 0 → ⟪ck (labels i), ck (labels j)⟫_ℝ = 0 :=
  ⟨ck_isKS, by decide +kernel, fun _ _ h => ck_orth.2 h⟩

/-- **"No colouring" is needed**: the rays of nine bases with 31 pairs are fewer than 31. -/
theorem colouring_needed : ¬∀ (V : Type) [Fintype V] (x : V → E), RealRays x → Fintype.card V ≤ 31 → (∃ e : Fin 9 → Fin 3 → V, Bases x e ∧ (touching x e).card = 31) → IsCK x := fun h => by
  let e := b9 (del (ten.erase 2))
  let V := {v : Fin 31 // ∃ i a, e i a = v}
  have b : Bases ck e := b9_bases _
  have c : Fintype.card V ≤ 27 := by
    have : Function.Surjective fun p : Fin 9 × Fin 3 => (⟨e p.1 p.2, p.1, p.2, rfl⟩ : V) := fun ⟨v, i, a, k⟩ => ⟨(i, a), Subtype.ext k⟩
    simpa using Fintype.card_le_of_surjective _ this
  let d : Fin 9 → Fin 3 → V := fun i a => ⟨e i a, i, a, rfl⟩
  have b' : Bases (fun v : V => ck v.1) d :=
    { rays := ⟨fun v => ck_rays.1 v.1, fun v w n r => ck_rays.2 v.1 w.1 (fun k => n (Subtype.ext k)) r⟩
      inj := fun i a a' k => b.inj i (congrArg Subtype.val k)
      base := fun i a a' n => b.base i a a' n
      different := fun i j k => b.different (by
        ext v
        have : ∀ i, v ∈ StrongLinks.setOf e i ↔ ∃ w ∈ StrongLinks.setOf d i, w.1 = v := fun i => by
          simp only [StrongLinks.mem_setOf]
          exact ⟨fun ⟨a, k⟩ => ⟨d i a, ⟨a, rfl⟩, k⟩, fun ⟨w, ⟨a, k⟩, k'⟩ => ⟨a, by rw [← k', ← k]⟩⟩
        rw [this, this, k]) }
  have J : touching (fun v : V => ck v.1) d = touching ck e := by
    ext p; rw [mem_touching, mem_touching]
    have : Marked (fun v : V => ck v.1) d p.1 p.2 ↔ Marked ck e p.1 p.2 := by
      unfold Marked Share
      exact or_congr ⟨fun ⟨a, b, k⟩ => ⟨a, b, congrArg Subtype.val k⟩, fun ⟨a, b, k⟩ => ⟨a, b, Subtype.ext k⟩⟩ Iff.rfl
    rw [this]
  have := h V (fun v => ck v.1) b'.rays (by omega) ⟨d, b', by rw [J]; exact (b9_values _ (by simp [nines])).2.1⟩
  exact not_ck (by omega) this

end ForcedConway
