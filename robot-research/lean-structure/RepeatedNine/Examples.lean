import RepeatedNine.Main

/-!
# Controls

* `nine_met`: the assumptions `Nine` and `E < 31` can be met, without a hypothesis: nine bases on the 25 rays of section 5, with `E = 22`.
* `searches_met`: so one of the two search hypotheses speaks about a real example.
* `tables`: the two tables of the text; `loose_rays`: 6, 2, 2, 2 loose rays.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks NineContacts ExtremeEights Finset

namespace RepeatedNine

theorem nine_met : ∃ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Nine x e ∧ (contacts x e).card = 22 ∧ (old e).card = 25 := by
  obtain ⟨V, x, q, r, g⟩ := exceptional_exists
  obtain ⟨e, h1, h2, h3⟩ := nine_of r g
  refine ⟨V, x, e, h1, h2.trans (by decide +kernel), ?_⟩
  rw [h3, card_image_of_injective _ g.inj, card_univ, Fintype.card_fin, size555]

theorem searches_met : ∃ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Nine x e ∧ (contacts x e).card < 31 ∧ (ThreePairs x e ∨ FromSix x e) := by
  obtain ⟨V, x, e, h, c, -⟩ := nine_met
  obtain ⟨g, hg, k⟩ := twoSources V x e h
  exact ⟨V, x, fun i => e (g i), h.order hg, by rw [contacts_order hg, c]; norm_num, k⟩

theorem tables : ([22, 23, 24, 25, 26].map (fun n => (rows.filter fun r => r.1 == n).length) = [1, 17, 156, 325, 246]) ∧
    [14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].map (fun n => (rows.filter fun r => r.2.1 == n).length) = [1, 2, 26, 47, 45, 45, 61, 130, 84, 62, 106, 87, 49] := ⟨table_size, table_number⟩

theorem loose_rays : [28, 75, 84, 133].map (fun m => let r := rows.getD m (0, 0, 0, 0, 0); ((List.range r.1).filter fun i => lose r i).length) = [6, 2, 2, 2] := loose_count

end RepeatedNine
