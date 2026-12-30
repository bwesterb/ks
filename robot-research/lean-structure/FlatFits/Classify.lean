import FlatFits.Table

/-!
# The classification of math-model 022, with the computer enumeration as an explicit hypothesis

`EnumerationComplete` is the statement that the list of cores is complete.  It is NOT proved here; it
is the only thing missing.
-/

open scoped InnerProductSpace
open TriangleRules SimpleGraph Finset

namespace FlatFits

variable {V : Type*}

/-- **Not proved here**: the enumeration of math-model 022 is complete.  Every connected flat system
in which each base shares rays with at least two others, without short rings of bases and with at
most 13 shared rays, contains an obstruction or is one of the 97 + 1 listed cores. -/
def EnumerationComplete : Prop :=
  ∀ (V : Type) (C : Finset (Finset V)), C.Nonempty → Linear C → Flat C →
    NoShortRing (baseGraph C) → MinTwo C → Connected C → sharedCount C ≤ 13 →
    HasObstruction (baseGraph C) ∨ (∃ c ∈ cores, IsCopyOf C c.1 c.2.1) ∨ IsCopyOf C 18 rootCore

theorem Flat.mono {S T : Finset (Finset V)} (h : Flat T) (hS : S ⊆ T) : Flat S :=
  fun v s hs t ht u hu => h v s (hS hs) t (hS ht) u (hS hu)

/-- The graph of bases of a part. -/
def partCopy {S T : Finset (Finset V)} (hS : S ⊆ T) : Copy (baseGraph S) (baseGraph T) :=
  ⟨⟨fun s => ⟨s.1, hS s.2⟩, fun {_ _} h => ⟨fun q => h.1 (Subtype.ext (congrArg (fun t => t.1) q)), h.2⟩⟩,
    fun _ _ q => Subtype.ext (congrArg (fun t => t.1) q)⟩

theorem NoShortRing.of_copy {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B} (h : NoShortRing H)
    (f : Copy G H) : NoShortRing G where
  three _ _ _ h1 h2 h3 := h.three _ _ _ (f.toHom.map_adj h1) (f.toHom.map_adj h2) (f.toHom.map_adj h3)
  four _ _ hab _ _ h1 h2 h3 h4 := f.injective (h.four _ _ (fun q => hab (f.injective q)) _ _
    (f.toHom.map_adj h1) (f.toHom.map_adj h2) (f.toHom.map_adj h3) (f.toHom.map_adj h4))

theorem HasObstruction.mono {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (h : HasObstruction G) (f : G ⊑ H) : HasObstruction H :=
  h.imp (·.trans f) (Or.imp (·.trans f) (Or.imp (·.trans f) (·.trans f)))

theorem sharedCount_mono {S T : Finset (Finset V)} (hS : S ⊆ T) : sharedCount S ≤ sharedCount T := by
  classical
  refine card_le_card fun v hv => ?_
  rw [mem_filter] at hv ⊢
  exact ⟨biUnion_subset_biUnion_of_subset_left id hS hv.1,
    hv.2.trans_le (card_le_card (filter_subset_filter _ hS))⟩

theorem Places.linear {x : V → E} {T : Finset (Finset V)} (h : Places x T) : Linear T where
  three t ht := (h.bases t ht).1
  share s hs t ht hst u v us ut vs vt := by
    by_contra huv; exact hst (h.share hs ht huv us vs ut vt)

/-- **Sufficiency, given the enumeration** (math-model 022). -/
theorem faithful_of_enumeration (hE : EnumerationComplete) {V : Type} {T : Finset (Finset V)}
    (hL : Linear T) (hF : Flat T) (hc : ∀ v, Covered T v) (h13 : sharedCount T ≤ 13)
    (hR : NoShortRing (baseGraph T)) (hO : ¬HasObstruction (baseGraph T)) :
    ∃ x : V → E, Faithful x T := by
  obtain ⟨x, hx⟩ := placement_of_cores hL fun C hC hne h2 h1 => by
    have copyPlaced : ∀ {n : ℕ} {ts : List (ℕ × ℕ × ℕ)}, IsCopyOf C n ts →
        (∀ _ : NeZero n, ∃ x : Fin n → E, Faithful x (triples n ts)) → ∃ x, FaithfulOn x C := by
      rintro n ts ⟨h0, e, rfl⟩ hp
      obtain ⟨x, hx⟩ := hp h0
      exact hx.faithfulOn.map e
    rcases hE V C hne (hL.mono hC) (hF.mono hC) (hR.of_copy (partCopy hC)) h2 h1
      ((sharedCount_mono hC).trans h13) with h | ⟨c, hcc, h⟩ | h
    · exact absurd (h.mono ⟨partCopy hC⟩) hO
    · exact copyPlaced h fun _ => by
        obtain ⟨_, -, hx⟩ := placed_cores.2 c hcc; exact hx
    · exact copyPlaced h fun _ => placed_root.2
  exact ⟨x, hx.faithful hL.three hc⟩

/-- **The classification, given the enumeration** (math-model 022).  A flat system of triples with at
most 13 shared rays, every ray in a triple: it has a placement in space iff its graph of bases has no
ring of three or four and contains none of A, B, C, D; and then it has a faithful one. -/
theorem classification_of_enumeration (hE : EnumerationComplete) {V : Type} {T : Finset (Finset V)}
    (hL : Linear T) (hF : Flat T) (hc : ∀ v, Covered T v) (h13 : sharedCount T ≤ 13) :
    ((∃ x : V → E, Places x T) ↔ NoShortRing (baseGraph T) ∧ ¬HasObstruction (baseGraph T)) ∧
    ((∃ x : V → E, Places x T) → ∃ x : V → E, Faithful x T) := by
  have h1 : (∃ x : V → E, Places x T) → NoShortRing (baseGraph T) ∧ ¬HasObstruction (baseGraph T) :=
    fun ⟨x, hx⟩ => ⟨hx.noShortRing hF, fun h => no_flat_system hF h x hx⟩
  have h2 := faithful_of_enumeration hE hL hF hc h13
  exact ⟨⟨h1, fun h => (h2 h.1 h.2).imp fun _ k => k.toPlaces⟩, fun h => h2 (h1 h).1 (h1 h).2⟩

end FlatFits
