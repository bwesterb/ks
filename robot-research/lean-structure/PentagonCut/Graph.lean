import PentagonCut.StatementTwelve
import PentagonCut.Eleven

/-!
# From a side of a cut to a finite graph

`U` is a set of rays that contains the pentagon; the graph of the right angles between the rays of `U` with the list of all its triangles.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace PentagonCut

variable {V : Type} {x : V → E} {c : Fin 5 → V} {U : Set V}

/-- The right angles inside `U`. -/
def inside (x : V → E) (U : Set V) : SimpleGraph {v // v ∈ U} := (orthGraph x).comap Subtype.val

/-- A list of sets of rays of `U` as a list of sets of rays. -/
def up (L : Finset (Finset {v // v ∈ U})) : Finset (Finset V) := L.map (Finset.mapEmbedding (Function.Embedding.subtype _)).toEmbedding

theorem mem_up {L : Finset (Finset {v // v ∈ U})} {t : Finset V} : t ∈ up L ↔ ∃ s ∈ L, s.map (Function.Embedding.subtype _) = t := by
  unfold up; simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]

theorem card_up (L : Finset (Finset {v // v ∈ U})) : (up L).card = L.card := Finset.card_map _

theorem mem_map_sub {s : Finset {v // v ∈ U}} {a : {v // v ∈ U}} : a.1 ∈ s.map (Function.Embedding.subtype _) ↔ a ∈ s := by
  simp

/-- Rows of the graph are rows of the rays. -/
theorem gRow_iff (hcU : ∀ i, c i ∈ U) (L : Finset (Finset {v // v ∈ U})) (S : Finset (Fin 5)) :
    GRow (inside x U) (fun i => ⟨c i, hcU i⟩) L S ↔ Row x c (up L) S := by
  constructor
  · rintro ⟨s, s1, s2, s3⟩
    refine ⟨Subtype.val '' s, ?_, fun t ht => ?_, fun i => ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne h
      exact s1 a ha b hb ⟨hne, h⟩
    · obtain ⟨r, hr, rfl⟩ := mem_up.1 ht
      obtain ⟨a, ha, has⟩ := s2 r hr
      exact ⟨a.1, mem_map_sub.2 ha, a, has, rfl⟩
    · rw [← s3 i]
      constructor
      · rintro ⟨a, ha, e⟩
        rwa [show a = ⟨c i, hcU i⟩ from Subtype.ext e] at ha
      · exact fun h => ⟨_, h, rfl⟩
  · rintro ⟨s, s1, s2, s3⟩
    refine ⟨{a | a.1 ∈ s}, fun a ha b hb h => s1 a.1 ha b.1 hb h.1 h.2, fun t ht => ?_, fun i => s3 i⟩
    obtain ⟨a, ha, has⟩ := s2 _ (mem_up.2 ⟨t, ht, rfl⟩)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    exact ⟨b, hb, has⟩

theorem mult_up (L : Finset (Finset {v // v ∈ U})) (v : {v // v ∈ U}) : mult (up L) v.1 = mult L v := by
  classical
  unfold mult
  refine (Finset.card_bij (fun t _ => t.map (Function.Embedding.subtype _)) (fun t ht => ?_) (fun s _ t _ h => Finset.map_injective _ h)
    fun t ht => ?_).symm
  · simp only [Finset.mem_filter] at ht ⊢
    exact ⟨mem_up.2 ⟨t, ht.1, rfl⟩, mem_map_sub.2 ht.2⟩
  · simp only [Finset.mem_filter] at ht
    obtain ⟨s, hs, rfl⟩ := mem_up.1 ht.1
    exact ⟨s, by simp only [Finset.mem_filter]; exact ⟨hs, mem_map_sub.1 ht.2⟩, rfl⟩

theorem edge_up (hcU : ∀ i, c i ∈ U) (L : Finset (Finset {v // v ∈ U})) (i : Fin 5) :
    EdgeIn (fun i => (⟨c i, hcU i⟩ : {v // v ∈ U})) L i ↔ EdgeIn c (up L) i := by
  constructor
  · rintro ⟨t, ht, h1, h2⟩
    exact ⟨_, mem_up.2 ⟨t, ht, rfl⟩, mem_map_sub.2 h1, mem_map_sub.2 h2⟩
  · rintro ⟨t, ht, h1, h2⟩
    obtain ⟨s, hs, rfl⟩ := mem_up.1 ht
    exact ⟨s, hs, mem_map_sub (a := ⟨c i, hcU i⟩).1 h1, mem_map_sub (a := ⟨c (i + 1), hcU _⟩).1 h2⟩

theorem clique_up {t : Finset {v // v ∈ U}} : (inside x U).IsNClique 3 t ↔ IsBase x (t.map (Function.Embedding.subtype _)) := by
  classical
  unfold IsBase
  rw [SimpleGraph.isNClique_iff, SimpleGraph.isNClique_iff, Finset.card_map]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · intro a ha b hb hne
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
    exact h (Finset.mem_coe.2 ha') (Finset.mem_coe.2 hb') fun e => hne (by rw [e])
  · intro a ha b hb hne
    exact h (Finset.mem_coe.2 (mem_map_sub.2 ha)) (Finset.mem_coe.2 (mem_map_sub.2 hb)) fun e => hne (Subtype.ext e)

/-- The bases inside `U`, as a list for the graph. -/
theorem exists_list (hx : IsRays x) (hc : IsPentagon x c) (hcU : ∀ i, c i ∈ U) {F : Finset (Finset V)}
    (hF : ∀ t, t ∈ F ↔ IsBase x t ∧ ∀ a ∈ t, a ∈ U) :
    ∃ L : Finset (Finset {v // v ∈ U}), up L = F ∧ PentagonGraph (inside x U) (fun i => ⟨c i, hcU i⟩) L := by
  classical
  have ex : ∀ t ∈ F, ∃ s : Finset {v // v ∈ U}, s.map (Function.Embedding.subtype _) = t := fun t ht =>
    ⟨t.subtype _, by rw [Finset.subtype_map, Finset.filter_eq_self]; exact ((hF t).1 ht).2⟩
  let L : Finset (Finset {v // v ∈ U}) := F.preimage (fun t => t.map (Function.Embedding.subtype _)) (Finset.map_injective _).injOn
  have mL : ∀ t, t ∈ L ↔ t.map (Function.Embedding.subtype _) ∈ F := fun t => Finset.mem_preimage
  refine ⟨L, ?_, ?_, fun i j h => hc.inj (congrArg Subtype.val h), fun i => ?_, fun t => ?_⟩
  · ext t
    rw [mem_up]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact (mL s).1 hs
    · intro ht
      obtain ⟨s, rfl⟩ := ex t ht
      exact ⟨s, (mL s).2 ht, rfl⟩
  · exact fun a b d e h1 h2 h3 h4 h5 h6 =>
      SevenApart.noSquare hx a b d e (fun h => h1 (Subtype.ext h)) (fun h => h2 (Subtype.ext h)) h3 h4 h5 h6
  · have d : ∀ i : Fin 5, i ≠ i + 1 := by decide
    exact ⟨hc.ne (d i), hc.orth i⟩
  · rw [mL, hF, clique_up]
    refine and_iff_left fun a ha => ?_
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
    exact b.2

end PentagonCut
