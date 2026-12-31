import NoSmallCompletion.Support
import NoSmallCompletion.Tri

/-! # The 26-ray graph lies in no Kochen-Specker system of at most 31 rays (056ao4, sections 1 to 3) -/

open scoped InnerProductSpace
open TriangleRules NineTriples

namespace NoSmallCompletion

/-- Two different rays have at most one common normal. -/
lemma one_normal {V : Type} {x : V → E} (hx : Cutting.IsRays x) {u v p q : V} (uv : u ≠ v) (h1 : ⟪x u, x p⟫_ℝ = 0) (h2 : ⟪x v, x p⟫_ℝ = 0) (h3 : ⟪x u, x q⟫_ℝ = 0)
    (h4 : ⟪x v, x q⟫_ℝ = 0) : p = q := by
  by_contra n
  have c := cr_ne (hx.ne_zero u) (hx.not_parallel u v uv)
  obtain ⟨r, -, e⟩ := (par_cr h3 h4 (hx.ne_zero q) c).trans (par_cr h1 h2 (hx.ne_zero p) c).symm
  exact hx.not_parallel p q n r e

/-- A right angle of the graph lies in a base, or is one of the 22. -/
lemma edge_kind : ∀ p q : Fin 26, G26.Adj p q → (∃ r, G26.Adj p r ∧ G26.Adj q r) ∨ ∃ e, p = ae e ∧ q = be e ∨ p = be e ∧ q = ae e := by decide +kernel

section
variable {V : Type} {x : V → E} (hx : Cutting.IsRays x) (f : Fin 26 → V) (inj : Function.Injective f) (hf : ∀ a b, G26.Adj a b → ⟪x (f a), x (f b)⟫_ℝ = 0)
include hx inj hf

lemma emb : IsEmbedding G26 fun a => x (f a) :=
  ⟨fun a => hx.ne_zero _, fun a b n => hx.not_parallel _ _ fun e => n (inj e), hf⟩

/-- The rays outside the 26. -/
abbrev Out (f : Fin 26 → V) : Type := {v : V // ∀ a, f a ≠ v}

/-- **The outside rays form a structure as in `Conf`.** -/
theorem conf : ∃ C : Conf (Out f), (∀ u v, C.H u v ↔ ⟪x u, x v⟫_ℝ = 0) ∧ ∀ u a, C.S u a ↔ ⟪x u, x (f a)⟫_ℝ = 0 := by
  classical
  obtain ⟨κ, T⟩ := table (emb hx f inj hf)
  have cm : ∀ {u v : V}, ⟪x u, x v⟫_ℝ = 0 → ⟪x v, x u⟫_ℝ = 0 := fun h => ip_zero_comm h
  have one := fun {u v p q : V} => one_normal hx (u := u) (v := v) (p := p) (q := q)
  have ne : ∀ {u v : V}, ⟪x u, x v⟫_ℝ = 0 → u ≠ v := fun h e => by rw [e] at h; exact hx.ne_zero _ (inner_self_eq_zero.1 h)
  have old : ∀ {u : Out f} {p q r : Fin 26}, ⟪x u, x (f p)⟫_ℝ = 0 → ⟪x u, x (f q)⟫_ℝ = 0 → p ≠ q → G26.Adj p r → G26.Adj q r → False := fun {u p q r} h1 h2 n a b =>
    u.2 r (one (fun e => n (inj e)) (hf p r a) (hf q r b) (cm h1) (cm h2))
  have uniq : ∀ {u : Out f} {e e' : Fin 22}, ⟪x u, x (f (ae e))⟫_ℝ = 0 → ⟪x u, x (f (be e))⟫_ℝ = 0 → ⟪x u, x (f (ae e'))⟫_ℝ = 0 → ⟪x u, x (f (be e'))⟫_ℝ = 0 → e = e' := by
    intro u e e' h1 h2 h3 h4
    have k : ∀ e e' : Fin 22, (ae e' = ae e ∨ ae e' = be e ∨ (e = 3 ∧ ae e' = 21)) → (be e' = ae e ∨ be e' = be e ∨ (e = 3 ∧ be e' = 21)) → e = e' := by decide
    exact k e e' (T.third e _ _ (hx.ne_zero u) h1 h2 h3) (T.third e _ _ (hx.ne_zero u) h1 h2 h4)
  let P : Out f → Fin 22 → Prop := fun u e => ⟪x u, x (f (ae e))⟫_ℝ = 0 ∧ ⟪x u, x (f (be e))⟫_ℝ = 0
  let ed : Out f → Option (Fin 22) := fun u => if h : ∃ e, P u e then some h.choose else none
  have ed_some : ∀ {u e}, ed u = some e → P u e := by
    intro u e h
    by_cases k : ∃ e, P u e
    · simp only [ed, dif_pos k] at h
      rw [← Option.some.inj h]; exact k.choose_spec
    · simp only [ed, dif_neg k] at h; cases h
  have ed_of : ∀ {u e}, P u e → ed u = some e := by
    intro u e h
    have k : ∃ e, P u e := ⟨e, h⟩
    simp only [ed, dif_pos k]
    rw [uniq k.choose_spec.1 k.choose_spec.2 h.1 h.2]
  refine ⟨⟨fun u v => ⟪x u, x v⟫_ℝ = 0, fun u a => ⟪x u, x (f a)⟫_ℝ = 0, ed, κ, fun h => cm h, fun {u} h => ne h rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun u v => Iff.rfl, fun u a => Iff.rfl⟩
  · exact fun {u v p q} n h1 h2 h3 h4 => Subtype.ext (one (fun e => n (Subtype.ext e)) h1 h2 h3 h4)
  · exact fun {u v p a} n h1 h2 h3 h4 => p.2 a (one (fun e => n (Subtype.ext e)) h3 h4 h1 h2)
  · exact fun {u v a b} n h1 h2 h3 h4 => inj (one (fun e => n (Subtype.ext e)) h1 h2 h3 h4)
  · exact fun {u v a b} h h1 h2 k => u.2 b (one (fun e => v.2 a e.symm) h2 (hf a b k) (cm h) (cm h1))
  · exact fun {u v w a} h h' h1 h2 h3 => Subtype.ext (one (fun e => u.2 a e.symm) h (cm h2) h' (cm h3))
  · exact fun h => ed_some h
  · intro u p q h1 h2 h
    rcases edge_kind p q h with ⟨r, a, b⟩ | ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (old h1 h2 h.ne a b).elim
    · exact ⟨e, ed_of ⟨h1, h2⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨e, ed_of ⟨h2, h1⟩, Or.inr ⟨rfl, rfl⟩⟩
  · exact fun {u e b} h h' => T.third e b _ (hx.ne_zero u) (ed_some h).1 (ed_some h).2 h'
  · intro u v p q r s h h1 h2 pq h3 h4 rs
    rcases T.pairs _ _ p q r s (hx.ne_zero u) (hx.ne_zero v) h h1 h2 pq h3 h4 rs with ⟨k, a, b⟩ | ⟨k, a, b⟩ | k
    · exact (old h1 h2 pq a.symm b.symm).elim
    · exact (old h3 h4 rs a.symm b.symm).elim
    · exact k

/-- **056ao4, Theorem.**  A set of at most 31 rays that contains the graph on 26 rays (an injection that keeps the listed right angles; further ones are not excluded) has a
colouring: no two orthogonal rays have 1, and every base has exactly one 1.  All orthogonal pairs and all bases of the whole set count.

On the 26 rays it is one of 23 of the 631 colourings of the graph.  Nothing is lost by using colourings of the graph only: by `two_placements` a placement has no right angle and
no base beyond those of the graph; the ray `X` lies in none of its nine bases and is 0 in each colouring, so `X` asks for nothing. -/
theorem colourable [Fintype V] (h31 : Fintype.card V ≤ 31) : ∃ c, Cutting.IsColouring x Set.univ c := by
  classical
  obtain ⟨_, _, _, _, _, tw⟩ := two_placements
  have ex := (tw _ (emb hx f inj hf)).1
  obtain ⟨C, hH, hS⟩ := conf hx f inj hf
  have card : Fintype.card (Out f) ≤ 5 := by
    have e : Fintype.card (Out f) = Fintype.card V - 26 := by
      have : Fintype.card (Out f) = Fintype.card {v : V // v ∉ Finset.univ.image f} := Fintype.card_congr (Equiv.subtypeEquivRight fun v => by simp)
      rw [this, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, hc, J, j1, j2, j3, j4, j5⟩ := Conf.small (5 - Fintype.card (Out f)) C (by omega)
  obtain ⟨c1, c2⟩ := cs_col c hc
  have cm : ∀ {u v : V}, ⟪x u, x v⟫_ℝ = 0 → ⟪x v, x u⟫_ℝ = 0 := fun h => ip_zero_comm h
  let S : Set V := {v | (∃ a, f a = v ∧ c.testBit a = true) ∨ ∃ h : ∀ a, f a ≠ v, J ⟨v, h⟩}
  have So : ∀ a, f a ∈ S ↔ c.testBit a = true := fun a => by
    refine ⟨?_, fun h => Or.inl ⟨a, rfl, h⟩⟩
    rintro (⟨b, e, h⟩ | ⟨h, -⟩)
    exacts [inj e ▸ h, (h a rfl).elim]
  have Sn : ∀ u : Out f, u.1 ∈ S ↔ J u := fun u => by
    refine ⟨?_, fun h => Or.inr ⟨u.2, h⟩⟩
    rintro (⟨b, e, -⟩ | ⟨h, k⟩)
    exacts [(u.2 b e).elim, k]
  have split : ∀ v : V, (∃ a, v = f a) ∨ ∃ u : Out f, v = u.1 := fun v => by
    by_cases h : ∃ a, f a = v
    · obtain ⟨a, h⟩ := h; exact Or.inl ⟨a, h.symm⟩
    · push Not at h; exact Or.inr ⟨⟨v, h⟩, rfl⟩
  have ind : ∀ v ∈ S, ∀ w ∈ S, ⟪x v, x w⟫_ℝ ≠ 0 := by
    intro v hv w hw h
    rcases split v with ⟨a, rfl⟩ | ⟨u, rfl⟩ <;> rcases split w with ⟨b, rfl⟩ | ⟨u', rfl⟩
    · exact c1 a b ((So a).1 hv) ((So b).1 hw) ((ex.orth a b).1 h)
    · have := j2 u' a ((Sn u').1 hw) ((hS u' a).2 (cm h)); rw [(So a).1 hv] at this; cases this
    · have := j2 u b ((Sn u).1 hv) ((hS u b).2 h); rw [(So b).1 hw] at this; cases this
    · exact j1 u u' ((Sn u).1 hv) ((Sn u').1 hw) ((hH u u').2 h)
  have hit : ∀ p q r : V, ⟪x p, x q⟫_ℝ = 0 → ⟪x p, x r⟫_ℝ = 0 → ⟪x q, x r⟫_ℝ = 0 → p ∈ S ∨ q ∈ S ∨ r ∈ S := by
    intro p q r a b d
    rcases split p with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> rcases split q with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> rcases split r with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> simp only [So, Sn]
    · obtain ⟨t, ht, k1, k2, k3⟩ := triangles.1 p q r ((ex.orth _ _).1 a) ((ex.orth _ _).1 b) ((ex.orth _ _).1 d)
      have pq := ((ex.orth _ _).1 a).ne; have pr := ((ex.orth _ _).1 b).ne; have qr := ((ex.orth _ _).1 d).ne
      have h := c2 t ht
      rcases k1 with e | e | e <;> rcases k2 with e' | e' | e' <;> rcases k3 with e'' | e'' | e'' <;>
        first | exact (pq (e.trans e'.symm)).elim | exact (pr (e.trans e''.symm)).elim | exact (qr (e'.trans e''.symm)).elim | (rw [e, e', e'']; tauto)
    · have := j5 r p q ((hS _ _).2 (cm b)) ((hS _ _).2 (cm d)) ((ex.orth _ _).1 a); tauto
    · have := j5 q p r ((hS _ _).2 (cm a)) ((hS _ _).2 d) ((ex.orth _ _).1 b); tauto
    · have := j4 q r p ((hH _ _).2 d) ((hS _ _).2 (cm a)) ((hS _ _).2 (cm b)); tauto
    · have := j5 p q r ((hS _ _).2 a) ((hS _ _).2 b) ((ex.orth _ _).1 d); tauto
    · have := j4 p r q ((hH _ _).2 b) ((hS _ _).2 a) ((hS _ _).2 (cm d)); tauto
    · have := j4 p q r ((hH _ _).2 a) ((hS _ _).2 b) ((hS _ _).2 d); tauto
    · exact j3 p q r ((hH _ _).2 a) ((hH _ _).2 b) ((hH _ _).2 d)
  refine ⟨S, Set.subset_univ _, fun v hv w hw _ => ind v hv w hw, fun t ht _ => ?_⟩
  have og : ∀ {a b}, (TriangleRules.orthGraph x).Adj a b → ⟪x a, x b⟫_ℝ = 0 := fun {a b} h => (by simpa [TriangleRules.orthGraph] using h : ¬a = b ∧ ⟪x a, x b⟫_ℝ = 0).2
  obtain ⟨p, q, r, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  have mem : ∃ a, a ∈ ({p, q, r} : Finset V) ∧ a ∈ S := by
    rcases hit p q r (og h1) (og h2) (og h3) with h | h | h
    exacts [⟨p, by simp, h⟩, ⟨q, by simp, h⟩, ⟨r, by simp, h⟩]
  obtain ⟨a, a1, a2⟩ := mem
  refine ⟨a, ⟨a1, a2⟩, fun b hb => ?_⟩
  by_contra n
  exact ind b hb.2 a a2 (og (ht.isClique hb.1 a1 n))

end

/-- **The graph on 26 rays lies in no Kochen-Specker system of at most 31 rays.** -/
theorem not_ks {V : Type} [Fintype V] (h31 : Fintype.card V ≤ 31) {x : V → E} (f : Fin 26 → V) (inj : Function.Injective f)
    (hf : ∀ a b, G26.Adj a b → ⟪x (f a), x (f b)⟫_ℝ = 0) : ¬IsKS x := by
  classical
  intro h
  obtain ⟨c, -, c1, c2⟩ := colourable (hx := ⟨h.ne_zero, h.not_parallel⟩) f inj hf h31
  obtain ⟨u, v, w, uv, uw, vw, h1, h2, h3, n1, n2, n3⟩ := h.uncolourable c fun v hv w hw n => c1 v hv w hw n
  have ad : ∀ {a b : V}, a ≠ b → ⟪x a, x b⟫_ℝ = 0 → (TriangleRules.orthGraph x).Adj a b := fun n e => by simpa [TriangleRules.orthGraph] using ⟨n, e⟩
  obtain ⟨a, ⟨a1, a2⟩, -⟩ := c2 {u, v, w} (SimpleGraph.is3Clique_iff.2 ⟨u, v, w, ad uv h1, ad uw h2, ad vw h3, rfl⟩) (fun _ _ => trivial)
  simp only [Finset.coe_insert, Finset.coe_singleton, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at a1
  rcases a1 with e | e | e <;> subst e
  exacts [n1 a2, n2 a2, n3 a2]

end NoSmallCompletion
