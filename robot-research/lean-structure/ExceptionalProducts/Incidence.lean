import ExceptionalProducts.Extension
import ExceptionalProducts.Hall
import ExceptionalProducts.CK31
import Mathlib.Data.Set.Card
/-!
# Section 2 of 050c: the incidence inequality (2)

`incidence`: any number of rays, any orthonormal frame (the axes need not be rays of the system).
`outside_nonempty`, `two_exceptions`: with the bound 31 of 050.
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts

namespace ExceptionalProducts

variable {V : Type} {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

theorem notExc_iff {p q : E} (hp : Interior b p) (hq : Interior b q) (h : ⟪p, q⟫_ℝ = 0) : ¬Exceptional b p q ↔ EqProd (co b p) (co b q) := by
  rw [← equalPair_iff]
  exact ⟨fun n => by_contra fun q => n ⟨hp, hq, h, q⟩, fun e q => q.2.2.2 e⟩

/-- If every ray of `W` is deleted the rest can be coloured. -/
theorem coloured_rest [Fintype V] (hx : IsKS x) (hn : ∀ q, Needed (orthGraph x) q) (O : Set V) (hO : O.Nonempty) :
    ∃ c : Set V, (∀ v ∈ c, v ∉ O) ∧ (∀ v ∈ c, ∀ w ∈ c, ⟪x v, x w⟫_ℝ ≠ 0) ∧
      ∀ u v w, ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 → u ∉ O → v ∉ O → w ∉ O → u ∈ c ∨ v ∈ c ∨ w ∈ c := by
  classical
  obtain ⟨q, hq⟩ := hO
  obtain ⟨c, qc, h1, h2⟩ := hn q
  refine ⟨{v | v ∈ c ∧ v ∉ O}, fun v h => h.2, fun v hv w hw h => h1 v hv.1 w hw.1 ⟨ne_of_orth hx.ne_zero h, h⟩, ?_⟩
  intro u v w uv uw vw hu hv hw
  have a := ne_of_orth hx.ne_zero uv; have a' := ne_of_orth hx.ne_zero uw; have a'' := ne_of_orth hx.ne_zero vw
  obtain ⟨t, ht, tc⟩ := h2 {u, v, w} (by
    rw [SimpleGraph.mem_cliqueFinset_iff]
    exact SimpleGraph.is3Clique_triple_iff.2 ⟨⟨a, uv⟩, ⟨a', uw⟩, ⟨a'', vw⟩⟩) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => hu (e ▸ hq), fun e => hv (e ▸ hq), fun e => hw (e ▸ hq)⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact .inl ⟨tc, hu⟩
  · exact .inr (.inl ⟨tc, hv⟩)
  · exact .inr (.inr ⟨tc, hw⟩)

/-- **One axis is selected**, in any frame: there is an axis `A` such that a ray of `c` on an axis is on axis `A`, and a ray on axis `A` is in `c`. -/
theorem selected_axis (hx : IsKS x) (O : Set V) (hO : ∀ v ∈ O, ¬Standard b (x v)) {c : Set V} (h1 : ∀ v ∈ c, ∀ w ∈ c, ⟪x v, x w⟫_ℝ ≠ 0)
    (h2 : ∀ u v w, ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 → u ∉ O → v ∉ O → w ∉ O → u ∈ c ∨ v ∈ c ∨ w ∈ c) :
    ∃ A, (∀ v ∈ c, ∀ i, Ax i (co b (x v)) → i = A) ∧ ∀ v, Ax A (co b (x v)) → v ∈ c := by
  have orth : ∀ {v w : V} {i j : Fin 3}, i ≠ j → Ax i (co b (x v)) → Ax j (co b (x w)) → ⟪x v, x w⟫_ℝ = 0 := by
    intro v w i j ne h h'
    obtain ⟨k, d⟩ := ex_D2 ne
    rw [orth_co b, d.dot, h'.2 i ne, h.2 j ne.symm, h.2 k d.2.1.symm]; ring
  have same : ∀ {v w : V} {i : Fin 3}, Ax i (co b (x v)) → Ax i (co b (x w)) → v = w := by
    intro v w i h h'
    by_contra ne
    apply hx.not_parallel v w ne (co b (x w) i / co b (x v) i)
    apply co_eq b; ext l
    rw [co_smul]
    by_cases e : l = i
    · subst e; rw [div_mul_cancel₀ _ h.1]
    · rw [h.2 l e, h'.2 l e, mul_zero]
  have nO : ∀ {v : V} {i : Fin 3}, Ax i (co b (x v)) → v ∉ O := fun h q => hO _ q ((standard_iff b).2 (std_ax h))
  by_cases sel : ∃ v ∈ c, ∃ i, Ax i (co b (x v))
  · obtain ⟨v, hv, i, h⟩ := sel
    refine ⟨i, fun w hw j h' => ?_, fun w h' => by rw [← same h h']; exact hv⟩
    by_contra ne; exact h1 w hw v hv (orth ne h' h)
  · push Not at sel
    by_cases all : ∀ i, ∃ v, Ax i (co b (x v))
    · obtain ⟨u, hu⟩ := all 0; obtain ⟨v, hv⟩ := all 1; obtain ⟨w, hw⟩ := all 2
      rcases h2 u v w (orth (by decide) hu hv) (orth (by decide) hu hw) (orth (by decide) hv hw) (nO hu) (nO hv) (nO hw) with h | h | h
      · exact absurd hu (sel u h 0)
      · exact absurd hv (sel v h 1)
      · exact absurd hw (sel w h 2)
    · push Not at all
      obtain ⟨i, hi⟩ := all
      exact ⟨i, fun v hv j h => absurd h (sel v hv j), fun v h => absurd h (hi v)⟩

/-- **The extension**: if one can assign to every exceptional pair that touches `W` one of its endpoints in `W`, at most one in each component,
then the system has a colouring. -/
theorem extend [Fintype V] (hx : IsKS x) (hn : ∀ q, Needed (orthGraph x) q) (he : EqualInBases b x) (W : Set (Comp b x)) (hW : W.Nonempty)
    (f : Sym2 V → Comp b x) (inj : ∀ e e', e ∈ excEdges b x → e' ∈ excEdges b x → Touches b x W e → Touches b x W e' → f e = f e' → e = e')
    (hf : ∀ e ∈ excEdges b x, Touches b x W e → f e ∈ W ∧ ∃ v ∈ e, ∃ h : ¬Standard b (x v), (outGraph b x).connectedComponentMk ⟨v, h⟩ = f e) : False := by
  classical
  let O : Set V := {v | ∃ h : ¬Standard b (x v), (outGraph b x).connectedComponentMk ⟨v, h⟩ ∈ W}
  have hOs : ∀ v ∈ O, ¬Standard b (x v) := fun v h => h.1
  have hO : O.Nonempty := by
    obtain ⟨C, hC⟩ := hW
    obtain ⟨⟨v, h⟩, rfl⟩ := C.exists_rep
    exact ⟨v, h, hC⟩
  obtain ⟨c, c0, c1, c2⟩ := coloured_rest hx hn O hO
  obtain ⟨A, a1, a2⟩ := selected_axis b hx O hOs c1 c2
  set y : V → R3 := fun v => co b (x v) with hy
  have st : ∀ {v}, ¬Standard b (x v) ↔ ¬Std (y v) := fun {v} => not_congr (standard_iff b)
  have y0 : ∀ v, y v ≠ 0 := fun v => co_ne b (hx.ne_zero v)
  have tI : ∀ v, In (y v) → ∃ i, InI i (y v) := fun v h => by
    obtain ⟨i, u, hu⟩ := interior_isX b hx hn he (v := v) h; exact ⟨i, (isX_iff b).1 ⟨u, hu⟩⟩
  have od : ∀ {v w}, ⟪x v, x w⟫_ℝ = 0 → EqualProducts.dot (y v) (y w) = 0 := fun h => (orth_co b).1 h
  have sy : ∀ {v w : V}, ⟪x v, x w⟫_ℝ = 0 → ⟪x w, x v⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  -- the conventions
  have conv : ∀ C : Comp b x, ∃ s : Prop, ∀ e ∈ excEdges b x, Touches b x W e → f e = C →
      ∃ v ∈ e, ∃ h : ¬Standard b (x v), (outGraph b x).connectedComponentMk ⟨v, h⟩ = C ∧ ¬Rule y c A s v := by
    intro C
    by_cases q : ∃ e ∈ excEdges b x, Touches b x W e ∧ f e = C
    · obtain ⟨e, e1, e2, e3⟩ := q
      obtain ⟨-, v, hv, h, hC⟩ := hf e e1 e2
      obtain ⟨s, hs⟩ := rule_flip (y := y) (c := c) (A := A) (v := v) (st.1 h)
      refine ⟨s, fun e' e1' e2' e3' => ?_⟩
      obtain rfl := inj e e' e1 e1' e2 e2' (e3.trans e3'.symm)
      exact ⟨v, hv, h, hC.trans e3, hs⟩
    · exact ⟨True, fun e e1 e2 e3 => absurd ⟨e, e1, e2, e3⟩ q⟩
  choose s hs using conv
  let cs : Set V := {v | v ∈ c ∨ ∃ h : ¬Standard b (x v), (outGraph b x).connectedComponentMk ⟨v, h⟩ ∈ W ∧
    Rule y c A (s ((outGraph b x).connectedComponentMk ⟨v, h⟩)) v}
  have csO : ∀ {v}, v ∈ O → v ∈ cs → ∃ h : ¬Standard b (x v), Rule y c A (s ((outGraph b x).connectedComponentMk ⟨v, h⟩)) v := by
    rintro v hv (h | ⟨h, -, r⟩)
    · exact absurd hv (c0 v h)
    · exact ⟨h, r⟩
  -- exceptional pairs
  have exc : ∀ {v w}, v ∈ O → Exceptional b (x v) (x w) → v ∈ cs → w ∈ cs → False := by
    intro v w hv e h1 h2
    obtain ⟨hv', hvW⟩ := hv
    have m : s(v, w) ∈ excEdges b x := ⟨v, w, rfl, e⟩
    have t : Touches b x W s(v, w) := ⟨v, Sym2.mem_mk_left _ _, hv', hvW⟩
    obtain ⟨z, hz, h, hC, nr⟩ := hs _ _ m t rfl
    have zO : z ∈ O := ⟨h, hC ▸ (hf _ m t).1⟩
    have zc : z ∈ cs := by rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption
    obtain ⟨h', r⟩ := csO zO zc
    rw [hC] at r; exact nr r
  have adj : ∀ {v w} (hv : ¬Standard b (x v)) (hw : ¬Standard b (x w)), ⟪x v, x w⟫_ℝ = 0 → ¬Exceptional b (x v) (x w) →
      (outGraph b x).connectedComponentMk ⟨v, hv⟩ = (outGraph b x).connectedComponentMk ⟨w, hw⟩ := fun {v w} hv hw h ne =>
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ⟨fun e => ne_of_orth hx.ne_zero h (congrArg Subtype.val e), h, ne⟩
  have ep : ∀ {v w}, ⟪x v, x w⟫_ℝ = 0 → ¬Exceptional b (x v) (x w) → In (y v) → In (y w) → EqProd (y v) (y w) :=
    fun h ne i i' => (notExc_iff b i i' h).1 ne
  -- right angles from `O`
  have half : ∀ {v w}, v ∈ O → ⟪x v, x w⟫_ℝ = 0 → v ∈ cs → w ∈ cs → False := by
    intro v w hv h h1 h2
    by_cases e : Exceptional b (x v) (x w)
    · exact exc hv e h1 h2
    obtain ⟨hv', r⟩ := csO hv h1
    by_cases hw : Standard b (x w)
    · have wc : w ∈ c := by rcases h2 with h | ⟨h, -⟩; exacts [h, absurd hw h]
      exact rule_std (y0 w) (tI w) (ep h e) (od h) (st.1 hv') ((standard_iff b).1 hw) wc (a1 w wc) r
    · have C := adj hv' hw h e
      have wO : w ∈ O := ⟨hw, by rw [← C]; exact hv.2⟩
      obtain ⟨_, r'⟩ := csO wO h2
      rw [← C] at r'
      exact rule_pair (y0 v) (y0 w) (tI v) (tI w) (ep h e) (od h) (st.1 hv') (st.1 hw) ⟨r, r'⟩
  obtain ⟨u, v, w, -, -, -, uv, uw, vw, nu, nv, nw⟩ := hx.uncolourable cs (by
    intro v hv w hw _ h
    by_cases v1 : v ∈ O
    · exact half v1 h hv hw
    by_cases w1 : w ∈ O
    · exact half w1 (sy h) hw hv
    have k : ∀ {v}, v ∉ O → v ∈ cs → v ∈ c := by
      rintro v h (h' | ⟨h', h'', -⟩)
      · exact h'
      · exact absurd ⟨h', h''⟩ h
    exact c1 v (k v1 hv) w (k w1 hw) h)
  -- bases that meet `O`
  have ruleIn : ∀ {v}, v ∈ O → ∀ h : ¬Standard b (x v), Rule y c A (s ((outGraph b x).connectedComponentMk ⟨v, h⟩)) v → v ∈ cs :=
    fun hv h r => .inr ⟨h, hv.2, r⟩
  have mates : ∀ {v u w : V} {i : Fin 3}, v ∈ O → v ∉ cs → u ∉ cs → w ∉ cs → ⟪x v, x w⟫_ℝ = 0 → Pl i (y v) → Ax i (y u) → Pl i (y w) → False := by
    intro v u w i hv nv nu nw h kv ku kw
    by_cases iA : i = A
    · subst iA; exact nu (.inl (a2 u ku))
    have hv' := hv.1
    have q := fun s => rule_mates (y := y) (c := c) (A := A) (s := s) kv kw (od h) (st.1 hv') iA
    have hw := st.2 (q True).1
    have C := adj hv' hw h (fun e => kv.2 A (Ne.symm iA) |> fun _ => e.1 i kv.1)
    have wO : w ∈ O := ⟨hw, by rw [← C]; exact hv.2⟩
    rcases (q (s ((outGraph b x).connectedComponentMk ⟨v, hv'⟩))).2 with r | r
    · exact nv (ruleIn hv hv' r)
    · rw [C] at r; exact nw (ruleIn wO hw r)
  have side : ∀ {v u w : V} {i : Fin 3}, v ∈ O → v ∉ cs → u ∉ cs → w ∉ cs → ⟪x v, x u⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 →
      In (y v) → Pl i (y u) → In (y w) → False := by
    intro v u w i hv nv nu nw vu vw uw kv ku kw
    have hv' := hv.1
    have eq : EqProd (y v) (y w) := (equalPair_iff b).1 (he v w u kv kw vw vu (sy uw))
    obtain ⟨j, k, d⟩ := ex_D i
    have only : ∀ u' ∈ c, Pl i (y u') → (EqualProducts.dot (y u') (y v) = 0 ∨ EqualProducts.dot (y u') (y w) = 0) → u ∈ c := by
      intro u' hu' ku' h
      have pe : ∀ {z : V}, In (y z) → EqualProducts.dot (y u') (y z) = 0 → EqualProducts.dot (y u) (y z) = 0 → u = u' := by
        intro z kz h1 h2
        by_contra ne
        rw [d.dot, ku'.1] at h1; rw [d.dot, ku.1] at h2
        apply hx.not_parallel u u' ne (y u' j / y u j)
        have uj := ku.2 j d.1.symm
        apply co_eq b; ext l
        rw [co_smul]
        show y u' l = y u' j / y u j * y u l
        rcases d.cov l with rfl | rfl | rfl
        · rw [ku'.1, ku.1, mul_zero]
        · rw [div_mul_cancel₀ _ uj]
        · rw [div_mul_eq_mul_div, eq_div_iff uj]
          apply mul_right_cancel₀ (kz l)
          linear_combination y u j * h1 - y u' j * h2
      rcases h with h | h
      · rw [pe kv h (od (sy vu))]; exact hu'
      · rw [pe kw h (od uw)]; exact hu'
    have q := fun s => rule_side (y := y) (c := c) (A := A) (s := s) kv kw ku eq (od vu) (od vw) (od uw) (st.1 hv') only
    have hw := st.2 (q True).1
    have C := adj hv' hw vw ((notExc_iff b kv kw vw).2 eq)
    have wO : w ∈ O := ⟨hw, by rw [← C]; exact hv.2⟩
    rcases (q (s ((outGraph b x).connectedComponentMk ⟨v, hv'⟩))).2.2 with r | r | r
    · exact nu (.inl r)
    · exact nv (ruleIn hv hv' r)
    · rw [C] at r; exact nw (ruleIn wO hw r)
  have main : ∀ {v u w : V}, v ∈ O → v ∉ cs → u ∉ cs → w ∉ cs → ⟪x v, x u⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → False := by
    intro v u w hv nv nu nw vu vw uw
    have hv' := hv.1
    rcases kinds (y0 v) with ⟨i, kv⟩ | ⟨i, kv⟩ | kv
    · exact st.1 hv' (std_ax kv)
    · obtain ⟨j, k, d⟩ := ex_D i
      have nz : ex (y v) j k ≠ 0 := by have := out_pl d kv (st.1 hv') 0; simpa using this
      rcases base_of_pl d kv nz (y0 u) (y0 w) (od vu) (od vw) (od uw) (fun a a' => (equalPair_iff b).1 (he u w v a a' uw (sy vu) (sy vw))) with
        ⟨p, q⟩ | ⟨p, q⟩
      · exact mates hv nv nu nw vw kv p q
      · exact mates hv nv nw nu vu kv p q
    · rcases base_kinds b hx.ne_zero kv vu vw uw with ⟨ku, kw⟩ | ⟨ku, i, kw⟩ | ⟨kw, i, ku⟩
      · obtain ⟨i, j, k, d, h, -⟩ := interior_base b he kv ku kw vu vw uw
        have iv := (isX_iff b).1 ⟨_, h⟩
        have p := h.param b d.1.symm
        apply hv'
        rw [standard_iff b]
        refine std_in d.1.symm iv (m := -2) ?_
        unfold ex
        rw [p, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.logb_inv, logb_two]; norm_num
      · exact side hv nv nw nu vw vu (sy uw) kv kw ku
      · exact side hv nv nu nw vu vw uw kv ku kw
  by_cases uO : u ∈ O
  · exact main uO nu nv nw uv uw vw
  by_cases vO : v ∈ O
  · exact main vO nv nu nw (sy uv) vw uw
  by_cases wO : w ∈ O
  · exact main wO nw nu nv (sy uw) (sy vw) uv
  rcases c2 u v w uv uw vw uO vO wO with h | h | h
  · exact nu (.inl h)
  · exact nv (.inl h)
  · exact nw (.inl h)

/-- **Inequality (2) of 050c.**  A Kochen-Specker system in which every ray is needed, any number of rays, any frame, equal products for the pairs in
bases.  Every nonempty collection `W` of components is touched by at least `|W| + 1` exceptional right angles. -/
theorem incidence [Fintype V] (hx : IsKS x) (hn : ∀ q, Needed (orthGraph x) q) (he : EqualInBases b x) (W : Set (Comp b x)) (hW : W.Nonempty) :
    W.ncard + 1 ≤ {e ∈ excEdges b x | Touches b x W e}.ncard := by
  classical
  have : Fintype (Comp b x) := Fintype.ofFinite _
  let I := {e : Sym2 V // e ∈ excEdges b x}
  let T : I → Finset (Comp b x) := fun e => Finset.univ.filter fun C => ∃ v ∈ e.1, ∃ h : ¬Standard b (x v), (outGraph b x).connectedComponentMk ⟨v, h⟩ = C
  have tc : ∀ (W : Finset (Comp b x)) (e : I), (T e ∩ W).Nonempty ↔ Touches b x (W : Set (Comp b x)) e.1 := by
    intro W e
    constructor
    · rintro ⟨C, hC⟩
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hC
      obtain ⟨v, hv, h, rfl⟩ := (Finset.mem_filter.1 h1).2
      exact ⟨v, hv, h, h2⟩
    · rintro ⟨v, hv, h, h2⟩
      exact ⟨_, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hv, h, rfl⟩, h2⟩⟩
  have key := Hall.incidence T (fun W hW g ginj hg => by
    obtain ⟨C₀, hC₀⟩ := hW
    let f : Sym2 V → Comp b x := fun e => if h : ∃ m : e ∈ excEdges b x, (T ⟨e, m⟩ ∩ W).Nonempty then g ⟨⟨e, h.1⟩, h.2⟩ else C₀
    have fe : ∀ e (m : e ∈ excEdges b x) (t : Touches b x (W : Set (Comp b x)) e), f e = g ⟨⟨e, m⟩, (tc W ⟨e, m⟩).2 t⟩ := fun e m t =>
      dite_eq_left (⟨m, (tc W ⟨e, m⟩).2 t⟩ : ∃ m : e ∈ excEdges b x, (T ⟨e, m⟩ ∩ W).Nonempty)
    refine extend b hx hn he (W : Set (Comp b x)) ⟨C₀, hC₀⟩ f (fun e e' m m' t t' h => ?_) (fun e m t => ?_)
    · rw [fe e m t, fe e' m' t'] at h
      exact congrArg (fun z => z.1.1) (ginj h)
    · rw [fe e m t]
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 (hg ⟨⟨e, m⟩, (tc W ⟨e, m⟩).2 t⟩)
      exact ⟨h2, (Finset.mem_filter.1 h1).2⟩)
  have := key W.toFinset (Set.toFinset_nonempty.2 hW)
  rw [← Set.ncard_eq_toFinset_card'] at this
  refine this.trans (le_of_eq ?_)
  unfold Hall.inc
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun e _ => e.1) ?_ ?_ ?_
  · intro e h
    have := (tc W.toFinset e).1 (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2
    rw [Set.coe_toFinset] at this; exact ⟨e.2, this⟩
  · intro e e' _ _ h; exact Subtype.ext h
  · rintro e ⟨m, t⟩
    refine ⟨⟨e, m⟩, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (tc W.toFinset ⟨e, m⟩).2 ?_⟩), rfl⟩
    rw [Set.coe_toFinset]; exact t

/-! ### Consequences -/

/-- Two powers of `√2` with sum 1 are equal. -/
theorem half_powers {a c : ℤ} (h : (2 : ℝ) ^ ((a : ℝ) / 2) + 2 ^ ((c : ℝ) / 2) = 1) : a = c := by
  have mono : ∀ {a c : ℤ}, a ≤ c → (2 : ℝ) ^ ((a : ℝ) / 2) ≤ 2 ^ ((c : ℝ) / 2) := fun h =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have : ((_ : ℤ) : ℝ) ≤ _ := Int.cast_le.2 h; linarith)
  have pos : ∀ a : ℤ, (0 : ℝ) < 2 ^ ((a : ℝ) / 2) := fun a => by positivity
  have v0 : (2 : ℝ) ^ (((0 : ℤ) : ℝ) / 2) = 1 := by norm_num
  have v2 : (2 : ℝ) ^ (((-2 : ℤ) : ℝ) / 2) = 1 / 2 := by
    rw [show ((-2 : ℤ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have v4 : (2 : ℝ) ^ (((-4 : ℤ) : ℝ) / 2) = 1 / 4 := by
    rw [show ((-4 : ℤ) : ℝ) / 2 = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have v1 : (2 : ℝ) ^ (((-1 : ℤ) : ℝ) / 2) = √2 / 2 := by
    rw [show ((-1 : ℤ) : ℝ) / 2 = 1 / 2 - 1 by norm_num, Real.rpow_sub_one (by norm_num), Real.sqrt_eq_rpow]
  have v3 : (2 : ℝ) ^ (((-3 : ℤ) : ℝ) / 2) = √2 / 4 := by
    rw [show ((-3 : ℤ) : ℝ) / 2 = 1 / 2 - 1 - 1 by norm_num, Real.rpow_sub_one (by norm_num), Real.rpow_sub_one (by norm_num), Real.sqrt_eq_rpow]; ring
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s0 : 0 < √2 := by positivity
  have main : ∀ {a c : ℤ}, (2 : ℝ) ^ ((a : ℝ) / 2) + 2 ^ ((c : ℝ) / 2) = 1 → ¬c < a := by
    intro a c h lt
    have a0 : a < 0 := by
      by_contra q; have := mono (not_lt.1 q); rw [v0] at this; linarith [pos c]
    have a1 : a = -1 := by
      by_contra q
      have h1 := mono (show a ≤ -2 by omega); have h2 := mono (show c ≤ -3 by omega)
      rw [v2] at h1; rw [v3] at h2; nlinarith
    subst a1
    rw [v1] at h
    by_cases q : -3 ≤ c
    · have := mono q; rw [v3] at this; nlinarith
    · have := mono (show c ≤ -4 by omega); rw [v4] at this; nlinarith
  exact le_antisymm (not_lt.1 (main h)) (not_lt.1 (main (by rw [add_comm]; exact h)))

/-- **There are no exceptional right angles between standard rays**; so every exceptional right angle touches the outside. -/
theorem exc_touches [Fintype V] (hx : IsKS x) (hn : ∀ q, Needed (orthGraph x) q) (he : EqualInBases b x) {v w : V}
    (h : Exceptional b (x v) (x w)) : ¬Standard b (x v) ∨ ¬Standard b (x w) := by
  by_contra q
  push Not at q
  obtain ⟨i, s, hs⟩ := interior_isX b hx hn he h.1
  obtain ⟨j, t, ht⟩ := interior_isX b hx hn he h.2.1
  obtain ⟨-, k, n1, n2, n3⟩ := exceptional_params b hs ht h
  have par : ∀ {v i s}, Standard b (x v) → IsX b (x v) i s → ∃ m : ℤ, s = 2 ^ ((m : ℝ) / 2) := by
    intro v i s st h
    obtain ⟨j, k, d⟩ := ex_D i
    have hi := h.interior
    obtain ⟨m, hm⟩ := st i j (hi i) (hi j)
    exact ⟨m, by rw [← h.param b d.1.symm]; exact hm⟩
  obtain ⟨m, rfl⟩ := par q.1 hs
  obtain ⟨n, rfl⟩ := par q.2 ht
  have two : (0 : ℝ) < 2 := by norm_num
  have dif : ∀ {m n : ℤ}, (2 : ℝ) ^ ((m : ℝ) / 2) - 2 ^ ((n : ℝ) / 2) = 1 → n = 0 := by
    intro m n h
    have : (2 : ℝ) ^ (((-m : ℤ) : ℝ) / 2) + 2 ^ (((n - m : ℤ) : ℝ) / 2) = 1 := by
      have p : (0 : ℝ) < 2 ^ ((m : ℝ) / 2) := by positivity
      rw [show (((-m : ℤ) : ℝ) / 2) = -((m : ℝ) / 2) by push_cast; ring, show (((n - m : ℤ) : ℝ) / 2) = (n : ℝ) / 2 - (m : ℝ) / 2 by push_cast; ring,
        Real.rpow_neg two.le, Real.rpow_sub two]
      field_simp; linarith
    have := half_powers this; omega
  rcases k with k | k
  · rw [half_powers k] at n1; exact n1 rfl
  · rcases (abs_eq (by norm_num)).1 k with k | k
    · rw [dif k] at n3; norm_num at n3
    · rw [dif (m := n) (n := m) (by linarith)] at n2; norm_num at n2

/-- **At most 32 rays**: some ray is not standard, or the system contains the 31 rays of Conway and Kochen in the standard frame. -/
theorem outside_nonempty [Fintype V] (hx : IsKS x) (hn : ∀ q, Needed (orthGraph x) q) (he : EqualInBases b x) (h32 : Fintype.card V ≤ 32) :
    (∃ v, ¬Standard b (x v)) ∨ ContainsCK b x := by
  by_contra q
  push Not at q
  apply q.2
  refine contains_ck b hx (fun v w hv hw h => ?_) h32
  by_contra n
  rcases exc_touches b hx hn he ⟨hv, hw, h, n⟩ with h | h
  · exact h (q.1 v)
  · exact h (q.1 w)

/-- **Each component** is touched by two different exceptional right angles. -/
theorem component_two [Fintype V] (hx : IsKS x) (hn : ∀ q, Needed (orthGraph x) q) (he : EqualInBases b x) (C : Comp b x) :
    2 ≤ {e ∈ excEdges b x | Touches b x {C} e}.ncard := by
  have := incidence b hx hn he {C} (Set.singleton_nonempty C); rwa [Set.ncard_singleton] at this

/-- **The number of components** is less than the number of exceptional right angles, if there is a component. -/
theorem components_lt [Fintype V] (hx : IsKS x) (hn : ∀ q, Needed (orthGraph x) q) (he : EqualInBases b x) (o : ∃ v, ¬Standard b (x v)) :
    Nat.card (Comp b x) < (excEdges b x).ncard := by
  classical
  obtain ⟨v, hv⟩ := o
  have := incidence b hx hn he Set.univ ⟨(outGraph b x).connectedComponentMk ⟨v, hv⟩, trivial⟩
  rw [Set.ncard_univ] at this
  exact lt_of_lt_of_le (Nat.lt_of_succ_le this) (Set.ncard_le_ncard (fun e h => h.1) (Set.toFinite _))

/-- **Statement 1 of 050c**, at most 30 rays: at least two exceptional right angles, none of them in a base, each touches the outside. -/
theorem two_exceptions [Fintype V] (hx : IsKS x) (hn : ∀ q, Needed (orthGraph x) q) (he : EqualInBases b x) (h30 : Fintype.card V ≤ 30) :
    2 ≤ (excEdges b x).ncard ∧ Nat.card (Comp b x) < (excEdges b x).ncard ∧ (∃ v, ¬Standard b (x v)) ∧
      ∀ v w, Exceptional b (x v) (x w) → ¬∃ u, ⟪x v, x u⟫_ℝ = 0 ∧ ⟪x w, x u⟫_ℝ = 0 := by
  classical
  have o : ∃ v, ¬Standard b (x v) := by
    rcases outside_nonempty b hx hn he (by omega) with h | h
    · exact h
    · obtain ⟨σ, ε, f, -, hf, -⟩ := embedding b h
      have := Fintype.card_le_of_injective f hf
      rw [Fintype.card_fin] at this; omega
  refine ⟨?_, components_lt b hx hn he o, o, fun v w e ⟨u, h1, h2⟩ => e.2.2.2 (he v w u e.1 e.2.1 e.2.2.1 h1 h2)⟩
  obtain ⟨v, hv⟩ := o
  exact (component_two b hx hn he ((outGraph b x).connectedComponentMk ⟨v, hv⟩)).trans (Set.ncard_le_ncard (fun e h => h.1) (Set.toFinite _))

end ExceptionalProducts
