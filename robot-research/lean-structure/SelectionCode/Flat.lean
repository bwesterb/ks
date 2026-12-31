import SelectionCode.Cut

/-!
# Flat lists: the multigraph with a ground vertex (082b, section 4, formula (3))
-/

namespace SelectionCode

open Classical Module TriangleRules

section Comp
variable {W : Type} [Fintype W] (H : SimpleGraph W)

/-- The functions that are constant along the edges. -/
def loc : Submodule F2 (W → F2) where
  carrier := {f | ∀ i j, H.Adj i j → f i = f j}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun ha hb i j h => by simp [ha i j h, hb i j h]
  smul_mem' := fun r _ ha i j h => by simp [ha i j h]

/-- They are the functions on the components. -/
lemma finrank_loc : finrank F2 (loc H) = Nat.card H.ConnectedComponent := by
  have reach : ∀ f ∈ loc H, ∀ i j, H.Reachable i j → f i = f j := by
    rintro f hf i j ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hf _ _ h).trans ih
  let e : (H.ConnectedComponent → F2) ≃ₗ[F2] loc H :=
    { toFun := fun g => ⟨fun i => g (H.connectedComponentMk i), fun i j h => congrArg g (SimpleGraph.ConnectedComponent.sound h.reachable)⟩
      invFun := fun f c => c.lift f.1 fun i j p _ => reach f.1 f.2 i j ⟨p⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun g => funext fun c => by induction c using SimpleGraph.ConnectedComponent.ind; rfl
      right_inv := fun f => Subtype.ext (funext fun i => rfl) }
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
end Comp

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)}

omit [Fintype V] in
lemma row_ite (t : Finset V) (v : V) : row t v = if v ∈ t then 1 else 0 := rfl

/-- Subtract the value at the ground. -/
def shift (T : Finset (Finset V)) : (Option {t // t ∈ T} → F2) →ₗ[F2] {t // t ∈ T} → F2 where
  toFun f t := f (some t) + f none
  map_add' f g := by funext t; simp only [Pi.add_apply]; ring
  map_smul' r f := by funext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The difference of a function along the rays. -/
noncomputable def diff (T : Finset (Finset V)) : (Option {t // t ∈ T} → F2) →ₗ[F2] V → F2 := (comb T).comp (shift T)

omit [Fintype V] in
lemma range_diff : LinearMap.range (diff T) = LinearMap.range (comb T) := by
  refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨fun i => i.elim 0 f, by unfold diff; rw [LinearMap.comp_apply]; congr 1; funext t; simp [shift]⟩

omit [Fintype V] in
lemma diff_ends {v : V} {i j : Option {t // t ∈ T}} (h : IsEnds T v i j) (f : Option {t // t ∈ T} → F2) : diff T f v = f i + f j := by
  have e : diff T f v = ∑ t : {t // t ∈ T}, if v ∈ t.1 then f (some t) + f none else 0 := by
    change ∑ t : {t // t ∈ T}, (f (some t) + f none) * row t.1 v = _
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [row_ite]; split_ifs <;> simp
  have z : ∀ a : F2, a + a = 0 := by decide
  rw [e]
  obtain ⟨n, h⟩ := h
  simp only [h]
  rcases i with - | s <;> rcases j with - | t
  · exact absurd rfl n
  · simp only [reduceCtorEq, Option.some.injEq, false_or]
    rw [Finset.sum_ite_eq Finset.univ t]; simp [add_comm]
  · simp only [reduceCtorEq, Option.some.injEq, or_false]
    rw [Finset.sum_ite_eq Finset.univ s]; simp
  · have st : s ≠ t := fun e => n (by rw [e])
    simp only [Option.some.injEq]
    have : ∀ u : {t // t ∈ T}, (if s = u ∨ t = u then f (some u) + f none else 0) = (if s = u then f (some u) + f none else 0) + if t = u then f (some u) + f none else 0 := by
      intro u
      by_cases h1 : s = u
      · subst h1; simp [st.symm]
      · simp [h1]
    simp only [this, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq Finset.univ s, Finset.sum_ite_eq Finset.univ t]
    simp only [Finset.mem_univ, if_true]
    linear_combination z (f none)

omit [Fintype V] in
/-- Every ray in one or two bases has its two ends. -/
lemma exists_ends (hF : FlatBudget.Flat T) (hc : ∀ v, 1 ≤ (thr T v).card) (v : V) : ∃ i j, IsEnds T v i j := by
  have h2 : (thr T v).card ≤ 2 := by rw [show thr T v = NoFourfold.through T v by ext t; simp [thr, NoFourfold.through]]; exact hF v
  have mem : ∀ t : {t // t ∈ T}, v ∈ t.1 ↔ t.1 ∈ thr T v := fun t => by simp [thr, t.2]
  have h1 := hc v
  obtain h | h : (thr T v).card = 1 ∨ (thr T v).card = 2 := by omega
  · obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h
    have sT : s ∈ T := (Finset.mem_filter.1 (hs ▸ Finset.mem_singleton_self s : s ∈ thr T v)).1
    refine ⟨some ⟨s, sT⟩, none, by simp, fun t => ?_⟩
    rw [mem, hs, Finset.mem_singleton]
    simp [Subtype.ext_iff, eq_comm]
  · obtain ⟨s, t, st, hs⟩ := Finset.card_eq_two.1 h
    have sT : s ∈ T := (Finset.mem_filter.1 (hs ▸ Finset.mem_insert_self s {t} : s ∈ thr T v)).1
    have tT : t ∈ T := (Finset.mem_filter.1 (hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t) : t ∈ thr T v)).1
    refine ⟨some ⟨s, sT⟩, some ⟨t, tT⟩, by simpa using st, fun u => ?_⟩
    rw [mem, hs, Finset.mem_insert, Finset.mem_singleton]
    simp [Subtype.ext_iff, eq_comm]

lemma mem_loc_without (hF : FlatBudget.Flat T) (hc : ∀ v, 1 ≤ (thr T v).card) {U : Finset V} {f : Option {t // t ∈ T} → F2} :
    f ∈ loc (without T U) ↔ ∀ v ∉ U, diff T f v = 0 := by
  have z : ∀ a b : F2, a + b = 0 ↔ a = b := by decide
  constructor
  · intro h v hv
    obtain ⟨i, j, e⟩ := exists_ends hF hc v
    rw [diff_ends e, z]; exact h i j ⟨v, hv, e⟩
  · rintro h i j ⟨v, hv, e⟩
    rw [← z, ← diff_ends e]; exact h v hv

/-- The relations supported in `U`: components of `K - U` minus components of `K`. -/
theorem finrank_rel (hF : FlatBudget.Flat T) (hc : ∀ v, 1 ≤ (thr T v).card) (U : Finset V) : finrank F2 (rel T U) + comps T ∅ = comps T U := by
  have h := LinearMap.finrank_range_add_finrank_ker (K := F2) (V := ↥(loc (without T U))) (V₂ := V → F2) ((diff T).domRestrict (loc (without T U)))
  have e1 : LinearMap.range ((diff T).domRestrict (loc (without T U))) = rel T U := by
    ext g
    rw [mem_rel, ← range_diff]
    constructor
    · rintro ⟨f, rfl⟩; exact ⟨⟨f.1, rfl⟩, (mem_loc_without hF hc).1 f.2⟩
    · rintro ⟨⟨f, rfl⟩, h⟩; exact ⟨⟨f, (mem_loc_without hF hc).2 h⟩, rfl⟩
  have le : loc (without T ∅) ≤ loc (without T U) := fun f hf => (mem_loc_without hF hc).2 fun v _ => (mem_loc_without hF hc).1 hf v (Finset.notMem_empty v)
  have e2 : LinearMap.ker ((diff T).domRestrict (loc (without T U))) = (loc (without T ∅)).comap (loc (without T U)).subtype := by
    ext f
    rw [LinearMap.mem_ker, Submodule.mem_comap, mem_loc_without hF hc]
    exact ⟨fun h v _ => congrFun h v, fun h => funext fun v => h v (Finset.notMem_empty v)⟩
  rw [e1, e2, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe le), finrank_loc, finrank_loc] at h
  exact h

/-- **Formula (3)**: the rank of the labels in `U` is `|U| - components(K - U) + components(K)`. -/
theorem rk_comps (hF : FlatBudget.Flat T) (hc : ∀ v, 1 ≤ (thr T v).card) (U : Finset V) : rk T U + comps T U = U.card + comps T ∅ := by
  have := finrank_rel hF hc U
  have := rk_add_rel (T := T) U
  omega

omit [Fintype V] in
lemma without_all [Fintype V] : comps T Finset.univ = T.card + 1 := by
  have : without T Finset.univ = ⊥ := by ext i j; simp [without]
  unfold comps
  rw [this]
  have e : (⊥ : SimpleGraph (Option {t // t ∈ T})).ConnectedComponent ≃ Option {t // t ∈ T} :=
    (Equiv.ofBijective _ ⟨fun i j h => by
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact h
      cases p with
      | nil => rfl
      | cons h _ => exact h.elim, fun c => c.exists_rep⟩).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]

/-- **The dimension of the code by Euler's formula**: edges minus vertices plus components of `K`. -/
theorem dim_comps (hF : FlatBudget.Flat T) (hc : ∀ v, 1 ≤ (thr T v).card) : finrank F2 (code T) + (T.card + 1) = Fintype.card V + comps T ∅ := by
  have := rk_comps hF hc Finset.univ
  rwa [rk_univ, without_all, Finset.card_univ] at this

/-- **The words that vanish on `U`** (cycles of `K - U`): edges minus vertices plus components of `K - U`. -/
theorem dim_van (hF : FlatBudget.Flat T) (hc : ∀ v, 1 ≤ (thr T v).card) (U : Finset V) : finrank F2 (van T U) + (T.card + 1) + U.card = Fintype.card V + comps T U := by
  have := dim_comps hF hc
  have := rk_comps hF hc U
  have := rk_add_van (T := T) U
  omega

/-- **The words are the cycles of `K`**: parity zero at every base; the parity at the ground follows. -/
theorem parity_ground (hF : FlatBudget.Flat T) (hc : ∀ v, 1 ≤ (thr T v).card) {b : V → F2} (hb : b ∈ code T) : ∑ v with Private T v, b v = 0 := by
  have h : ∑ v, diff T (fun i => i.elim 0 fun _ => 1) v * b v = 0 := mem_range_comb.1 (range_diff (T := T) ▸ ⟨_, rfl⟩) b hb
  rw [← h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨i, j, e⟩ := exists_ends hF hc v
  rw [diff_ends e]
  have card : (thr T v).card = ({t : {t // t ∈ T} | i = some t ∨ j = some t} : Finset _).card := by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1; ext t
    simp only [thr, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨t, h1⟩, (e.2 ⟨t, h1⟩).1 h2, rfl⟩
    · rintro ⟨u, h1, rfl⟩; exact ⟨u.2, (e.2 u).2 h1⟩
  have n := e.1
  rcases i with - | s <;> rcases j with - | t
  · exact absurd rfl n
  · have : Private T v := by unfold Private; rw [card]; simp [Finset.filter_eq]
    simp [this]
  · have : Private T v := by unfold Private; rw [card]; simp [Finset.filter_eq]
    simp [this]
  · have st : s ≠ t := fun e => n (by rw [e])
    have : ¬Private T v := by
      unfold Private; rw [card]
      have : ({u : {t // t ∈ T} | some s = some u ∨ some t = some u} : Finset _) = {s, t} := by ext u; simp [eq_comm]
      rw [this, Finset.card_pair st]; decide
    have z : (1 : F2) + 1 = 0 := by decide
    simp [this, z]

end SelectionCode
