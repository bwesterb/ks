import SevenAndThree.Rigid

/-!
# 056bp24: three more bases after seven bases with all contacts

READ THIS.  `four_of_shown`: seven bases with the contacts of the table, and any three further bases: at least four colourings.  Nothing is assumed.  `fourColourings`, `fourteenBases`, `fourWithPole`:
the statements for any seven disjoint bases with all contacts; the only hypothesis is `OnePattern`, the search of 056bp23.
-/

open scoped InnerProductSpace
open TriangleRules ThirtyContacts Finset

namespace SevenAndThree

variable {V : Type} {x : V → E}

/-! ### Counting the colours -/

section
variable {old : Fin 21 → V} {X Y Z : E} {t C : ℝ} (h : Config x old X Y Z t C)
include h

open Classical in
/-- **At most twenty of the 24 colours fail** at three new bases. -/
theorem Config.fail_le {F : Fin 3 → Finset V} (hF : ∀ i, (orthGraph x).IsNClique 3 (F i)) : (univ.filter fun c : Fin 24 => ¬∃ y, Choice (orthGraph x) F (sel old c) y).card ≤ 20 := by
  obtain ⟨i, a, key⟩ := fail_cases h.sq hF
  choose s good sh using fun k => h.exists_shape (hF k)
  obtain ⟨m, hm, mk⟩ := (sh i).mark a
  obtain ⟨j, k, ij, ik, jk⟩ := fin3_two i
  refine le_trans (card_le_card fun c hc => ?_) (cover_le (good i) (good j) (good k) hm)
  have cov := fin3_cov i j k ij ik jk
  simp only [cover, mem_union, mem_inter]
  rcases key (sel old c) (mem_filter.1 hc).2 with ⟨l, d⟩ | f | ⟨l, n, ln, ⟨b, f⟩, b', f'⟩
  · have := (sh l).dead c d
    rcases cov l with rfl | rfl | rfl
    · simp only [this, true_or]
    · simp only [this, true_or, or_true]
    · simp only [this, true_or, or_true]
  · have := mk c f
    rw [mem_union] at this
    rcases this with q | q
    · simp only [q, true_or]
    · simp only [q, true_or, or_true]
  · have g := mem_union.1 ((sh l).forced c b f); have g' := mem_union.1 ((sh n).forced c b' f')
    rcases cov l with rfl | rfl | rfl <;> rcases cov n with rfl | rfl | rfl <;> first
      | exact absurd rfl ln
      | (rcases g with g | g <;> rcases g' with g' | g' <;> simp only [g, g', true_or, or_true, and_self])

open Classical in
/-- A choice gives a colouring of everything. -/
theorem Config.colouring {F : Fin 3 → Finset V} (hF : ∀ i, (orthGraph x).IsNClique 3 (F i)) {N : Finset (Finset V)} (hN : N.card ≤ 3) (sub : ∀ T ∈ N, ∃ i, F i = T) {c : Fin 24} (hc : ∃ y, Choice (orthGraph x) F (sel old c) y) :
    ∃ S : Set V, Independent (orthGraph x) S ∧ (∀ i, old i ∈ S ↔ (pal i).testBit c = false) ∧ ∀ T ∈ N, ∃ v ∈ T, v ∈ S := by
  obtain ⟨y, hy⟩ := hc
  choose idx hidx using fun T : N => sub T.1 T.2
  obtain ⟨S, s1, s2, s3, s4⟩ := repair (ι := N) (by rw [Fintype.card_coe]; omega) h.sq (F := fun T => T.1) (fun T => hidx T ▸ hF _) Subtype.val_injective (h.sel_independent c) (x := fun T => y (idx T))
    ⟨fun T => by have := hy.mem (idx T); rwa [hidx] at this, fun T => hy.free _, fun T T' d => hy.apart _ _ (by rw [hidx, hidx]; exact d)⟩
  refine ⟨S, s3, fun i => ⟨fun k => ?_, fun k => s1 ((h.sel_old i c).2 k)⟩, fun T hT => s4 ⟨T, hT⟩⟩
  rcases s2 k with k | ⟨T, e⟩
  · exact (h.sel_old i c).1 k
  · have := hy.free (idx T)
    simp only at e
    rw [e] at this; exact (h.sel_old i c).1 (h.selected this)

end

/-- Three bases that include all of `N`. -/
theorem pad {G : SimpleGraph V} {T0 : Finset V} (h0 : G.IsNClique 3 T0) (N : Finset (Finset V)) (hN : N.card ≤ 3) (hc : ∀ T ∈ N, G.IsNClique 3 T) : ∃ F : Fin 3 → Finset V, (∀ i, G.IsNClique 3 (F i)) ∧ ∀ T ∈ N, ∃ i, F i = T := by
  classical
  let e := N.equivFin
  refine ⟨fun i => if k : i.val < N.card then (e.symm ⟨i, k⟩).1 else T0, fun i => ?_, fun T hT => ⟨⟨(e ⟨T, hT⟩).1, (e ⟨T, hT⟩).2.trans_le hN⟩, ?_⟩⟩
  · by_cases k : i.val < N.card
    · simp only [k, dite_true]; exact hc _ (Subtype.prop _)
    · simp only [k, dite_false]; exact h0
  · have k : (e ⟨T, hT⟩).1 < N.card := (e ⟨T, hT⟩).2
    change (if k : (e ⟨T, hT⟩).1 < N.card then (e.symm ⟨(e ⟨T, hT⟩).1, k⟩).1 else T0) = T
    rw [dite_eq_left k, Fin.eta, Equiv.symm_apply_apply]

/-- Four members of a set of colours. -/
theorem four_of {P : Fin 24 → Prop} [DecidablePred P] (h : 4 ≤ (univ.filter P).card) : ∃ f : Fin 4 → Fin 24, Function.Injective f ∧ ∀ i, P (f i) := by
  obtain ⟨s, hs, c⟩ := exists_subset_card_eq h
  refine ⟨fun i => (s.equivFinOfCardEq c).symm i, fun i j e => (s.equivFinOfCardEq c).symm.injective (Subtype.ext e), fun i => (mem_filter.1 (hs (Subtype.prop ((s.equivFinOfCardEq c).symm i)))).2⟩

/-! ### The seven bases as 21 rays -/

/-- The 21 rays of seven bases: the ray `3 i + a` is `e i a`. -/
def rayOf (e : Fin 7 → Fin 3 → V) (n : Fin 21) : V := e ⟨n.val / 3, by omega⟩ ⟨n.val % 3, by omega⟩

/-- The number of the ray `e i a`. -/
def num (i : Fin 7) (a : Fin 3) : Fin 21 := ⟨3 * i.val + a.val, by omega⟩

theorem rayOf_num (e : Fin 7 → Fin 3 → V) (i : Fin 7) (a : Fin 3) : rayOf e (num i a) = e i a := by
  have h1 : (⟨(num i a).val / 3, by omega⟩ : Fin 7) = i := Fin.ext (show (3 * i.val + a.val) / 3 = i.val by omega)
  have h2 : (⟨(num i a).val % 3, by omega⟩ : Fin 3) = a := Fin.ext (show (3 * i.val + a.val) % 3 = a.val by omega)
  unfold rayOf; rw [h1, h2]

theorem num_rayOf : ∀ n : Fin 21, num ⟨n.val / 3, by omega⟩ ⟨n.val % 3, by omega⟩ = n := by decide

/-- The right angles are those of the table and those in the bases. -/
theorem edge_table : ∀ i j : Fin 7, ∀ a b : Fin 3, edge (num i a) (num j b) = true ↔ (i = j ∧ a ≠ b) ∨ (i ≠ j ∧ a = slot i j ∧ b = slot j i) := by decide +kernel

/-- **The exact coordinates** of seven bases with the contacts of the table. -/
theorem config_shown (hx : RealRays x) {e : Fin 7 → Fin 3 → V} (he : SevenContacts x e) (s : AsShown x e) : ∃ X Y Z t C, Config x (rayOf e) X Y Z t C := by
  refine config_of hx.1 hx.2 (fun m n k => ?_) fun m n k => ?_
  · obtain ⟨h1, h2⟩ := he.disjoint _ _ _ _ k
    rw [← num_rayOf m, ← num_rayOf n, h1, h2]
  · rw [← num_rayOf m, ← num_rayOf n] at k ⊢
    rw [rayOf_num, rayOf_num]
    rcases (edge_table _ _ _ _).1 k with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · rw [← h1]; exact he.base _ _ _ h2
    · rw [h2, h3]; exact s _ _ h1

/-- Selections with the right old rays are colourings. -/
theorem colours_of {e : Fin 7 → Fin 3 → V} {X Y Z : E} {t C : ℝ} (h : Config x (rayOf e) X Y Z t C) {N : Finset (Finset V)} {c : Fin 24} {S : Set V} (s1 : Independent (orthGraph x) S)
    (s2 : ∀ i, rayOf e i ∈ S ↔ (pal i).testBit c = false) (s3 : ∀ T ∈ N, ∃ v ∈ T, v ∈ S) : Colours x e N S where
  independent := s1
  triangle := fun i j k a b d h1 h2 h3 => by
    rw [← rayOf_num e i a, ← rayOf_num e j b] at h1; rw [← rayOf_num e i a, ← rayOf_num e k d] at h2; rw [← rayOf_num e j b, ← rayOf_num e k d] at h3
    rw [← rayOf_num e i a, ← rayOf_num e j b, ← rayOf_num e k d, s2, s2, s2]
    exact pal_hit _ _ _ ((h.adj _ _).1 h1) ((h.adj _ _).1 h2) ((h.adj _ _).1 h3) c
  new := s3

/-- Different colours select different old rays. -/
theorem differ {e : Fin 7 → Fin 3 → V} {c d : Fin 24} (cd : c ≠ d) {S S' : Set V} (h : ∀ i, rayOf e i ∈ S ↔ (pal i).testBit c = false) (h' : ∀ i, rayOf e i ∈ S' ↔ (pal i).testBit d = false) : ∃ i a, ¬(e i a ∈ S ↔ e i a ∈ S') := by
  by_contra k; push Not at k
  refine cd (pal_diff c d fun i => ?_)
  have := k ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩
  change rayOf e i ∈ S ↔ rayOf e i ∈ S' at this
  rw [h, h'] at this
  cases m : (pal i).testBit c <;> cases n : (pal i).testBit d <;> simp_all

/-- **056bp24 for the table**: at least four colourings with any three further bases. -/
theorem four_of_shown (hx : RealRays x) {e : Fin 7 → Fin 3 → V} (he : SevenContacts x e) (s : AsShown x e) (N : Finset (Finset V)) (hN : N.card ≤ 3) (hc : ∀ T ∈ N, (orthGraph x).IsNClique 3 T) :
    ∃ S : Fin 4 → Set V, (∀ m, Colours x e N (S m)) ∧ ∀ m n, m ≠ n → ∃ i a, ¬(e i a ∈ S m ↔ e i a ∈ S n) := by
  classical
  obtain ⟨X, Y, Z, t, C, h⟩ := config_shown hx he s
  have h0 : (orthGraph x).IsNClique 3 {e 0 0, e 0 1, e 0 2} := SimpleGraph.is3Clique_iff.2 ⟨_, _, _, h.adj_of (he.base 0 0 1 (by decide)), h.adj_of (he.base 0 0 2 (by decide)), h.adj_of (he.base 0 1 2 (by decide)), rfl⟩
  obtain ⟨F, hF, sub⟩ := pad h0 N hN hc
  have le := h.fail_le hF
  have four : 4 ≤ (univ.filter fun c : Fin 24 => ∃ y, Choice (orthGraph x) F (sel (rayOf e) c) y).card := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 24))) fun c => ∃ y, Choice (orthGraph x) F (sel (rayOf e) c) y
    rw [card_univ, Fintype.card_fin] at this; omega
  obtain ⟨f, fi, hf⟩ := four_of four
  choose S s1 s2 s3 using fun m => h.colouring hF hN sub (hf m)
  exact ⟨S, fun m => colours_of h (s1 m) (s2 m) (s3 m), fun m n mn => differ (fi.ne mn) (s2 m) (s2 n)⟩

/-! ### A prescribed ray -/

theorem pole_checks : (∀ i j : Fin 21, i ≠ j → 4 ≤ ones 24 (okay (crossN (residue i) (residue j)))) ∧ ∀ i : Fin 22, 4 ≤ ones 24 (pal' i) := by decide +kernel

/-- For the table: at least four colourings of the eleven bases leave a given ray `v` available. -/
theorem pole_of_shown (hx : RealRays x) {e : Fin 7 → Fin 3 → V} (he : SevenContacts x e) (s : AsShown x e) (v : V) :
    ∃ S : Fin 4 → Set V, (∀ m, Colours x e ∅ (S m) ∧ Available (orthGraph x) (S m) v) ∧ ∀ m n, m ≠ n → ∃ i a, ¬(e i a ∈ S m ↔ e i a ∈ S n) := by
  classical
  obtain ⟨X, Y, Z, t, C, h⟩ := config_shown hx he s
  have key : ∃ n : ℕ, 4 ≤ ones 24 n ∧ ∀ c : Fin 24, n.testBit c = true → Available (orthGraph x) (sel (rayOf e) c) v := by
    by_cases a : ∃ i j, i ≠ j ∧ (orthGraph x).Adj v (rayOf e i) ∧ (orthGraph x).Adj v (rayOf e j)
    · obtain ⟨i, j, ij, vi, vj⟩ := a
      exact ⟨_, pole_checks.1 i j ij, h.okay_sound (Near.cross h.cubic (h.near i) (h.near j) (h.ne_zero v) (indep h.ne_zero h.lines (h.injective.ne ij)) vi.2 vj.2)⟩
    · push Not at a
      by_cases b : ∃ i, (orthGraph x).Adj v (rayOf e i)
      · obtain ⟨i, vi⟩ := b
        exact ⟨_, pole_checks.2 i.castSucc, h.single_sound ⟨fun j hj => by_contra fun n => a i j (fun e => n (by rw [e]; rfl)) vi hj, fun _ => ⟨i, rfl, vi⟩⟩⟩
      · exact ⟨_, pole_checks.2 (Fin.last 21), h.single_sound ⟨fun j hj => absurd ⟨j, hj⟩ b, fun k => absurd k (lt_irrefl _)⟩⟩
  obtain ⟨n, hn, sound⟩ := key
  rw [← card_bitsOf] at hn
  obtain ⟨f, fi, hf⟩ := four_of (P := fun j : Fin 24 => n.testBit j = true) hn
  exact ⟨fun m => sel (rayOf e) (f m), fun m => ⟨colours_of h (h.sel_independent _) (fun i => h.sel_old i _) (fun T hT => absurd hT (notMem_empty _)), sound _ (hf m)⟩,
    fun m n mn => differ (fi.ne mn) (fun i => h.sel_old i _) fun i => h.sel_old i _⟩

/-! ### Seven bases in any order -/

/-- Another order of the bases and of their rays. -/
theorem SevenContacts.permute {e : Fin 7 → Fin 3 → V} (he : SevenContacts x e) (σ : Equiv.Perm (Fin 7)) (τ : Fin 7 → Equiv.Perm (Fin 3)) : SevenContacts x fun i a => e (σ i) (τ i a) where
  base := fun i a b ab => he.base _ _ _ ((τ i).injective.ne ab)
  disjoint := fun i j a b k => by
    obtain ⟨h1, h2⟩ := he.disjoint _ _ _ _ k
    obtain rfl := σ.injective h1
    exact ⟨rfl, (τ i).injective h2⟩
  contact := fun i j ij => by
    obtain ⟨a, b, h⟩ := he.contact (σ i) (σ j) (σ.injective.ne ij)
    exact ⟨(τ i).symm a, (τ j).symm b, by simpa using h⟩

theorem unpermute {e : Fin 7 → Fin 3 → V} (σ : Equiv.Perm (Fin 7)) (τ : Fin 7 → Equiv.Perm (Fin 3)) (i : Fin 7) (a : Fin 3) : e (σ (σ.symm i)) (τ (σ.symm i) ((τ (σ.symm i)).symm a)) = e i a := by simp

theorem Colours.permute {e : Fin 7 → Fin 3 → V} {σ : Equiv.Perm (Fin 7)} {τ : Fin 7 → Equiv.Perm (Fin 3)} {N : Finset (Finset V)} {S : Set V} (h : Colours x (fun i a => e (σ i) (τ i a)) N S) : Colours x e N S where
  independent := h.independent
  triangle := fun i j k a b c => by
    have := h.triangle (σ.symm i) (σ.symm j) (σ.symm k) ((τ (σ.symm i)).symm a) ((τ (σ.symm j)).symm b) ((τ (σ.symm k)).symm c)
    simpa only [unpermute] using this
  new := h.new

/-- **056bp24**, from the search of 056bp23. -/
theorem fourColourings (H : OnePattern) : FourColourings := fun V x e hx he N hN hc => by
  obtain ⟨σ, τ, s⟩ := H V x e hx he
  obtain ⟨S, h1, h2⟩ := four_of_shown hx (he.permute σ τ) s N hN hc
  exact ⟨S, fun m => (h1 m).permute, fun m n mn => let ⟨i, a, k⟩ := h2 m n mn; ⟨_, _, k⟩⟩

/-- **A prescribed ray**, from the search of 056bp23. -/
theorem fourWithPole (H : OnePattern) : FourWithPole := fun V x e hx he v => by
  obtain ⟨σ, τ, s⟩ := H V x e hx he
  obtain ⟨S, h1, h2⟩ := pole_of_shown hx (he.permute σ τ) s v
  exact ⟨S, fun m => ⟨(h1 m).1.permute, (h1 m).2⟩, fun m n mn => let ⟨i, a, k⟩ := h2 m n mn; ⟨_, _, k⟩⟩

/-! ### Fourteen bases -/

/-- The eleven triangles of the 21 rays: seven bases and four transverse triples. -/
def eleven : Finset (Finset (Fin 21)) := {{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {9, 10, 11}, {12, 13, 14}, {15, 16, 17}, {18, 19, 20}, {0, 3, 6}, {1, 12, 15}, {4, 10, 16}, {7, 11, 14}}

theorem eleven_ok : eleven.card = 11 ∧ ∀ T ∈ eleven, T.card = 3 ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → edge i j = true := by
  refine ⟨by decide, ?_⟩
  simp only [eleven, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **056bp24, the consequence**: no uncolourable rays with at most fourteen bases contain seven disjoint bases with all contacts. -/
theorem fourteenBases (H : OnePattern) : FourteenBases := fun V _ x ks le ⟨e, he⟩ => by
  classical
  obtain ⟨σ, τ, s⟩ := H V x e ⟨ks.ne_zero, ks.not_parallel⟩ he
  have hx : RealRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  replace he := he.permute σ τ
  revert he s
  generalize (fun i a => e (σ i) (τ i a)) = e'
  intro s he
  obtain ⟨X, Y, Z, t, C, h⟩ := config_shown hx he s
  -- eleven of the bases are on the old rays
  set old := eleven.image fun T => T.image (rayOf e') with hold
  have c11 : old.card = 11 := by rw [hold, card_image_of_injective _ (image_injective h.injective), eleven_ok.1]
  have mem : ∀ T, T ∈ EndPrices.bases (orthGraph x) ↔ (orthGraph x).IsNClique 3 T := fun T => by unfold EndPrices.bases; exact SimpleGraph.mem_cliqueFinset_iff
  have sub : old ⊆ EndPrices.bases (orthGraph x) := fun T hT => by
    obtain ⟨T', h', rfl⟩ := mem_image.1 hT
    obtain ⟨c, k⟩ := eleven_ok.2 T' h'
    rw [mem]
    refine ⟨fun v hv w hw vw => ?_, by rw [card_image_of_injective _ h.injective, c]⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv; obtain ⟨j, hj, rfl⟩ := mem_image.1 hw
    exact (h.adj i j).2 (k i hi j hj fun e => vw (by rw [e]))
  obtain ⟨S, h1, -⟩ := four_of_shown hx he s (EndPrices.bases (orthGraph x) \ old) (by rw [card_sdiff_of_subset sub, c11]; omega) fun T hT => (mem T).1 (mem_sdiff.1 hT).1
  obtain ⟨u, v, w, uv, uw, vw, a1, a2, a3, nu, nv, nw⟩ := ks.uncolourable (S 0) fun v hv w hw ne z => (h1 0).independent v hv w hw ⟨ne, z⟩
  have T3 : ({u, v, w} : Finset V) ∈ EndPrices.bases (orthGraph x) := (mem _).2 (SimpleGraph.is3Clique_iff.2 ⟨u, v, w, ⟨uv, a1⟩, ⟨uw, a2⟩, ⟨vw, a3⟩, rfl⟩)
  by_cases o : ({u, v, w} : Finset V) ∈ old
  · obtain ⟨T', h', k⟩ := mem_image.1 o
    have r : ∀ z ∈ ({u, v, w} : Finset V), ∃ i a, e' i a = z := fun z hz => by
      rw [← k] at hz; obtain ⟨i, -, rfl⟩ := mem_image.1 hz; exact ⟨_, _, rfl⟩
    obtain ⟨i, a, rfl⟩ := r u (by simp); obtain ⟨j, b, rfl⟩ := r v (by simp); obtain ⟨l, c, rfl⟩ := r w (by simp)
    rcases (h1 0).triangle i j l a b c ⟨uv, a1⟩ ⟨uw, a2⟩ ⟨vw, a3⟩ with q | q | q
    exacts [nu q, nv q, nw q]
  · obtain ⟨z, hz, zS⟩ := (h1 0).new _ (mem_sdiff.2 ⟨T3, o⟩)
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [nu zS, nv zS, nw zS]

end SevenAndThree
