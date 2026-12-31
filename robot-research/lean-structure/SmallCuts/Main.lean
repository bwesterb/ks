import SmallCuts.FourEdges

/-! # Main theorems (054b, 054c)

`x` is a critical system (`OneCut.RayCritical`) with at most 31 rays.  Named inputs: `h20 : ThreeLoose.ZeroNeeds 20`, `h23 : ForcedOne.OneNeeds 23`. -/

open Classical
open scoped InnerProductSpace
open TriangleRules BowTies OneCut

namespace SmallCuts

variable {V : Type} [Fintype V] {x : V → E} {S : Set V}

omit [Fintype V] in
theorem crossingBases_compl : crossingBases x Sᶜ = crossingBases x S := by
  ext R
  simp only [crossingBases, Set.mem_ofPred_eq, Set.mem_compl_iff, not_not]
  constructor <;> rintro ⟨T, h1, h2, h3, h4⟩ <;> exact ⟨T, h1, h2, h4, h3⟩

omit [Fintype V] in
/-- The single ray of a crossing base. -/
theorem apex_of {R : Set V} (h : R ∈ crossingBases x S) : ∃ v y z, R = {v, y, z} ∧ Orth x v y ∧ Orth x v z ∧ Orth x y z ∧ (v ∈ S ↔ y ∉ S) ∧ (v ∈ S ↔ z ∉ S) := by
  obtain ⟨T, hT, rfl, ⟨i, hi⟩, j, hj⟩ := h
  obtain ⟨i, j, k, ij, ik, jk, h⟩ := crossing (S := S) (T := T) (fun h => hj (h j)) (fun h => h i hi)
  refine ⟨T i, T j, T k, ?_, hT i j ij, hT i k ik, hT j k jk, by tauto, by tauto⟩
  have all : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ l, l = i ∨ l = j ∨ l = k := by decide
  ext w
  constructor
  · rintro ⟨l, rfl⟩
    rcases all i j k ij ik jk l with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

/-- The right angle across as an element of `across`. -/
noncomputable def edge (S : Set V) (u w : V) : V × V := if u ∈ S then (u, w) else (w, u)

omit [Fintype V] in
theorem edge_mem {u w : V} (o : Orth x u w) (h : u ∈ S ↔ w ∉ S) : edge S u w ∈ across x S := by
  unfold edge
  split
  · next k => exact ⟨k, h.1 k, o⟩
  · next k => exact ⟨not_not.1 fun k' => k (h.2 k'), k, sym0 o⟩

omit [Fintype V] in
theorem edge_at {u w : V} : (edge S u w).1 = u ∨ (edge S u w).2 = u := by
  unfold edge; split <;> simp

omit [Fintype V] in
theorem edge_inj {u w u' w' : V} (h : edge S u w = edge S u' w') : (u = u' ∧ w = w') ∨ (u = w' ∧ w = u') := by
  unfold edge at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;> tauto

theorem other (h : 4 ≤ S.ncard) (v : V) : ∃ a ∈ S, a ≠ v := by
  by_contra k
  push Not at k
  have := Set.ncard_le_ncard (t := {v}) (fun w hw => k w hw) (Set.toFinite _)
  rw [Set.ncard_singleton] at this
  omega

/-- **054c, items 2 and 3.**  A cut of four right angles with at least four rays on both sides.  Let `T` be the suitable side.
* No base meets both sides: `T` is the six-ray or the eight-ray shape, and contains a private base.
* One base meets both: `T` is a ray and a private base (4 rays), or a ray and two joined private bases (7 rays).
* Two bases meet both: two rays `p`, `q`, one in each, cut the graph; `T`, with `p` and `q` added, is a small side of 054b; `T` has 8 rays, or 9 and then
  there are exactly 31 rays.
There are no other cases. -/
theorem four_edges (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23) (hn : Fintype.card V ≤ 31)
    (hS : 4 ≤ S.ncard) (hS' : 4 ≤ Sᶜ.ncard) (h : (across x S).ncard = 4) : ∃ T, (T = S ∨ T = Sᶜ) ∧
      (((crossingBases x S).ncard = 0 ∧ (IsJoinedPair x T ∧ T.ncard = 6 ∨ IsFork x T ∧ T.ncard = 8) ∧ ∃ B ⊆ T, PrivateBase x B) ∨
        ((crossingBases x S).ncard = 1 ∧ IsRayAnd x T) ∨
        ((crossingBases x S).ncard = 2 ∧ ∃ p q, Sides2 x p q (Tᶜ ∪ {p, q}) (T ∪ {p, q}) ∧ Table2 x p q (Tᶜ ∪ {p, q}) (T ∪ {p, q}) ∧
          (T.ncard = 8 ∨ T.ncard = 9 ∧ Fintype.card V = 31))) := by
  have hr := hx.ks.isRays
  rcases Set.eq_empty_or_nonempty (crossingBases x S) with h0 | ⟨R, hR⟩
  · -- no crossing base
    obtain ⟨f, inj, e⟩ := four_list h
    have mem : ∀ i, f i ∈ across x S := fun i => by rw [e]; exact ⟨i, rfl⟩
    have C : Cut4 x S (fun i => (f i).1) fun i => (f i).2 := by
      refine ⟨fun i j h1 h2 => inj (Prod.ext h1 h2), fun i => (mem i).1, fun i => (mem i).2.1, fun i => (mem i).2.2, fun p hp q hq o => ?_, fun T hT => ?_⟩
      · have : (p, q) ∈ across x S := ⟨hp, hq, o⟩
        rw [e] at this
        obtain ⟨i, hi⟩ := this
        exact ⟨i, by simp [hi], by simp [hi]⟩
      · by_contra k
        push Not at k
        have : Set.range T ∈ crossingBases x S := ⟨T, hT, rfl, k.2, k.1⟩
        rw [h0] at this
        exact this
    have size : ∀ {T : Set V}, (IsJoinedPair x T ∨ IsFork x T) → (IsJoinedPair x T ∧ T.ncard = 6 ∨ IsFork x T ∧ T.ncard = 8) := by
      rintro T (h | h)
      · obtain ⟨f, hf, -⟩ := id h; exact Or.inl ⟨h, hf.card⟩
      · obtain ⟨f, hf, -⟩ := id h; exact Or.inr ⟨h, hf.card⟩
    rcases C.big hx h20 h23 with b | b
    · have := C.core hx h20 h23 hn b hS'
      exact ⟨_, Or.inr rfl, Or.inl ⟨by rw [h0]; simp, size this.1, this.2⟩⟩
    · have := C.symm.core hx h20 h23 hn b (by rwa [compl_compl])
      rw [compl_compl] at this
      exact ⟨_, Or.inl rfl, Or.inl ⟨by rw [h0]; simp, size this.1, this.2⟩⟩
  obtain ⟨v, y, z, eR, vy, vz, yz, hy, hz⟩ := apex_of hR
  -- a crossing base takes all right angles across at its single ray
  have only : ∀ v y z, Orth x v y → Orth x v z → Orth x y z → (v ∈ S ↔ y ∉ S) → (v ∈ S ↔ z ∉ S) → ∀ w, Orth x v w → (v ∈ S ↔ w ∉ S) → w = y ∨ w = z := by
    intro v y z vy vz yz hy hz w vw hw
    by_contra k
    push Not at k
    have h1 := at_ray hx h20 h23 hn v (other hS v) (other hS' v)
    have ne : ∀ {w w'}, w ≠ w' → Orth x v w → edge S v w ≠ edge S v w' := fun h o e => by
      rcases edge_inj e with e | e
      exacts [h e.2, hr.ne_of_orth o e.2.symm]
    have sub : ({edge S v y, edge S v z, edge S v w} : Set (V × V)) ⊆ across x S ∩ {e | e.1 = v ∨ e.2 = v} := by
      rintro _ (rfl | rfl | rfl)
      exacts [⟨edge_mem vy hy, edge_at⟩, ⟨edge_mem vz hz, edge_at⟩, ⟨edge_mem vw hw, edge_at⟩]
    have h3 := Set.ncard_le_ncard sub (Set.toFinite _)
    rw [Set.ncard_eq_three.2 ⟨_, _, _, ne (hr.ne_of_orth yz) vy, ne k.1.symm vy, ne k.2.symm vz, rfl⟩] at h3
    omega
  have onlyv := only v y z vy vz yz hy hz
  by_cases two : ∃ R' ∈ crossingBases x S, R' ≠ R
  · -- two crossing bases
    obtain ⟨R', hR', ne⟩ := two
    obtain ⟨v', y', z', eR', vy', vz', yz', hy', hz'⟩ := apex_of hR'
    have onlyv' := only v' y' z' vy' vz' yz' hy' hz'
    have same : ∀ {v y z v' y' z' : V}, Orth x v' y' → Orth x v' z' → Orth x y' z' → (∀ w, Orth x v w → (v ∈ S ↔ w ∉ S) → w = y ∨ w = z) →
        (v' ∈ S ↔ y' ∉ S) → (v' ∈ S ↔ z' ∉ S) → v = v' → ({v', y', z'} : Set V) = {v, y, z} := by
      rintro v y z v' y' z' o1 o2 o3 on h1 h2 rfl
      have n := hr.ne_of_orth o3
      rcases on y' o1 h1 with rfl | rfl <;> rcases on z' o2 h2 with rfl | rfl
      exacts [(n rfl).elim, rfl, by rw [Set.pair_comm], (n rfl).elim]
    have vv : v ≠ v' := fun e => ne (by rw [eR, eR']; exact same vy' vz' yz' onlyv hy' hz' e)
    have eq3 : ∀ {a b c d : V}, Orth x a b → Orth x a c → Orth x b c → Orth x a d → Orth x b d → c = d := base_unique hr
    have cr : ∀ {w w'}, Orth x v w → Orth x v' w' → (w = y ∨ w = z) → (w' = y' ∨ w' = z') → edge S v w ≠ edge S v' w' := by
      intro w w' o o' hw hw' e
      rcases edge_inj e with e | ⟨e1, e2⟩
      · exact vv e.1
      -- the two bases have two rays in common
      apply ne
      rw [eR, eR']
      have third : ∀ {y z y' z' : V}, Orth x v y → Orth x v z → Orth x y z → Orth x v' y' → Orth x v' z' → Orth x y' z' → y = v' → v = y' →
          ({v, y, z} : Set V) = {v', y', z'} := by
        intro y z y' z' a1 a2 a3 b1 b2 b3 e2 e1
        subst e1 e2
        rw [eq3 a1 a2 a3 b3 b2, Set.insert_comm]
      rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
      · exact (third vy vz yz vy' vz' yz' e2 e1).symm
      · rw [Set.pair_comm y']; exact (third vy vz yz vz' vy' (sym0 yz') e2 e1).symm
      · rw [Set.pair_comm y]; exact (third vz vy (sym0 yz) vy' vz' yz' e2 e1).symm
      · rw [Set.pair_comm y, Set.pair_comm y']; exact (third vz vy (sym0 yz) vz' vy' (sym0 yz') e2 e1).symm
    have ne' : ∀ {v w w'}, w ≠ w' → Orth x v w → edge S v w ≠ edge S v w' := fun h o e => by
      rcases edge_inj e with e | e
      exacts [h e.2, hr.ne_of_orth o e.2.symm]
    have all : {edge S v y, edge S v z, edge S v' y', edge S v' z'} = across x S := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · rintro _ (rfl | rfl | rfl | rfl)
        exacts [edge_mem vy hy, edge_mem vz hz, edge_mem vy' hy', edge_mem vz' hz']
      · rw [h, ncard4 (ne' (hr.ne_of_orth yz) vy) (cr vy vy' (Or.inl rfl) (Or.inl rfl)) (cr vy vz' (Or.inl rfl) (Or.inr rfl))
          (cr vz vy' (Or.inr rfl) (Or.inl rfl)) (cr vz vz' (Or.inr rfl) (Or.inr rfl)) (ne' (hr.ne_of_orth yz') vy')]
    have cross : ∀ u ∈ S, ∀ w ∉ S, Orth x u w → (u = v ∨ u = v') ∨ w = v ∨ w = v' := by
      intro u hu w hw o
      have : (u, w) ∈ across x S := ⟨hu, hw, o⟩
      rw [← all] at this
      have at' : ∀ {v y}, (u, w) = edge S v y → u = v ∨ w = v := fun {v y} e => by have := edge_at (S := S) (u := v) (w := y); rwa [← e] at this
      rcases this with e | e | e | e <;> rcases at' e with e | e <;> tauto
    have C : Cut2 x v v' S := by
      refine ⟨vv, ?_, cross⟩
      rintro r (rfl | rfl)
      exacts [⟨y, z, vy, vz, yz, hy, hz, onlyv⟩, ⟨y', z', vy', vz', yz', hy', hz', onlyv'⟩]
    obtain ⟨npq, tab⟩ := (C.sides hS hS').table hx h20 h23 hn
    have c2 : (crossingBases x S).ncard = 2 := by
      rw [Set.ncard_eq_two]
      refine ⟨R, R', ne.symm, Set.Subset.antisymm ?_ (by rintro _ (rfl | rfl) <;> assumption)⟩
      intro R'' h''
      obtain ⟨v'', y'', z'', e'', vy'', vz'', yz'', hy'', hz''⟩ := apex_of h''
      by_cases k1 : v = v''
      · exact Or.inl (by rw [e'', eR]; exact same vy'' vz'' yz'' onlyv hy'' hz'' k1)
      by_cases k2 : v' = v''
      · exact Or.inr (by rw [Set.mem_singleton_iff, e'', eR']; exact same vy'' vz'' yz'' onlyv' hy'' hz'' k2)
      exfalso
      have in2 : ∀ w, Orth x v'' w → (v'' ∈ S ↔ w ∉ S) → w = v ∨ w = v' := by
        intro w o hw
        by_cases k : v'' ∈ S
        · exact (cross v'' k w (hw.1 k) o).resolve_left fun h => h.elim (fun e => k1 e.symm) fun e => k2 e.symm
        · exact (cross w (not_not.1 fun h => k (hw.2 h)) v'' k (sym0 o)).resolve_right fun h => h.elim (fun e => k1 e.symm) fun e => k2 e.symm
      have n := hr.ne_of_orth yz''
      rcases in2 _ vy'' hy'' with rfl | rfl <;> rcases in2 _ vz'' hz'' with rfl | rfl
      exacts [n rfl, npq yz'', npq (sym0 yz''), n rfl]
    have pc : ({v', v} : Set V) = {v, v'} := Set.pair_comm _ _
    have sw := C.sides hS hS'
    rcases tab with t | t | t | t
    · exact ⟨S, Or.inl rfl, Or.inr (Or.inr ⟨c2, v, v', sw, t, C.core hx h23 npq t⟩)⟩
    · rw [← pc] at t sw
      exact ⟨S, Or.inl rfl, Or.inr (Or.inr ⟨c2, v', v, sw.swap, t, C.swap.core hx h23 (fun o => npq (sym0 o)) t⟩)⟩
    · have t' : Table2 x v v' (Sᶜᶜ ∪ {v, v'}) (Sᶜ ∪ {v, v'}) := by rwa [compl_compl]
      exact ⟨Sᶜ, Or.inr rfl, Or.inr (Or.inr ⟨c2, v, v', by rw [compl_compl]; exact sw.symm, t', C.symm.core hx h23 npq t'⟩)⟩
    · rw [← pc] at t sw
      have t' : Table2 x v' v (Sᶜᶜ ∪ {v', v}) (Sᶜ ∪ {v', v}) := by rwa [compl_compl]
      exact ⟨Sᶜ, Or.inr rfl, Or.inr (Or.inr ⟨c2, v', v, by rw [compl_compl]; exact sw.symm.swap, t', C.symm.swap.core hx h23 (fun o => npq (sym0 o)) t'⟩)⟩
  · -- one crossing base
    push Not at two
    have c1 : crossingBases x S = {R} := Set.eq_singleton_iff_unique_mem.2 ⟨hR, two⟩
    have key : ∀ {S : Set V}, 4 ≤ S.ncard → 4 ≤ Sᶜ.ncard → (across x S).ncard = 4 → crossingBases x S = {R} → v ∈ S → y ∉ S → z ∉ S →
        (∀ w, Orth x v w → w ∉ S → w = y ∨ w = z) → IsRayAnd x S := by
      intro S hS hS' h c1 vS yS zS only
      have n := hr.ne_of_orth yz
      have sub : ({(v, y), (v, z)} : Set (V × V)) ⊆ across x S := by
        rintro _ (rfl | rfl)
        exacts [⟨vS, yS, vy⟩, ⟨vS, zS, vz⟩]
      have h2 : (across x S \ {(v, y), (v, z)}).ncard = 2 := by
        have := Set.ncard_sdiff_add_ncard_of_subset sub (Set.toFinite _)
        rw [Set.ncard_pair (fun e => n (congrArg Prod.snd e)), h] at this
        omega
      obtain ⟨e, f, -, ef⟩ := Set.ncard_eq_two.1 h2
      have mem : ∀ i : Fin 2, ![e, f] i ∈ across x S \ {(v, y), (v, z)} := by
        intro i; rw [ef]; fin_cases i <;> simp
      have C : Cut1 x v S (insert v Sᶜ) (fun i => (![e, f] i).1) fun i => (![e, f] i).2 := by
        refine ⟨fun w => ?_, fun w => ?_, fun i => (mem i).1.1, fun i => Or.inr (mem i).1.2.1, fun i k => ?_, fun i k => (mem i).1.2.1 (k ▸ vS), fun i => (mem i).1.2.2,
          fun p hp q hq pv qv o => ?_, fun T hT => ?_⟩
        · by_cases k : w ∈ S
          exacts [Or.inl k, Or.inr (Or.inr k)]
        · constructor
          · rintro ⟨h1, h2 | h2⟩
            exacts [h2, absurd h1 h2]
          · rintro rfl; exact ⟨vS, Or.inl rfl⟩
        · have o := (mem i).1.2.2
          rw [k] at o
          apply (mem i).2
          rcases only _ o (mem i).1.2.1 with e' | e'
          exacts [Or.inl (Prod.ext k e'), Or.inr (Prod.ext k e')]
        · have : (p, q) ∈ across x S \ {(v, y), (v, z)} := ⟨⟨hp, hq.resolve_left qv, o⟩, by
            rintro (h | h) <;> exact pv (congrArg Prod.fst h)⟩
          rw [ef] at this
          rcases this with h | h
          exacts [⟨0, congrArg Prod.fst h, congrArg Prod.snd h⟩, ⟨1, congrArg Prod.fst h, congrArg Prod.snd h⟩]
        · by_contra k
          push Not at k
          obtain ⟨⟨i, hi⟩, j, hj⟩ := k
          have hj' : T j ∈ S := by_contra fun h => hj (Or.inr h)
          have : Set.range T ∈ crossingBases x S := ⟨T, hT, rfl, ⟨j, hj'⟩, i, hi⟩
          rw [c1, Set.mem_singleton_iff, eR] at this
          have : T j ∈ ({v, y, z} : Set V) := this ▸ ⟨j, rfl⟩
          rcases this with e | e | e
          exacts [hj (Or.inl e), yS (e ▸ hj'), zS (e ▸ hj')]
      have cp : Copy x v (insert v Sᶜ) := ⟨y, Or.inr yS, z, Or.inr zS, vy, vz, yz, fun w hw o => by
        rcases hw with rfl | hw
        exacts [(not_orth_self hr _ o).elim, only w o hw]⟩
      rcases C.big hx h20 h23 with b | b
      · exact (C.copy_small hx h20 h23 hn b (by rw [Set.ncard_insert_of_notMem (show v ∉ Sᶜ from fun k => k vS) (Set.toFinite _)]; omega) cp).elim
      · exact C.symm.copy_large hx h20 h23 hn b hS cp
    have c1' : (crossingBases x S).ncard = 1 := by rw [c1, Set.ncard_singleton]
    by_cases vS : v ∈ S
    · exact ⟨S, Or.inl rfl, Or.inr (Or.inl ⟨c1', key hS hS' h c1 vS (hy.1 vS) (hz.1 vS) fun w o hw => onlyv w o (iff_of_true vS hw)⟩)⟩
    · have y' : y ∈ S := by tauto
      have z' : z ∈ S := by tauto
      exact ⟨Sᶜ, Or.inr rfl, Or.inr (Or.inl ⟨c1', key hS' (by rwa [compl_compl]) (by rwa [across_compl_ncard]) (by rwa [crossingBases_compl]) vS (fun k => k y') (fun k => k z')
        fun w o hw => onlyv w o (iff_of_false vS (by simpa using hw))⟩)⟩

/-- A private base makes a cut of three right angles. -/
theorem PrivateBase.cut {T : Set V} (h : PrivateBase x T) (hx : RayCritical x) : (across x T).ncard = 3 := by
  obtain ⟨b, a, h1, rfl, h2, h3, h4, -⟩ := h
  have hr := hx.ks.isRays
  have : across x (Set.range b) = Set.range fun i => (b i, a i) := by
    ext ⟨u, w⟩
    constructor
    · rintro ⟨⟨i, rfl⟩, hw, o⟩
      have : w ∈ nbrs x (b i) := o
      rw [h4] at this
      exact ⟨i, by rw [this.resolve_left fun k => hw k.1]⟩
    · rintro ⟨i, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have : a i ∈ nbrs x (b i) := by rw [h4]; exact Or.inr rfl
      exact ⟨⟨i, rfl⟩, h3 i, this⟩
  rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ fun i j e => h2 (congrArg Prod.snd e), Set.ncard_univ]
  simp

/-- **054c, item 2.**  Every cut of four right angles has a side with at most nine rays; with four rays on both sides there is a private base (a cut of
three right angles around a base) or a cut of two rays. -/
theorem four_edges_small (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23) (hn : Fintype.card V ≤ 31)
    (h : (across x S).ncard = 4) : (S.ncard ≤ 9 ∨ Sᶜ.ncard ≤ 9) ∧
      (4 ≤ S.ncard → 4 ≤ Sᶜ.ncard → (∃ B, PrivateBase x B) ∨ ∃ p q, p ≠ q ∧ ¬(withoutTwo x p q).Connected) := by
  by_cases h1 : 4 ≤ S.ncard
  swap; · exact ⟨Or.inl (by omega), fun h => absurd h h1⟩
  by_cases h2 : 4 ≤ Sᶜ.ncard
  swap; · exact ⟨Or.inr (by omega), fun _ h => absurd h h2⟩
  obtain ⟨T, hT, k⟩ := four_edges hx h20 h23 hn h1 h2 h
  have size : T.ncard ≤ 9 := by
    rcases k with ⟨-, ⟨-, k⟩ | ⟨-, k⟩, -⟩ | ⟨-, v, -, ⟨-, k⟩ | ⟨f, -, -, -, k⟩⟩ | ⟨-, p, q, -, -, k | k⟩ <;> omega
  refine ⟨by rcases hT with rfl | rfl; exacts [Or.inl size, Or.inr size], fun _ _ => ?_⟩
  rcases k with ⟨-, -, B, -, hB⟩ | ⟨-, v, -, ⟨hB, -⟩ | ⟨f, -, hB, -⟩⟩ | ⟨-, p, q, hs, -⟩
  exacts [Or.inl ⟨B, hB⟩, Or.inl ⟨_, hB⟩, Or.inl ⟨_, hB⟩, Or.inr ⟨p, q, hs.ne, hs.not_connected⟩]

/-- **"Use"**: every partition with two rays on both sides that is not a private base needs four right angles across; without private bases and without cuts of
two rays every partition with four rays on both sides needs five. -/
theorem five_across (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23) (hn : Fintype.card V ≤ 31)
    (noB : ¬∃ B, PrivateBase x B) (no2 : ∀ p q, p ≠ q → (withoutTwo x p q).Connected) (hS : 4 ≤ S.ncard) (hS' : 4 ≤ Sᶜ.ncard) :
    5 ≤ (across x S).ncard := by
  by_contra k
  have h4 : (across x S).ncard ≤ 3 ∨ (across x S).ncard = 4 := by omega
  rcases h4 with h | h
  · obtain ⟨-, T, hT, ⟨v, rfl⟩ | k⟩ := three_edges hx h20 h23 hn (Set.nonempty_of_ncard_ne_zero (by omega)) (Set.nonempty_of_ncard_ne_zero (by omega)) h
    · rcases hT with e | e
      · rw [← e, Set.ncard_singleton] at hS; omega
      · rw [← e, Set.ncard_singleton] at hS'; omega
    · exact noB ⟨T, k⟩
  · rcases (four_edges_small hx h20 h23 hn h).2 hS hS' with k | ⟨p, q, pq, k⟩
    exacts [noB k, k (no2 p q pq)]

/-- **054b.**  A cut of two rays `p`, `q`: at least 29 rays; exactly two components; the rays are not at a right angle; and for the two sides `A`, `B`
(components with `p`, `q` added) the table holds, up to exchanging the sides and the rays. -/
theorem two_rays (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23) (hn : Fintype.card V ≤ 31) {p q : V}
    (pq : p ≠ q) (h : ¬(withoutTwo x p q).Connected) : 29 ≤ Fintype.card V ∧ ¬Orth x p q ∧ Nat.card (withoutTwo x p q).ConnectedComponent = 2 ∧
      (∃ A B, Sides2 x p q A B) ∧ ∀ A B, Sides2 x p q A B → Table2 x p q A B ∨ Table2 x q p A B ∨ Table2 x p q B A ∨ Table2 x q p B A := by
  obtain ⟨h2, A, B, hs⟩ := two_components hx h20 h23 hn pq h
  exact ⟨(hs.small hx h20 h23 hn).1, (hs.table hx h20 h23 hn).1, h2, ⟨A, B, hs⟩, fun A B hs => (hs.table hx h20 h23 hn).2⟩

end SmallCuts
