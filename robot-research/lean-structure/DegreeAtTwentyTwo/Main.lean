import ThreeUnitLabels.Main

/-!
# Degree two at weight twenty-two on nineteen rays (math-model 107zs): READ THIS

`nbrs x v`: the neighbours of `v`; `tau x v`: the number of all bases through `v`; `Is … G16 W16 16`: the sixteen-ray exception of 073e, the axes doubled.
-/

open scoped InnerProductSpace
open Classical
open Finset

namespace DegreeAtTwentyTwo

open TriangleRules (E)
open FifteenOff (Indep)
open RotatingSectors (IsB)
open WeightedCircle (nbrs)
open LayersOfWeight (reduce)
open OneDoubledRay (common)
open ThreeMarks (ne_of_orth)
open WeightTwentyThree EightAtTwentyThree FiveExternalRays ThreeUnitLabels

/-- **073d** (computer-assisted): through weight sixteen an independent set of a third of the weight, but for one system of sixteen rays of weight one. -/
def Sixteen : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (w : V → ℕ), BowTies.IsRays x → (∀ v, 1 ≤ w v) → ∑ v, w v ≤ 16 →
  (∃ S, Indep x S ∧ ∑ v, w v ≤ 3 * ∑ v ∈ S, w v) ∨ ∑ v, w v = 16 ∧ (∀ v, w v = 1) ∧ ∃ e : V ≃ Fin 16, ∀ u v, ⟪x u, x v⟫_ℝ = 0 ↔ adj G16 (e u) (e v) = true

/-- One copy less of `v` and of each of its neighbours. -/
noncomputable def low {V : Type} (x : V → E) (w : V → ℕ) (v : V) (u : V) : ℕ := if u = v ∨ ⟪x v, x u⟫_ℝ = 0 then w u - 1 else w u

/-- **The system**: nineteen rays, three of weight two, the others of weight one, `τ ≤ w`, no independent eight. -/
structure System {V : Type} [Fintype V] (x : V → E) (w : V → ℕ) : Prop where
  rays : BowTies.IsRays x
  order : Fintype.card V = 19
  pos : ∀ v, 1 ≤ w v
  two : ∀ v, w v ≤ 2
  total : ∑ v, w v = 22
  bases : ∀ v, tau x v ≤ w v
  seven : ∀ S, Indep x S → ∑ v ∈ S, w v ≤ 7

/-- **What is left for the search**: a ray `v` of weight one with exactly two neighbours, not at a right angle, one of them doubled; after taking away one copy of the three, there is
no independent seven, every ray has at least three neighbours and every ray of weight two has neighbours of weight at least five. -/
structure Left {V : Type} [Fintype V] (x : V → E) (w : V → ℕ) (v y z : V) : Prop extends System x w where
  unit : w v = 1
  near : nbrs x v = {y, z}
  compatible : ⟪x y, x z⟫_ℝ ≠ 0
  doubled : w y = 2
  six : ∀ S, Indep x S → ∑ u ∈ S, low x w v u ≤ 6
  three : ∀ p, 1 ≤ low x w v p → 3 ≤ #((nbrs x p).filter fun u => 1 ≤ low x w v u)
  five : ∀ p, low x w v p = 2 → 5 ≤ ∑ u ∈ nbrs x p, low x w v u

/-- **The searches of section 3** (enumeration at 17 and 18 rays, and putting `v` back). -/
def Runs : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (w : V → ℕ) (v y z : V), ¬Left x w v y z

variable {V : Type} [Fintype V] {x : V → E} {w : V → ℕ}

theorem low_le (v u : V) : low x w v u ≤ w u := by unfold low; split_ifs <;> omega

theorem low_total (v : V) : ∑ u, low x w v u + #((insert v (nbrs x v)).filter fun u => 1 ≤ w u) = ∑ u, w u := by
  rw [card_filter, ← sum_filter_add_sum_filter_not univ (fun u => u ∈ insert v (nbrs x v)) w, ← sum_filter_add_sum_filter_not univ (fun u => u ∈ insert v (nbrs x v)) (low x w v)]
  have e : univ.filter (fun u => u ∈ insert v (nbrs x v)) = insert v (nbrs x v) := by ext; simp
  rw [e, add_right_comm, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun u hu => ?_
    have : u = v ∨ ⟪x v, x u⟫_ℝ = 0 := by rcases mem_insert.1 hu with h | h; exacts [Or.inl h, Or.inr (mem_nbrs.1 h)]
    unfold low; rw [ite_eq_left this]; split_ifs <;> omega
  · refine sum_congr rfl fun u hu => ?_
    have := (mem_filter.1 hu).2
    unfold low; rw [ite_eq_right]
    rintro (h | h)
    · exact this (h ▸ mem_insert_self _ _)
    · exact this (mem_insert_of_mem (mem_nbrs.2 h))

/-- Lowering and restoring. -/
theorem restore {v : V} (wv : 1 ≤ w v) {k : ℕ} (no : ∀ S, Indep x S → ∑ u ∈ S, w u ≤ k) {S : Finset V} (iS : Indep x S) : ∑ u ∈ S, low x w v u + 1 ≤ k := by
  obtain ⟨S', i, h⟩ := lower (k := ∑ u ∈ S, low x w v u) wv iS le_rfl
  exact h.trans (no S' i)

/-- 073d for weights that may be zero. -/
theorem sixteen_support (X : Sixteen) (hx : BowTies.IsRays x) (w : V → ℕ) (h : ∑ v, w v = 16) (no : ∀ S, Indep x S → ∑ v ∈ S, w v ≤ 5) :
    (∀ v, w v ≤ 1) ∧ ∃ e : ({v | 1 ≤ w v} : Finset V) ≃ Fin 16, ∀ u v : ({v | 1 ≤ w v} : Finset V), ⟪x u, x v⟫_ℝ = 0 ↔ adj G16 (e u) (e v) = true := by
  have s : ∑ u : ({v | 1 ≤ w v} : Finset V), w u = ∑ v, w v := by
    rw [sum_coe_sort ({v | 1 ≤ w v} : Finset V) w]
    exact sum_subset (subset_univ _) fun u _ k => by by_contra z; exact k (mem_filter.2 ⟨mem_univ _, Nat.pos_of_ne_zero z⟩)
  rcases X _ (fun u : ({v | 1 ≤ w v} : Finset V) => x u) (fun u => w u) ⟨fun u => hx.1 u, fun u u' n => hx.2 u u' fun e => n (Subtype.ext e)⟩ (fun u => (mem_filter.1 u.2).2)
    (by omega) with ⟨S, iS, hS⟩ | ⟨-, h1, I⟩
  · obtain ⟨i, e⟩ := lift iS w
    have := no _ i
    have hS : ∑ u : ({v | 1 ≤ w v} : Finset V), w u.1 ≤ 3 * ∑ u ∈ S, w u.1 := hS
    omega
  · refine ⟨fun v => ?_, I⟩
    by_contra k
    have := h1 ⟨v, mem_filter.2 ⟨mem_univ _, by omega⟩⟩
    simp only at this; omega

theorem five_of (X : Sixteen) (hx : BowTies.IsRays x) (w : V → ℕ) (h : 13 ≤ ∑ v, w v) : ∃ S, Indep x S ∧ 5 ≤ ∑ v ∈ S, w v := by
  obtain ⟨w', le, e⟩ := reduce 13 w h
  have s : ∑ u : ({v | 1 ≤ w' v} : Finset V), w' u = ∑ v, w' v := by
    rw [sum_coe_sort ({v | 1 ≤ w' v} : Finset V) w']
    exact sum_subset (subset_univ _) fun u _ k => by by_contra z; exact k (mem_filter.2 ⟨mem_univ _, Nat.pos_of_ne_zero z⟩)
  rcases X _ (fun u : ({v | 1 ≤ w' v} : Finset V) => x u) (fun u => w' u) ⟨fun u => hx.1 u, fun u u' n => hx.2 u u' fun e => n (Subtype.ext e)⟩ (fun u => (mem_filter.1 u.2).2)
    (by omega) with ⟨S, iS, hS⟩ | ⟨h1, -⟩
  · obtain ⟨i, e'⟩ := lift iS w'
    have hS : ∑ u : ({v | 1 ≤ w' v} : Finset V), w' u.1 ≤ 3 * ∑ u ∈ S, w' u.1 := hS
    have := sum_le_sum fun u (_ : u ∈ S.map (Function.Embedding.subtype fun v => v ∈ ({v | 1 ≤ w' v} : Finset V))) => le u
    exact ⟨_, i, by omega⟩
  · omega

namespace System

theorem sym {a b : V} (h : ⟪x a, x b⟫_ℝ = 0) : ⟪x b, x a⟫_ℝ = 0 := by rwa [real_inner_comm]

theorem three_two (F : System x w) : #({v | w v = 2} : Finset V) = 3 := by
  have h := F.total
  have e : ∀ v, w v = 1 + if w v = 2 then 1 else 0 := fun v => by have := F.pos v; have := F.two v; split_ifs <;> omega
  rw [sum_congr rfl fun v _ => e v, sum_add_distrib, sum_boole] at h
  simp only [sum_const, card_univ, F.order, smul_eq_mul, mul_one, Nat.cast_id] at h
  omega

/-- **The doubled rays are the axes** of any copy of the sixteen rays of 073d in the system: they are in it, and at right angles to each other. -/
theorem axes (F : System x w) {P : Finset V} (I : ∃ e : P ≃ Fin 16, ∀ u v : P, ⟪x u, x v⟫_ℝ = 0 ↔ adj G16 (e u) (e v) = true) :
    (∀ v, w v = 2 → v ∈ P) ∧ ∀ u v, w u = 2 → w v = 2 → u ≠ v → ⟪x u, x v⟫_ℝ = 0 := by
  obtain ⟨e, he⟩ := I
  let f : Fin 16 → V := fun i => (e.symm i).1
  have ad : ∀ i j : Fin 16, adj G16 i j = true → ⟪x (f i), x (f j)⟫_ℝ = 0 := fun i j h => (he _ _).2 (by simpa using h)
  have inj : ∀ i j : Fin 16, i ≠ j → f i ≠ f j := fun i j ij h => ij (e.symm.injective (Subtype.ext h))
  have hx := F.rays
  have tw : ∀ a b c r s : Fin 16, adj G16 a b = true → adj G16 a c = true → adj G16 b c = true → adj G16 a r = true → adj G16 a s = true → adj G16 r s = true → r ≠ a → r ≠ b → r ≠ c → w (f a) = 2 := by
    intro a b c r s h1 h2 h3 h4 h5 h6 n1 n2 n3
    have : 1 < tau x (f a) := one_lt_card.2 ⟨{f a, f b, f c}, mem_filter.2 ⟨mem_univ _, base3 hx (ad _ _ h1) (ad _ _ h2) (ad _ _ h3), by simp⟩,
      {f a, f r, f s}, mem_filter.2 ⟨mem_univ _, base3 hx (ad _ _ h4) (ad _ _ h5) (ad _ _ h6), by simp⟩, fun e => by
        have : f r ∈ ({f a, f b, f c} : Finset V) := by rw [e]; simp
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h | h
        exacts [inj _ _ n1 h, inj _ _ n2 h, inj _ _ n3 h]⟩
    have := F.bases (f a); have := F.two (f a); omega
  have a0 := tw 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a1 := tw 1 0 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a2 := tw 2 0 1 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have all : ({f 0, f 1, f 2} : Finset V) = ({v | w v = 2} : Finset V) := by
    refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, by assumption⟩
    · rw [F.three_two, card_insert_of_notMem (by simp [inj 0 1 (by decide), inj 0 2 (by decide)]), card_pair (inj 1 2 (by decide))]
  have mem : ∀ v, w v = 2 → v = f 0 ∨ v = f 1 ∨ v = f 2 := fun v h => by
    have : v ∈ ({f 0, f 1, f 2} : Finset V) := by rw [all]; exact mem_filter.2 ⟨mem_univ _, h⟩
    simpa using this
  refine ⟨fun v h => ?_, fun u v hu hv uv => ?_⟩
  · rcases mem v h with h | h | h <;> rw [h] <;> exact (e.symm _).2
  · rcases mem u hu with rfl | rfl | rfl <;> rcases mem v hv with rfl | rfl | rfl <;> first | exact absurd rfl uv | exact ad _ _ (by decide)

/-- **Seventeen copies** contain an independent six. -/
theorem seventeen (X : Sixteen) (F : System x w) (w' : V → ℕ) (h : 17 ≤ ∑ v, w' v) : ∃ S, Indep x S ∧ 6 ≤ ∑ v ∈ S, w' v := by
  obtain ⟨w₁, le, e⟩ := reduce 17 w' h
  by_contra no
  push Not at no
  have no1 : ∀ S, Indep x S → ∑ v ∈ S, w₁ v ≤ 5 := fun S iS => by have := no S iS; have := sum_le_sum fun v (_ : v ∈ S) => le v; omega
  -- one copy less anywhere
  have drop : ∀ u, 1 ≤ w₁ u → (∀ v, (if v = u then w₁ v - 1 else w₁ v) ≤ 1) ∧ ∀ v, w v = 2 → 1 ≤ if v = u then w₁ v - 1 else w₁ v := by
    intro u hu
    have s : ∑ v, (if v = u then w₁ v - 1 else w₁ v) = 16 := by
      have a := add_sum_erase univ w₁ (mem_univ u)
      have b := add_sum_erase univ (fun v => if v = u then w₁ v - 1 else w₁ v) (mem_univ u)
      have c : ∑ v ∈ univ.erase u, (if v = u then w₁ v - 1 else w₁ v) = ∑ v ∈ univ.erase u, w₁ v := sum_congr rfl fun v hv => ite_eq_right (mem_erase.1 hv).1
      simp only [ite_true] at b
      rw [c] at b; change w₁ u + ∑ v ∈ univ.erase u, w₁ v = _ at a; omega
    obtain ⟨h1, I⟩ := sixteen_support X F.rays _ s fun S iS => le_trans (sum_le_sum fun v _ => by split_ifs <;> omega) (no1 S iS)
    exact ⟨h1, fun v hv => (mem_filter.1 ((F.axes I).1 v hv)).2⟩
  obtain ⟨u, hu⟩ : ∃ u, 1 ≤ w₁ u := by
    by_contra k
    push Not at k
    rw [sum_congr rfl fun v _ => show w₁ v = 0 by have := k v; omega] at e; simp at e
  obtain ⟨a, b, c, ab, ac, bc, D⟩ := card_eq_three.1 F.three_two
  have wa : w a = 2 := (mem_filter.1 (show a ∈ ({v | w v = 2} : Finset V) by rw [D]; simp)).2
  have wb : w b = 2 := (mem_filter.1 (show b ∈ ({v | w v = 2} : Finset V) by rw [D]; simp)).2
  have pa : 1 ≤ w₁ a := by have := (drop u hu).2 a wa; split_ifs at this <;> omega
  have pb : 1 ≤ w₁ b := by have := (drop u hu).2 b wb; split_ifs at this <;> omega
  have q1 := (drop a pa).2 a wa
  have q2 := (drop b pb).1 a
  rw [ite_eq_left rfl] at q1
  rw [ite_eq_right ab] at q2
  omega

end System

/-- **The theorem of 107zs.** -/
theorem degree (H : Nineteen) (X : Sixteen) (R : Runs) (F : System x w) (v : V) (d : #(nbrs x v) < 3) :
    ∃ y z, nbrs x v = {y, z} ∧ IsB x {v, y, z} ∧ w v = 1 ∧ w y = 1 ∧ w z = 1 ∧ Is (sub x v) (fun u => w u) G16 W16 16 := by
  have hx := F.rays
  have sym : ∀ {a b : V}, ⟪x a, x b⟫_ℝ = 0 → ⟪x b, x a⟫_ℝ = 0 := fun h => System.sym h
  have self : ∀ v, v ∉ nbrs x v := fun v h => ne_of_orth hx (mem_nbrs.1 h) rfl
  have six : ∀ S, Indep x S → ∑ u ∈ S, low x w v u ≤ 6 := fun S iS => by have := restore (F.pos v) F.seven iS; omega
  have tot := low_total (x := x) (w := w) v
  have full : (insert v (nbrs x v)).filter (fun u => 1 ≤ w u) = insert v (nbrs x v) := filter_eq_self.2 fun u _ => F.pos u
  rw [full, card_insert_of_notMem (self v), F.total] at tot
  by_cases d1 : #(nbrs x v) ≤ 1
  · obtain ⟨S, iS, hS⟩ := twenty_up hx (low x w v) (by omega)
    have := six S iS; omega
  have d2 : #(nbrs x v) = 2 := by omega
  have hy : BowTies.IsRays (sub x v) := ⟨fun u => hx.1 u, fun u u' n => hx.2 u u' fun e => n (Subtype.ext e)⟩
  have sp : ∑ u : rest x v, w u.1 + w v + ∑ u ∈ nbrs x v, w u = 22 := by
    have := sum_sdiff (f := w) (subset_univ (insert v (nbrs x v)))
    rw [sum_insert (self v), F.total] at this
    have e : ∑ u : rest x v, w u.1 = ∑ u ∈ rest x v, w u := sum_coe_sort _ w
    rw [e]; unfold rest; omega
  have part1 := H _ (sub x v) (fun u => w u) hy (fun u => F.pos u) (fun u => (tau_sub x _ u).trans (F.bases u))
  have small : ∀ S : Finset (rest x v), Indep (sub x v) S → ∑ u ∈ S, w u.1 + w v ≤ 7 := fun S iS => by
    obtain ⟨S', i', e⟩ := adjoin (w := w) v iS
    have := F.seven S' i'; omega
  have q4 : ∑ u ∈ nbrs x v, w u ≤ 4 := by have := sum_le_card_nsmul (nbrs x v) w 2 fun u _ => F.two u; rw [d2] at this; simpa using this
  have q2 : 2 ≤ ∑ u ∈ nbrs x v, w u := by rw [← d2, card_eq_sum_ones]; exact sum_le_sum fun u _ => F.pos u
  have v1 : w v = 1 := by
    by_contra k
    have v2 : w v = 2 := by have := F.pos v; have := F.two v; omega
    rcases part1 (by omega) with ⟨S, iS, hS⟩ | ⟨h, -⟩
    · have := small S iS
      have hS : ∑ u : rest x v, w u.1 ≤ 3 * ∑ u ∈ S, w u.1 := hS
      omega
    · have h : ∑ u : rest x v, w u.1 = 19 := h
      omega
  -- the two neighbours, a doubled one first if there is one
  obtain ⟨y, z, yz, e, ord⟩ : ∃ y z, y ≠ z ∧ nbrs x v = {y, z} ∧ (w y = 1 → w z = 1) := by
    obtain ⟨y, z, yz, e⟩ := card_eq_two.1 d2
    by_cases h : w y = 1 → w z = 1
    · exact ⟨y, z, yz, e, h⟩
    · push Not at h
      exact ⟨z, y, yz.symm, by rw [e, pair_comm], fun k => absurd k h.2⟩
  have oy : ⟪x v, x y⟫_ℝ = 0 := mem_nbrs.1 (by rw [e]; simp)
  have oz : ⟪x v, x z⟫_ℝ = 0 := mem_nbrs.1 (by rw [e]; simp)
  have vy := ne_of_orth hx oy
  have vz := ne_of_orth hx oz
  have near : ∀ u, ⟪x v, x u⟫_ℝ = 0 → u = y ∨ u = z := fun u h => by have := mem_nbrs.2 h; rw [e] at this; simpa using this
  have L : ∀ u, low x w v u = if u = v ∨ u = y ∨ u = z then w u - 1 else w u := fun u => by
    unfold low
    by_cases h : u = v ∨ ⟪x v, x u⟫_ℝ = 0
    · rw [ite_eq_left h, ite_eq_left (h.imp_right (near u))]
    · rw [ite_eq_right h, ite_eq_right fun k => h (k.imp_right fun k => by rcases k with rfl | rfl <;> assumption)]
  by_cases y1 : w y = 1
  · -- both neighbours of weight one
    have z1 := ord y1
    have s19 : ∑ u : rest x v, w u.1 = 19 := by rw [e, sum_pair yz] at sp; omega
    rcases part1 (by omega) with ⟨S, iS, hS⟩ | ⟨-, I⟩
    · have := small S iS
      have hS : ∑ u : rest x v, w u.1 ≤ 3 * ∑ u ∈ S, w u.1 := hS
      omega
    have I16 : Is (sub x v) (fun u => w u) G16 W16 16 := by
      refine I.resolve_right fun I19 => ?_
      obtain ⟨f, -⟩ := I19
      have c := Fintype.card_congr f
      rw [Fintype.card_coe, Fintype.card_fin] at c
      have : #(rest x v) ≤ 16 := by
        unfold rest; rw [card_sdiff_of_subset (subset_univ _), card_univ, F.order, card_insert_of_notMem (self v), d2]
      omega
    by_cases o : ⟪x y, x z⟫_ℝ = 0
    · exact ⟨y, z, e, base3 hx oy oz o, v1, y1, z1, I16⟩
    · exfalso
      obtain ⟨S, iS, hS⟩ := two_labels hx F.bases (Or.inl I16) (L := {y, z}) (Eq.subset e.symm) (by
        intro p hp r hr pr
        simp only [mem_insert, mem_singleton] at hp hr
        rcases hp with rfl | rfl <;> rcases hr with rfl | rfl
        · exact absurd rfl pr
        · exact o
        · exact fun k => o (sym k)
        · exact absurd rfl pr) card_le_two
      rw [sum_pair yz] at hS
      have := F.seven S iS; omega
  exfalso
  have y2 : w y = 2 := by have := F.pos y; have := F.two y; omega
  have l19 : ∑ u, low x w v u = 19 := by omega
  by_cases o : ⟪x y, x z⟫_ℝ = 0
  · -- the base of `v` is gone: 073e for what is left
    let P : Finset V := {u | 1 ≤ low x w v u}
    have vP : v ∉ P := fun h => by have := (mem_filter.1 h).2; rw [L, ite_eq_left (Or.inl rfl)] at this; omega
    have B : IsB x {v, y, z} := base3 hx oy oz o
    have hP : BowTies.IsRays fun u : P => x u := ⟨fun u => hx.1 u, fun u u' n => hx.2 u u' fun e => n (Subtype.ext e)⟩
    have bd : ∀ u : P, tau (fun u : P => x u) u ≤ low x w v u := fun u => by
      have a := tau_sub x P u
      rw [L]
      split_ifs with h
      · have : tau (fun u : P => x u) u < tau x u := by
          unfold tau
          rw [← card_map ⟨fun t : Finset P => t.map (Function.Embedding.subtype fun u => u ∈ P), map_injective _⟩]
          refine card_lt_card ((ssubset_iff_of_subset fun t ht => ?_).2 ⟨{v, y, z}, mem_filter.2 ⟨mem_univ _, B, by simpa using h⟩, fun h => ?_⟩)
          · obtain ⟨t, h, rfl⟩ := mem_map.1 ht
            simp only [mem_filter, mem_univ, true_and] at h
            exact mem_filter.2 ⟨mem_univ _, base_map h.1, mem_map.2 ⟨u, h.2, rfl⟩⟩
          · obtain ⟨t, -, e⟩ := mem_map.1 h
            have : v ∈ t.map (Function.Embedding.subtype fun u => u ∈ P) := by
              change _ = _ at e
              simp only [Function.Embedding.coeFn_mk] at e
              rw [e]; simp
            obtain ⟨r, -, e⟩ := mem_map.1 this
            exact vP (by rw [← e]; exact r.2)
        have := F.bases u; omega
      · exact a.trans (F.bases u)
    have sP : ∑ u : P, low x w v u = 19 := by
      rw [← l19, sum_coe_sort P (low x w v)]
      exact sum_subset (subset_univ _) fun u _ k => by by_contra z; exact k (mem_filter.2 ⟨mem_univ _, Nat.pos_of_ne_zero z⟩)
    rcases H P (fun u : P => x u) (fun u => low x w v u) hP (fun u => (mem_filter.1 u.2).2) bd (by omega) with ⟨S, iS, hS⟩ | ⟨-, I⟩
    · obtain ⟨i, e⟩ := lift iS (low x w v)
      have := six _ i
      have hS : ∑ u : P, low x w v u.1 ≤ 3 * ∑ u ∈ S, low x w v u.1 := hS
      omega
    · -- the number of rays is seventeen or eighteen
      have yP : y ∈ P := mem_filter.2 ⟨mem_univ _, by rw [L, ite_eq_left (Or.inr (Or.inl rfl))]; omega⟩
      have c18 : #P ≤ 18 := by
        have := card_lt_card (show P ⊂ univ from (ssubset_univ_iff.2 fun h => vP (h ▸ mem_univ v)))
        rw [card_univ, F.order] at this; omega
      have c17 : 17 ≤ #P := by
        have : univ \ {v, z} ⊆ P := fun u hu => by
          have := (mem_sdiff.1 hu).2
          simp only [mem_insert, mem_singleton, not_or] at this
          by_cases h : u = y
          · rw [h]; exact yP
          · refine mem_filter.2 ⟨mem_univ _, ?_⟩
            rw [L, ite_eq_right (by tauto)]; exact F.pos u
        have := card_le_card this
        rw [card_sdiff_of_subset (subset_univ _), card_univ, F.order, card_pair vz] at this; exact this
      rcases I with ⟨f, -⟩ | ⟨f, -⟩
      · have c := Fintype.card_congr f; rw [Fintype.card_coe, Fintype.card_fin] at c; omega
      · have c := Fintype.card_congr f; rw [Fintype.card_coe, Fintype.card_fin] at c; omega
  -- what is left for the search
  have five : ∀ p, low x w v p = 2 → 5 ≤ ∑ u ∈ nbrs x p, low x w v u := fun p hp => by
    by_contra k
    have tot' := sum_sdiff (f := low x w v) (subset_univ (insert p (nbrs x p)))
    rw [sum_insert (self p), l19] at tot'
    obtain ⟨S, iS, hS⟩ := five_of X hx (fun u => if u ∈ rest x p then low x w v u else 0) (by
      rw [sum_ite_mem, univ_inter]; unfold rest; omega)
    have hS : 5 ≤ ∑ u ∈ S.filter (fun u => u ∈ rest x p), low x w v u := by rw [sum_filter]; exact hS
    have i : Indep x (insert p (S.filter fun u => u ∈ rest x p)) := insert_indep (fun a ha b hb => iS a (mem_filter.1 ha).1 b (mem_filter.1 hb).1) fun u hu => (mem_rest.1 (mem_filter.1 hu).2).2
    have := six _ i
    rw [sum_insert fun h => (mem_rest.1 (mem_filter.1 h).2).1 rfl] at this
    have : low x w v p + ∑ u ∈ S.filter (fun u => u ∈ rest x p), low x w v u ≤ 6 := this
    omega
  refine R V x w v y z ⟨F, v1, e, o, y2, six, fun p hp => ?_, five⟩
  · by_contra k
    have p2 : low x w v p ≠ 2 := fun h => by
      have a := five p h
      have b : ∑ u ∈ nbrs x p, low x w v u ≤ 2 * #((nbrs x p).filter fun u => 1 ≤ low x w v u) := by
        rw [card_filter, mul_sum]
        exact sum_le_sum fun u _ => by have := low_le (x := x) (w := w) v u; have := F.two u; split_ifs <;> omega
      omega
    have tot' := low_total (x := x) (w := low x w v) p
    rw [filter_insert, ite_eq_left hp, card_insert_of_notMem fun h => self p (mem_filter.1 h).1, l19] at tot'
    have six' : ∀ S, Indep x S → ∑ u ∈ S, low x (low x w v) p u ≤ 5 := fun S iS => by have := restore hp six iS; omega
    by_cases k1 : #((nbrs x p).filter fun u => 1 ≤ low x w v u) ≤ 1
    · obtain ⟨S, iS, hS⟩ := F.seventeen X (low x (low x w v) p) (by omega)
      have := six' S iS; omega
    obtain ⟨u1, I⟩ := sixteen_support X hx _ (by omega) six'
    obtain ⟨inP, orth⟩ := F.axes I
    have z1 : w z = 1 := by
      by_contra k
      exact o (orth y z y2 (by have := F.pos z; have := F.two z; omega) yz)
    -- a doubled ray other than `y` is a neighbour of `p`
    have nb : ∀ a, w a = 2 → a ≠ y → ⟪x p, x a⟫_ℝ = 0 := fun a ha ay => by
      have la : low x w v a = 2 := by rw [L, ite_eq_right (by rintro (h | h | h); exacts [by rw [h] at ha; omega, ay h, by rw [h] at ha; omega])]; exact ha
      by_contra k
      have := u1 a
      rw [show low x (low x w v) p a = low x w v a from ite_eq_right (not_or.2 ⟨fun e : a = p => p2 (by rw [← e]; exact la), k⟩)] at this
      omega
    have pin : ∀ a, w a = 2 → 1 ≤ low x (low x w v) p a := fun a ha => (mem_filter.1 (inP a ha)).2
    obtain ⟨a, b, c, ab, ac, bc, De⟩ := card_eq_three.1 F.three_two
    obtain ⟨r, s, rs, hr, hs, ry, sy⟩ : ∃ r s, r ≠ s ∧ w r = 2 ∧ w s = 2 ∧ r ≠ y ∧ s ≠ y := by
      have c2 : #(({v | w v = 2} : Finset V).erase y) = 2 := by rw [card_erase_of_mem (s := ({v | w v = 2} : Finset V)) (a := y) (mem_filter.2 ⟨mem_univ _, y2⟩), F.three_two]
      obtain ⟨r, s, rs, e⟩ := card_eq_two.1 c2
      have hr := mem_erase.1 (show r ∈ ({v | w v = 2} : Finset V).erase y by rw [e]; simp)
      have hs := mem_erase.1 (show s ∈ ({v | w v = 2} : Finset V).erase y by rw [e]; simp)
      exact ⟨r, s, rs, (mem_filter.1 hr.2).2, (mem_filter.1 hs.2).2, hr.1, hs.1⟩
    have py : p ≠ y := by
      rintro rfl
      have := pin p y2
      rw [show low x (low x w v) p p = low x w v p - 1 from ite_eq_left (Or.inl rfl)] at this
      rw [L, ite_eq_left (Or.inr (Or.inl rfl))] at this; omega
    exact py (common hx rs (sym (nb r hr ry)) (orth r y hr y2 ry) (sym (nb s hs sy)) (orth s y hs y2 sy))

/-- **The consequence**: with `q ≥ 2 w + 1` (090g section 3, in a failure at nine bases) every ray has at least three neighbours. -/
theorem consequence (H : Nineteen) (X : Sixteen) (R : Runs) (F : System x w) (many : ∀ v, 2 * w v + 1 ≤ q x w v) (v : V) : 3 ≤ #(nbrs x v) := by
  by_contra k
  obtain ⟨y, z, e, B, v1, y1, z1, -⟩ := degree H X R F v (by omega)
  have yz : y ≠ z := fun h => by
    have := B.1; rw [h] at this
    have c : #({v, z, z} : Finset V) ≤ 2 := by simpa using card_le_two (a := v) (b := z)
    omega
  have := many v
  unfold q at this
  rw [e, sum_pair yz] at this; omega

end DegreeAtTwentyTwo
