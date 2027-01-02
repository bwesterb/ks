import MissingSignPaths.Pairs

/-! # At least three paths, and at least four unless two axes are in old pairs (math-model 107p, section 4) -/

open OneFailure FieldRecovered
open scoped Classical
open TwoThreefold (bases)

namespace MissingSignPaths

variable {V : Type} [Fintype V] {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

/-- An old pair: the base `F l, s, z`. -/
def Old (G : SimpleGraph V) (F : Fin 3 → V) (S : Set V) (a : V → Fin 3 → ℝ) (l : Fin 3) (s z : V) : Prop :=
  s ∈ S ∧ z ∈ mates F S a ∧ a s l = 0 ∧ a z l = 0 ∧ Base G (F l) s z

section
variable (P : Pl G F S a b)
include P

/-- **A selection**: an independent set with an axis that meets every old pair (in a member or in its axis) and every side does not exist. -/
theorem Pl.select (J : V → Prop) (ind : ∀ v w, J v → J w → ¬G.Adj v w) (ax : ∃ i, J (F i)) (old : ∀ l s z, Old G F S a l s z → J (F l) ∨ J s ∨ J z)
    (side : ∀ i s (y z : Ints a), s ∈ S → a s i = 0 → Base G s y.1 z.1 → J s ∨ J y.1 ∨ J z.1) : False := by
  obtain ⟨p, q, r, hb, hp, hq, hr⟩ := P.T.nc {v | J v} fun v hv w hw => ind v w hv hw
  have ht : ({p, q, r} : Finset V) ∈ bases G := mem_bases.2 ⟨p, q, r, hb, rfl⟩
  have no : ∀ v ∈ ({p, q, r} : Finset V), ¬J v := fun v hv => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl; exacts [hp, hq, hr]
  obtain ⟨i, hi⟩ := ax
  by_cases e : ({p, q, r} : Finset V) = frameSet F
  · exact no (F i) (by rw [e]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)) hi
  by_cases k : ∃ i, F i ∈ ({p, q, r} : Finset V)
  · obtain ⟨l, s, hs, z, hz, s0, z0, hb', et⟩ := P.old_rule (Finset.mem_filter.2 ⟨ht, e, k⟩)
    rw [et] at no
    rcases old l s z ⟨hs, hz, s0, z0, hb'⟩ with h | h | h
    exacts [no _ (by simp) h, no _ (by simp) h, no _ (by simp) h]
  · push Not at k
    obtain ⟨s, hs, l, s0, y, z, hb', hy, hz, et⟩ := P.side_rule (Finset.mem_filter.2 ⟨ht, k⟩)
    rw [et] at no
    rcases side l s ⟨y, hy⟩ ⟨z, hz⟩ hs s0 hb' with h | h | h
    exacts [no _ (by simp) h, no _ (by simp) h, no _ (by simp) h]

theorem Old.ax {l : Fin 3} {s z : V} (h : Old G F S a l s z) : (∀ j, s ≠ F j) ∧ (∀ j, z ≠ F j) ∧ G.Adj s z :=
  ⟨fun j e => P.T.fail.out j (e ▸ h.1), (Finset.mem_filter.1 h.2.1).2.1, h.2.2.2.2.2.2⟩

/-- Every interior is on a side. -/
theorem Pl.has_side (y : Ints a) : ∃ z, (H G S a).Adj y z := by
  obtain ⟨p, q, hb⟩ := P.cov y.1
  have key : ∀ {s z}, Base G y.1 s z → s ∈ S → ∃ z, (H G S a).Adj y z := fun {s z} hb hs => by
    obtain ⟨i, hi⟩ := P.plane s hs
    have hb' : Base G s y.1 z := ⟨hb.1.symm, hb.2.2, hb.2.1⟩
    have hz := (P.interior hb' hs hi (P.int_ne y.2 i) fun e => by
      exact y.2 i ((P.adjF (P.int_ne y.2 i).symm).1 (e ▸ hb.2.1.symm))).2
    exact ⟨⟨z, hz⟩, i, s, hs, hi, hb'⟩
  rcases P.T.fail.met _ _ _ hb with h | h | h | h
  · obtain ⟨i, hi⟩ := P.plane _ h; exact absurd hi (y.2 i)
  · exact key hb h
  · exact key ⟨hb.2.1, hb.1, hb.2.2.symm⟩ h
  · have c : ∀ j, F j = p ∨ F j = q := fun j => (h j).resolve_left (P.int_ne y.2 j).symm
    rcases c 0 with h0 | h0 <;> rcases c 1 with h1 | h1 <;> rcases c 2 with h2 | h2 <;> first
        | exact absurd (P.injF (h0.trans h1.symm)) (by decide) | exact absurd (P.injF (h0.trans h2.symm)) (by decide) | exact absurd (P.injF (h1.trans h2.symm)) (by decide)

omit [Fintype V] in
/-- Two untyped interiors of one path are equal or the two leaves of its side. -/
theorem Pl.un_reach {y w : Ints a} (u : Un a b y.1) (r : (H G S a).Reachable y w) : w = y ∨ (H G S a).Adj y w := by
  obtain ⟨p, hp⟩ := r.exists_isPath
  rcases Nat.lt_or_ge p.length 2 with l | l
  · rcases Nat.lt_or_ge p.length 1 with l' | l'
    · exact Or.inl (SimpleGraph.Walk.eq_of_length_eq_zero (by omega : p.length = 0)).symm
    · exact Or.inr (SimpleGraph.Walk.adj_of_length_eq_one (by omega : p.length = 1))
  · exfalso
    have n : p.getVert 0 ≠ p.getVert 2 := fun e => by have := hp.getVert_injOn (by simp) (by simpa using l) e; omega
    obtain ⟨m, t⟩ := P.two_nbrs (p.adj_getVert_succ (show 0 < p.length by omega)).symm (p.adj_getVert_succ (show 1 < p.length by omega)) n
    exact u m (P.reach_ty (SimpleGraph.Reachable.symm ⟨p.take 1⟩) t)

/-- **Every plane occurs among the labels of typed sides.** -/
theorem Pl.label_typed (i : Fin 3) : ∃ (y z : Ints a) (m : Fin 3), Lab G S a i y.1 z.1 ∧ Ty a b m y.1 := by
  by_contra no
  push Not at no
  have un : ∀ y z : Ints a, Lab G S a i y.1 z.1 → Un a b y.1 := fun y z h m => no y z m h
  obtain ⟨m, mi⟩ : ∃ m : Fin 3, m ≠ i := ⟨i + 1, (by decide : ∀ i : Fin 3, i + 1 ≠ i) i⟩
  let J : V → Prop := fun v => v = F i ∨ (v ∈ S ∧ a v i ≠ 0) ∨ ∃ y z : Ints a, v = y.1 ∧ Lab G S a i y.1 z.1 ∧ (1 / 2 < a v i ^ 2 ∨ (a v i ^ 2 = 1 / 2 ∧ Sg a m v))
  have nF : ∀ v, J v → ¬G.Adj (F i) v := fun v h k => by
    rcases h with rfl | ⟨hs, h⟩ | ⟨y, z, rfl, -⟩
    · exact k.ne rfl
    · exact h ((P.adjF (P.T.out hs i)).1 k)
    · exact y.2 i ((P.adjF (P.int_ne y.2 i).symm).1 k)
  have sl : ∀ s ∈ S, a s i ≠ 0 → ∀ y z : Ints a, Lab G S a i y.1 z.1 → ¬G.Adj s y.1 := fun s hs si y z h k => by
    obtain ⟨l, hl⟩ := P.plane s hs
    exact si ((P.un_plane y.2 (un y z h) h (fun j => (P.T.out hs j).symm) hl k.symm).1 ▸ hl)
  -- the two squares of two rays at a right angle
  have bes : ∀ p q : V, G.Adj p q → 1 - a p i ^ 2 - a q i ^ 2 = ∑ l, ((if l = i then 1 else 0) - a p i * a p l - a q i * a q l) ^ 2 := fun p q h => by
    have e1 := P.T.A.unit p; have e2 := P.T.A.unit q; have e3 := (P.T.A.adj _ _ h.ne).1 h
    unfold dt at e1 e2 e3
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, if_true, Fin.reduceEq, if_false]
    · linear_combination (-(a p 0) ^ 2) * e1 - (a q 0) ^ 2 * e2 - (2 * a p 0 * a q 0) * e3
    · linear_combination (-(a p 1) ^ 2) * e1 - (a q 1) ^ 2 * e2 - (2 * a p 1 * a q 1) * e3
    · linear_combination (-(a p 2) ^ 2) * e1 - (a q 2) ^ 2 * e2 - (2 * a p 2 * a q 2) * e3
  have ll : ∀ y z y' z' : Ints a, Lab G S a i y.1 z.1 → Lab G S a i y'.1 z'.1 → (1 / 2 < a y.1 i ^ 2 ∨ (a y.1 i ^ 2 = 1 / 2 ∧ Sg a m y.1)) → (1 / 2 < a y'.1 i ^ 2 ∨ (a y'.1 i ^ 2 = 1 / 2 ∧ Sg a m y'.1)) →
      ¬G.Adj y.1 y'.1 := fun y z y' z' h h' c c' k => by
    have e := bes _ _ k
    have ge : 0 ≤ ∑ l, ((if l = i then 1 else 0) - a y.1 i * a y.1 l - a y'.1 i * a y'.1 l) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : a y.1 i ^ 2 = 1 / 2 ∧ Sg a m y.1 := by
      rcases c with c | c
      · rcases c' with c' | c' <;> [linarith; linarith [c'.1]]
      · exact c
    have h2 : a y'.1 i ^ 2 = 1 / 2 ∧ Sg a m y'.1 := by
      rcases c' with c' | c'
      · linarith [h1.1]
      · exact c'
    rw [h1.1, h2.1, show (1 : ℝ) - 1 / 2 - 1 / 2 = 0 by norm_num] at e
    have z0 : ∀ l, (if l = i then (1 : ℝ) else 0) - a y.1 i * a y.1 l - a y'.1 i * a y'.1 l = 0 := fun l => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 e.symm l (Finset.mem_univ _)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    -- so `y'` is the other leaf
    have hL := h
    obtain ⟨s, hs, s0, hb⟩ := h
    have sy := (P.T.A.adj _ _ hb.1.ne).1 hb.1
    have sy' : dt (a s) (a y'.1) = 0 := by
      refine mul_left_cancel₀ (y'.2 i) ?_
      have e0 := z0 0; have e1 := z0 1; have e2 := z0 2
      have : a s 0 * (if (0 : Fin 3) = i then 1 else 0) + a s 1 * (if (1 : Fin 3) = i then 1 else 0) + a s 2 * (if (2 : Fin 3) = i then 1 else 0) = (0 : ℝ) := by
        exact ((by intro i; fin_cases i <;> simp : ∀ i : Fin 3, a s 0 * (if (0 : Fin 3) = i then 1 else 0) + a s 1 * (if (1 : Fin 3) = i then 1 else 0) + a s 2 * (if (2 : Fin 3) = i then 1 else 0) = (a s i : ℝ)) i).trans s0
      unfold dt at sy ⊢
      linear_combination this - (a s 0) * e0 - (a s 1) * e1 - (a s 2) * e2 - (a y.1 i) * sy
    have ne : s ≠ y'.1 := fun e => y'.2 i (e ▸ s0)
    have : y'.1 = z.1 := P.thin hb.1.ne ((P.T.A.adj _ _ ne).2 sy') hb.2.1 k hb.2.2
    have sg := P.sg_side' mi y.2 z.2 hL
    exact sg.1 h1.2 (this ▸ h2.2)
  refine P.select J (fun v w hv hw k => ?_) ⟨i, Or.inl rfl⟩ (fun l s z h => ?_) fun l s y z hs s0 hb => ?_
  · rcases hv with rfl | ⟨hv, hv'⟩ | ⟨y, z, rfl, hv, cv⟩
    · exact nF w hw k
    · rcases hw with rfl | ⟨hw, -⟩ | ⟨y, z, rfl, hw, -⟩
      · exact nF v (Or.inr (Or.inl ⟨hv, hv'⟩)) k.symm
      · exact P.T.fail.indep v hv w hw k
      · exact sl v hv hv' y z hw k
    · rcases hw with rfl | ⟨hw, hw'⟩ | ⟨y', z', rfl, hw, cw⟩
      · exact nF _ (Or.inr (Or.inr ⟨y, z, rfl, hv, cv⟩)) k.symm
      · exact sl w hw hw' y z hv k.symm
      · exact ll y z y' z' hv hw cv cw k
  · by_cases li : l = i
    · exact Or.inl (Or.inl (by rw [li]))
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨h.1, P.T.side h.1 li h.2.2.1⟩)))
  · by_cases li : l = i
    · subst li
      right
      have L : Lab G S a l y.1 z.1 := ⟨s, hs, s0, hb⟩
      -- the squares of the two leaves have the sum one
      have e1 := bes _ _ hb.2.2
      have sum : a y.1 l ^ 2 + a z.1 l ^ 2 = 1 := by
        have e1 := P.T.A.unit y.1; have e2 := P.T.A.unit z.1; have e3 := (P.T.A.adj _ _ hb.2.2.ne).1 hb.2.2
        have e4 := (P.T.A.adj _ _ hb.1.ne).1 hb.1; have e5 := (P.T.A.adj _ _ hb.2.1.ne).1 hb.2.1
        obtain ⟨j, k, lj, lk, jk, -⟩ := SignField.others l
        rw [dt3 _ _ lj lk jk] at e1 e2 e3 e4 e5
        rw [s0, zero_mul, zero_add] at e4 e5
        have sj := P.T.side hs lj s0
        -- `y_j z_k = y_k z_j`
        have cr : a y.1 j * a z.1 k = a y.1 k * a z.1 j := mul_left_cancel₀ sj (by linear_combination (a z.1 k) * e4 - (a y.1 k) * e5)
        have n := y.2 l; have n' := z.2 l
        have : (a y.1 l * a z.1 l) ^ 2 = (1 - a y.1 l ^ 2) * (1 - a z.1 l ^ 2) := by
          have h1 : a y.1 l * a z.1 l = -(a y.1 j * a z.1 j + a y.1 k * a z.1 k) := by linear_combination e3
          have h2 : 1 - a y.1 l ^ 2 = a y.1 j ^ 2 + a y.1 k ^ 2 := by linear_combination -e1
          have h3 : 1 - a z.1 l ^ 2 = a z.1 j ^ 2 + a z.1 k ^ 2 := by linear_combination -e2
          rw [h1, h2, h3]; linear_combination (-(a y.1 j * a z.1 k - a y.1 k * a z.1 j)) * cr
        linear_combination this
      have sg := P.sg_side' mi y.2 z.2 L
      rcases lt_trichotomy (a y.1 l ^ 2) (1 / 2) with q | q | q
      · exact Or.inr (Or.inr (Or.inr ⟨z, y, rfl, L.symm, Or.inl (by linarith)⟩))
      · by_cases k : Sg a m y.1
        · exact Or.inl (Or.inr (Or.inr ⟨y, z, rfl, L, Or.inr ⟨q, k⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨z, y, rfl, L.symm, Or.inr ⟨by linarith, by tauto⟩⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨y, z, rfl, L, Or.inl q⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨hs, P.T.side hs li s0⟩))

/-- At least two types occur. -/
theorem Pl.two_types : ∃ (y z : Ints a) (m m' : Fin 3), m ≠ m' ∧ Ty a b m y.1 ∧ Ty a b m' z.1 := by
  obtain ⟨y, -, m, -, t⟩ := P.label_typed 0
  obtain ⟨z, w, m', h, t'⟩ := P.label_typed m
  exact ⟨y, z, m, m', (P.lab_ty z.2 h t').1.symm, t, t'⟩

omit [Fintype V] in
theorem Pl.ty_unique {m m' : Fin 3} {y : Ints a} (t : Ty a b m y.1) (t' : Ty a b m' y.1) : m = m' := Ty.unique P.T.A P.T.B y.2 t t'

omit [Fintype V] in
theorem Pl.no_reach {m m' : Fin 3} {y z : Ints a} (n : m ≠ m') (t : Ty a b m y.1) (t' : Ty a b m' z.1) : ¬(H G S a).Reachable y z := fun r => n (P.ty_unique (P.reach_ty r t) t')

omit P in
theorem reach_of_card {k n : ℕ} (c : Fintype.card (H G S a).ConnectedComponent ≤ k) (kn : k < n) (f : Fin n → Ints a) : ∃ i j, i ≠ j ∧ (H G S a).Reachable (f i) (f j) := by
  obtain ⟨i, j, n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (H G S a).connectedComponentMk (f i)) (by rw [Fintype.card_fin]; omega)
  exact ⟨i, j, n, SimpleGraph.ConnectedComponent.exact e⟩

omit P in
theorem reach4 (c : Fintype.card (H G S a).ConnectedComponent ≤ 3) (p q r s : Ints a) : (H G S a).Reachable p q ∨ (H G S a).Reachable p r ∨ (H G S a).Reachable p s ∨ (H G S a).Reachable q r ∨
    (H G S a).Reachable q s ∨ (H G S a).Reachable r s := by
  obtain ⟨i, j, ij, h⟩ := reach_of_card c (by norm_num : 3 < 4) ![p, q, r, s]
  have h' := h.symm
  fin_cases i <;> fin_cases j <;> simp at ij h h' <;> tauto

omit P in
theorem reach3 (c : Fintype.card (H G S a).ConnectedComponent ≤ 2) (p q r : Ints a) : (H G S a).Reachable p q ∨ (H G S a).Reachable p r ∨ (H G S a).Reachable q r := by
  obtain ⟨i, j, ij, h⟩ := reach_of_card c (by norm_num : 2 < 3) ![p, q, r]
  have h' := h.symm
  fin_cases i <;> fin_cases j <;> simp at ij h h' <;> tauto

/-- With at most three paths no type has three of them. -/
theorem Pl.two_of_three (c : Fintype.card (H G S a).ConnectedComponent ≤ 3) (m : Fin 3) (y1 y2 y3 : Ints a) (t1 : Ty a b m y1.1) (t2 : Ty a b m y2.1) (t3 : Ty a b m y3.1) :
    (H G S a).Reachable y1 y2 ∨ (H G S a).Reachable y1 y3 ∨ (H G S a).Reachable y2 y3 := by
  obtain ⟨z, m', n, t⟩ : ∃ (z : Ints a) (m' : Fin 3), m ≠ m' ∧ Ty a b m' z.1 := by
    obtain ⟨y, z, m1, m2, n, t, t'⟩ := P.two_types
    by_cases e : m = m1
    · exact ⟨z, m2, e ▸ n, t'⟩
    · exact ⟨y, m1, e, t⟩
  have q1 := P.no_reach n t1 t; have q2 := P.no_reach n t2 t; have q3 := P.no_reach n t3 t
  have := reach4 c y1 y2 y3 z
  tauto

/-- **At least four paths** if all old pairs are in one plane. -/
theorem Pl.four_of_one (i : Fin 3) (one : ∀ l s z, Old G F S a l s z → l = i) : 4 ≤ Fintype.card (H G S a).ConnectedComponent := by
  by_contra c
  have c : Fintype.card (H G S a).ConnectedComponent ≤ 3 := by omega
  -- signs for the typed paths, and a leaf of the untyped side if there is one
  obtain ⟨σ, u, hσ, hu, un⟩ : ∃ (σ : Fin 3 → Prop) (u : Ints a → Prop), (∀ m (y z : Ints a), Ty a b m y.1 → Ty a b m z.1 → (Sg a m y.1 ↔ σ m) → (Sg a m z.1 ↔ σ m) → ¬G.Adj y.1 z.1) ∧
      (∀ y, u y → Un a b y.1 ∧ (∀ z, u z → ¬G.Adj y.1 z.1) ∧ ∀ m (z : Ints a), Ty a b m z.1 → (Sg a m z.1 ↔ σ m) → ¬G.Adj y.1 z.1) ∧
      ∀ y z : Ints a, Un a b y.1 → (H G S a).Adj y z → u y ∨ u z := by
    by_cases ex : ∃ y : Ints a, Un a b y.1
    · obtain ⟨y, uy⟩ := ex
      obtain ⟨z, l, hl⟩ := P.has_side y
      have only : ∀ w : Ints a, Un a b w.1 → (H G S a).Reachable y w := fun w uw => by
        by_contra q
        obtain ⟨p, p', m, m', n, t, t'⟩ := P.two_types
        have R := reach4 c y w p p'
        have q1 := P.no_reach n t t'
        have q2 : ¬(H G S a).Reachable y p := fun r => uy m (P.reach_ty r.symm t); have q3 : ¬(H G S a).Reachable y p' := fun r => uy m' (P.reach_ty r.symm t')
        have q4 : ¬(H G S a).Reachable w p := fun r => uw m (P.reach_ty r.symm t); have q5 : ¬(H G S a).Reachable w p' := fun r => uw m' (P.reach_ty r.symm t')
        tauto
      have same : ∀ m (w w' : Ints a), Ty a b m w.1 → Ty a b m w'.1 → (H G S a).Reachable w w' := fun m w w' t t' => by
        by_contra q
        obtain ⟨v, m', n, t''⟩ : ∃ (z : Ints a) (m' : Fin 3), m ≠ m' ∧ Ty a b m' z.1 := by
          obtain ⟨y, z, m1, m2, n, t, t'⟩ := P.two_types
          by_cases e : m = m1
          · exact ⟨z, m2, e ▸ n, t'⟩
          · exact ⟨y, m1, e, t⟩
        have R := reach4 c y w w' v
        have q1 := P.no_reach n t t''; have q2 := P.no_reach n t' t''
        have q3 : ¬(H G S a).Reachable y w := fun r => uy m (P.reach_ty r.symm t); have q4 : ¬(H G S a).Reachable y w' := fun r => uy m (P.reach_ty r.symm t')
        have q5 : ¬(H G S a).Reachable y v := fun r => uy m' (P.reach_ty r.symm t'')
        tauto
      refine ⟨fun m => ∀ w : Ints a, Ty a b m w.1 → G.Adj y.1 w.1 → ¬Sg a m w.1, fun w => w = y, fun m p q t t' h h' k => ?_, ?_, fun p q up h => ?_⟩
      · obtain ⟨i, hi⟩ := P.induced (same m p q t t') k
        have := P.sg_side p.2 q.2 t hi; tauto
      · rintro w rfl
        refine ⟨uy, fun z hz => by rw [hz]; exact G.irrefl, fun m z t h k => ?_⟩
        by_cases s : Sg a m z.1
        · exact (h.1 s) z t k s
        · refine s (h.2 fun w' t' k' => ?_)
          rw [← P.un_one uy t t' k k']; exact s
      · rcases P.un_reach uy (only p up) with e | e
        · exact Or.inl e
        · right
          rcases P.un_reach uy ((only p up).trans h.reachable) with e' | e'
          · exact e'
          · exfalso
            obtain ⟨i, hi⟩ := e; obtain ⟨i', hi'⟩ := e'
            have : i = i' := by
              obtain ⟨s, hs, s0, hb⟩ := hi; obtain ⟨s', hs', s0', hb'⟩ := hi'
              exact (P.un_plane y.2 uy ⟨s', hs', s0', hb'⟩ (fun j => (P.T.out hs j).symm) s0 hb.1.symm).1
            subst this
            exact h.ne (Subtype.ext (P.lab_unique y.2 hi hi'))
    · push Not at ex
      choose σ hσ using fun m => P.pair_choice (P.two_of_three c m)
      exact ⟨σ, fun _ => False, hσ, fun y h => h.elim, fun y z h => absurd h (ex y)⟩
  let J : V → Prop := fun v => v = F i ∨ ∃ y : Ints a, v = y.1 ∧ (u y ∨ ∃ m, Ty a b m v ∧ (Sg a m v ↔ σ m))
  have nF : ∀ y : Ints a, ¬G.Adj (F i) y.1 := fun y k => y.2 i ((P.adjF (P.int_ne y.2 i).symm).1 k)
  refine P.select J (fun v w hv hw k => ?_) ⟨i, Or.inl rfl⟩ (fun l s z h => Or.inl (Or.inl (by rw [one l s z h]))) fun l s y z hs s0 hb => ?_
  · rcases hv with rfl | ⟨y, rfl, hv⟩
    · rcases hw with rfl | ⟨z, rfl, -⟩; exacts [k.ne rfl, nF z k]
    · rcases hw with rfl | ⟨z, rfl, hw⟩
      · exact nF y k.symm
      rcases hv with hv | ⟨m, t, hv⟩ <;> rcases hw with hw | ⟨m', t', hw⟩
      · exact (hu y hv).2.1 z hw k
      · exact (hu y hv).2.2 m' z t' hw k
      · exact (hu z hw).2.2 m y t hv k.symm
      · by_cases e : m = m'
        · subst e; exact hσ m y z t t' hv hw k
        · exact P.no_mixed y.2 z.2 t t' e k
  · right
    have L : Lab G S a l y.1 z.1 := ⟨s, hs, s0, hb⟩
    by_cases uy : Un a b y.1
    · rcases un y z uy ⟨l, L⟩ with h | h
      exacts [Or.inl (Or.inr ⟨y, rfl, Or.inl h⟩), Or.inr (Or.inr ⟨z, rfl, Or.inl h⟩)]
    · unfold Un at uy; push Not at uy
      obtain ⟨m, t⟩ := uy
      have t' := (P.lab_ty y.2 L t).2
      have sg := P.sg_side y.2 z.2 t L
      by_cases h : Sg a m y.1 ↔ σ m
      · exact Or.inl (Or.inr ⟨y, rfl, Or.inr ⟨m, t, h⟩⟩)
      · exact Or.inr (Or.inr ⟨z, rfl, Or.inr ⟨m, t', by tauto⟩⟩)

/-- **At least three paths.** -/
theorem Pl.three (D : Deg G) : 3 ≤ Fintype.card (H G S a).ConnectedComponent := by
  by_contra c
  have c : Fintype.card (H G S a).ConnectedComponent ≤ 2 := by omega
  obtain ⟨y, z, m, m', n, t, t'⟩ := P.two_types
  have all : ∀ w : Ints a, (H G S a).Reachable y w ∨ (H G S a).Reachable z w := fun w => by
    have q := P.no_reach n t t'
    have := reach3 c y z w
    tauto
  obtain ⟨i, mi, mi'⟩ := third3 m m' n
  have := P.four_of_one i fun l s w h => by
    by_contra li
    obtain ⟨ax, ax', sw⟩ := Old.ax P h
    obtain ⟨p, hp⟩ := P.touch D ax h.2.2.1; obtain ⟨q, hq⟩ := P.touch D ax' h.2.2.2.1
    have ty : ∀ {v : V} {p : Ints a}, (∀ j, v ≠ F j) → a v l = 0 → G.Adj v p.1 → (l = m → (H G S a).Reachable z p) ∧ (l = m' → (H G S a).Reachable y p) := fun {v p} ax v0 h => by
      rcases all p with r | r
      · exact ⟨fun e => absurd e.symm (P.contact_ty ax v0 p.2 (P.reach_ty r t) h), fun _ => r⟩
      · exact ⟨fun _ => r, fun e => absurd e.symm (P.contact_ty ax v0 p.2 (P.reach_ty r t') h)⟩
    have h1 := ty ax h.2.2.1 hp; have h2 := ty ax' h.2.2.2.1 hq
    rcases all3 n mi mi' l with e | e | e
    · exact P.touch_once ax ax' h.2.2.1 h.2.2.2.1 sw ((h1.1 e).symm.trans (h2.1 e)) (P.reach_ty (h1.1 e) t') hp hq
    · exact P.touch_once ax ax' h.2.2.1 h.2.2.2.1 sw ((h1.2 e).symm.trans (h2.2 e)) (P.reach_ty (h1.2 e) t) hp hq
    · exact li e
  omega

end

end MissingSignPaths
