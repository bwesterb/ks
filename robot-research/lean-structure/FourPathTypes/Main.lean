import FourSignPaths.Main
import FourPathTypes.Tri

/-!
# At four paths every interior has a type (math-model 107s)

READ THIS.  No hypothesis.  `Loss x S F` and `numPaths x S F`: see `MissingSignPaths.Statement`.  `co f x`: the coordinates of the unit vectors in the orthonormal frame `f` on the lines of `F`.

`Pl G F S a b` is the pair of placements of the text: `a` and `b` are coordinates of the same system (the same graph of right angles, axes in the same places, equal squared products within `S`), all
of `S` in coordinate planes, and the slopes of ALL rays of `S` have opposite signs in `a` and `b`.  `Ty a b m v`: changing the sign of the coordinate `m` in `a` gives the line of `v` in `b`; the
text calls this the type of the two planes other than `m`. -/

open OneFailure FieldRecovered MissingSignPaths
open scoped Classical
open TwoThreefold (bases)

namespace FourPathTypes

/-- The interiors `p 0, ..., p 3` are on four different paths and every path contains one of them. -/
structure Four {V : Type} (x : V → TriangleRules.E) (S : Set V) (F : Fin 3 → V) (p : Fin 4 → V) : Prop where
  int : ∀ i, Interior x F (p i)
  apart : ∀ i j, i ≠ j → ¬(sideGraph x S F).Reachable ⟨p i, int i⟩ ⟨p j, int j⟩
  all : ∀ v, ∃ i, (sideGraph x S F).Reachable ⟨p i, int i⟩ v

/-- **The theorem of 107s**: if there are just four paths (equality in 107q), every interior has a type, and the types of the four paths are `m, m, m, l` or `m, m, l, k`. -/
def Theorem107s : Prop := ∀ (V : Type) [Fintype V] (x : V → TriangleRules.E) (S : Set V) (F : Fin 3 → V), Loss x S F → numPaths x S F = 4 →
  ∃ (f : Fin 3 → TriangleRules.E) (b : V → Fin 3 → ℝ), (∀ i, ∃ r : ℝ, r ≠ 0 ∧ x (F i) = r • f i) ∧ Pl (TriangleRules.orthGraph x) F S (co f x) b ∧
    (∀ v, Interior x F v → ∃ m, Ty (co f x) b m v) ∧
    ∃ (p : Fin 4 → V) (l k m : Fin 3), l ≠ k ∧ l ≠ m ∧ k ≠ m ∧ Four x S F p ∧ Ty (co f x) b m (p 0) ∧ Ty (co f x) b m (p 1) ∧ Ty (co f x) b l (p 2) ∧ (Ty (co f x) b m (p 3) ∨ Ty (co f x) b k (p 3))

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

/-- Four paths: representatives. -/
theorem reps (c : Fintype.card (H G S a).ConnectedComponent = 4) : ∃ p : Fin 4 → Ints a, (∀ i j, i ≠ j → ¬(H G S a).Reachable (p i) (p j)) ∧ ∀ w, ∃ i, (H G S a).Reachable (p i) w := by
  let e := (Fintype.equivFinOfCardEq c).symm
  choose p hp using fun i => (e i).exists_rep
  refine ⟨p, fun i j ij r => ij (e.injective ?_), fun w => ?_⟩
  · rw [← hp i, ← hp j]; exact SimpleGraph.ConnectedComponent.sound r
  · obtain ⟨i, hi⟩ := e.surjective ((H G S a).connectedComponentMk w)
    exact ⟨i, SimpleGraph.ConnectedComponent.exact ((hp i).trans hi)⟩

/-- Every interior has a type. -/
theorem typed_of_four (P : Pl G F S a b) (D : Deg G) (c : Fintype.card (H G S a).ConnectedComponent = 4) : ∀ y : Ints a, ∃ t, Ty a b t y.1 := by
  obtain ⟨p, ap, al⟩ := reps c
  obtain ⟨y1, y2, m1, m2, n12, t1, t2⟩ := P.two_types
  have q12 := P.no_reach n12 t1 t2
  -- among five interiors two are on one path, and three do not reach everything
  have five : ∀ q : Fin 5 → Ints a, ∃ i j, i < j ∧ (H G S a).Reachable (q i) (q j) := fun q => by
    obtain ⟨i, j, n, r⟩ := reach_of_card c.le (by norm_num : 4 < 5) q
    rcases lt_or_gt_of_ne n with h | h
    exacts [⟨i, j, h, r⟩, ⟨j, i, h, r.symm⟩]
  have more : ∀ q : Fin 3 → Ints a, ∃ w, ∀ i, ¬(H G S a).Reachable (q i) w := fun q => by
    by_contra no
    push Not at no
    choose f hf using fun i => no (p i)
    obtain ⟨i, j, ij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    exact ap i j ij ((hf i).symm.trans (e ▸ hf j))
  have un_iff : ∀ {u w : Ints a}, (H G S a).Reachable u w → Un a b u.1 → Un a b w.1 := fun r h t ht => h t (P.reach_ty r.symm ht)
  by_contra no
  push Not at no
  obtain ⟨y, uy⟩ := no
  have uy : Un a b y.1 := uy
  have ny : ∀ {w : Ints a} {t}, Ty a b t w.1 → ¬(H G S a).Reachable y w := fun ht r => un_iff r uy _ ht
  obtain ⟨z, g, s, hs, s0, hb⟩ := P.has_side y
  have L : Lab G S a g y.1 z.1 := ⟨s, hs, s0, hb⟩
  obtain ⟨k, k1, k2⟩ := third3 m1 m2 n12
  obtain ⟨w, hw⟩ := more ![y, y1, y2]
  have w0 : ¬(H G S a).Reachable y w := hw 0
  have w1 : ¬(H G S a).Reachable y1 w := hw 1
  have w2 : ¬(H G S a).Reachable y2 w := hw 2
  -- everything is on the path of one of the four
  have all : ∀ v, (H G S a).Reachable y v ∨ (H G S a).Reachable y1 v ∨ (H G S a).Reachable y2 v ∨ (H G S a).Reachable w v := fun v => by
    obtain ⟨i, j, ij, r⟩ := five ![y, y1, y2, w, v]
    have n1 := ny t1; have n2 := ny t2
    fin_cases i <;> fin_cases j <;> simp at ij r <;> tauto
  by_cases uw : Un a b w.1
  · obtain ⟨z', g', s', hs', s0', hb'⟩ := P.has_side w
    have L' : Lab G S a g' w.1 z'.1 := ⟨s', hs', s0', hb'⟩
    have yz : (H G S a).Reachable y z := SimpleGraph.Adj.reachable ⟨g, L⟩
    have wz : (H G S a).Reachable w z' := SimpleGraph.Adj.reachable ⟨g', L'⟩
    have ap : ∀ u v : Ints a, (u = y ∨ u = z) → (v = w ∨ v = z') → u ≠ v := fun u v hu hv e => by
      have ru : (H G S a).Reachable y u := by rcases hu with rfl | rfl; exacts [.refl _, yz]
      have rv : (H G S a).Reachable w v := by rcases hv with rfl | rfl; exacts [.refl _, wz]
      exact w0 (ru.trans (e ▸ rv.symm))
    refine P.no_11 D k1 n12 k2.symm (s := ![s, s']) (y := ![y, w]) (z := ![z, z']) (g := ![g, g']) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i; fin_cases i; exacts [uy, uw]
    · intro i; fin_cases i; exacts [hs, hs']
    · intro i; fin_cases i; exacts [s0, s0']
    · intro i; fin_cases i; exacts [hb, hb']
    · intro i j ij u v hu hv
      fin_cases i <;> fin_cases j
      exacts [absurd rfl ij, ap u v hu hv, (ap v u hv hu).symm, absurd rfl ij]
    · intro v
      rcases all v with r | r | r | r
      · exact Or.inl ⟨0, P.un_comp uy L r⟩
      · exact Or.inr (Or.inl (P.reach_ty r t1))
      · exact Or.inr (Or.inr (P.reach_ty r t2))
      · exact Or.inl ⟨1, P.un_comp uw L' r⟩
    · intro t u v hu hv
      have key : ∀ {u : Ints a}, Ty a b t u.1 → (t = m1 ∧ (H G S a).Reachable y1 u) ∨ (t = m2 ∧ (H G S a).Reachable y2 u) := fun {u} hu => by
        rcases all u with r | r | r | r
        · exact absurd hu (un_iff r uy t)
        · exact Or.inl ⟨P.ty_unique (P.reach_ty r.symm hu) t1, r⟩
        · exact Or.inr ⟨P.ty_unique (P.reach_ty r.symm hu) t2, r⟩
        · exact absurd hu (un_iff r uw t)
      rcases key hu with ⟨e, r⟩ | ⟨e, r⟩ <;> rcases key hv with ⟨e', r'⟩ | ⟨e', r'⟩
      exacts [r.symm.trans r', absurd (e.symm.trans e') n12, absurd (e'.symm.trans e) n12, r.symm.trans r']
  · unfold Un at uw; push Not at uw
    obtain ⟨t, tw⟩ := uw
    by_cases tk : t = k
    · subst tk
      have gg := P.un_has D uy L
      have cls : ∀ v : Ints a, (v = y ∨ v = z) ∨ (Ty a b m1 v.1 ∧ (H G S a).Reachable y1 v) ∨ (Ty a b m2 v.1 ∧ (H G S a).Reachable y2 v) ∨ (Ty a b t v.1 ∧ (H G S a).Reachable w v) := fun v => by
        rcases all v with r | r | r | r
        exacts [Or.inl (P.un_comp uy L r), Or.inr (Or.inl ⟨P.reach_ty r t1, r⟩), Or.inr (Or.inr (Or.inl ⟨P.reach_ty r t2, r⟩)), Or.inr (Or.inr (Or.inr ⟨P.reach_ty r tw, r⟩))]
      refine P.no_111 D uy hs s0 hb (fun v => ?_) (fun t' u v hu hv => ?_) fun t' => ?_
      · rcases cls v with h | h | h | h
        exacts [Or.inl h, Or.inr ⟨_, h.1⟩, Or.inr ⟨_, h.1⟩, Or.inr ⟨_, h.1⟩]
      · have key : ∀ {u : Ints a}, Ty a b t' u.1 → (t' = m1 ∧ (H G S a).Reachable y1 u) ∨ (t' = m2 ∧ (H G S a).Reachable y2 u) ∨ (t' = t ∧ (H G S a).Reachable w u) := fun {u} hu => by
          rcases cls u with h | h | h | h
          · exfalso; rcases h with rfl | rfl; exacts [uy _ hu, P.un_other uy L _ hu]
          exacts [Or.inl ⟨P.ty_unique hu h.1, h.2⟩, Or.inr (Or.inl ⟨P.ty_unique hu h.1, h.2⟩), Or.inr (Or.inr ⟨P.ty_unique hu h.1, h.2⟩)]
        rcases key hu with ⟨e, r⟩ | ⟨e, r⟩ | ⟨e, r⟩ <;> rcases key hv with ⟨e', r'⟩ | ⟨e', r'⟩ | ⟨e', r'⟩ <;> first
          | exact r.symm.trans r' | exact absurd (e.symm.trans e') n12 | exact absurd (e'.symm.trans e) n12 | exact absurd (e.symm.trans e') k1 | exact absurd (e'.symm.trans e) k1 | exact absurd (e.symm.trans e') k2 |
            exact absurd (e'.symm.trans e) k2
      · rcases all3 n12 k1 k2 t' with rfl | rfl | rfl; exacts [⟨y1, t1⟩, ⟨y2, t2⟩, ⟨w, tw⟩]
    · -- two paths of one of the two types
      have key : ∀ (m l : Fin 3) (p q : Ints a), m ≠ l → m ≠ k → l ≠ k → Ty a b m p.1 → Ty a b m w.1 → Ty a b l q.1 →
          (∀ v, (H G S a).Reachable y v ∨ (H G S a).Reachable p v ∨ (H G S a).Reachable q v ∨ (H G S a).Reachable w v) → False := fun m l p q ml mk lk tp tw tq all => by
        refine P.no_211 D lk ml.symm mk.symm uy hs s0 hb (fun v => ?_) (fun u v hu hv => ?_) fun u1 u2 u3 h1 h2 h3 => ?_
        · rcases all v with r | r | r | r
          exacts [Or.inl (P.un_comp uy L r), Or.inr (Or.inr (P.reach_ty r tp)), Or.inr (Or.inl (P.reach_ty r tq)), Or.inr (Or.inr (P.reach_ty r tw))]
        · have f : ∀ {u : Ints a}, Ty a b l u.1 → (H G S a).Reachable q u := fun {u} hu => by
            rcases all u with r | r | r | r
            · exact absurd r (ny hu)
            · exact absurd (P.ty_unique (P.reach_ty r tp) hu) ml
            · exact r
            · exact absurd (P.ty_unique (P.reach_ty r tw) hu) ml
          exact (f hu).symm.trans (f hv)
        · have f : ∀ {u : Ints a}, Ty a b m u.1 → (H G S a).Reachable p u ∨ (H G S a).Reachable w u := fun {u} hu => by
            rcases all u with r | r | r | r
            · exact absurd r (ny hu)
            · exact Or.inl r
            · exact absurd (P.ty_unique hu (P.reach_ty r tq)) ml
            · exact Or.inr r
          rcases f h1 with r1 | r1 <;> rcases f h2 with r2 | r2 <;> rcases f h3 with r3 | r3 <;> first
            | exact Or.inl (r1.symm.trans r2) | exact Or.inr (Or.inl (r1.symm.trans r3)) | exact Or.inr (Or.inr (r2.symm.trans r3))
      rcases all3 n12 k1 k2 t with rfl | rfl | rfl
      · exact key t m2 y1 y2 n12 k1 k2 t1 tw t2 all
      · exact key t m1 y2 y1 n12.symm k2 k1 t2 tw t1 fun v => by have := all v; tauto
      · exact tk rfl

/-- **The lists of types.** -/
theorem lists_of_four (P : Pl G F S a b) (D : Deg G) (c : Fintype.card (H G S a).ConnectedComponent = 4) : ∃ (p : Fin 4 → Ints a) (l k m : Fin 3), l ≠ k ∧ l ≠ m ∧ k ≠ m ∧
    (∀ i j, i ≠ j → ¬(H G S a).Reachable (p i) (p j)) ∧ (∀ w, ∃ i, (H G S a).Reachable (p i) w) ∧ Ty a b m (p 0).1 ∧ Ty a b m (p 1).1 ∧ Ty a b l (p 2).1 ∧ (Ty a b m (p 3).1 ∨ Ty a b k (p 3).1) := by
  have typed := typed_of_four P D c
  obtain ⟨p, ap, al⟩ := reps c
  choose τ hτ using fun i => typed (p i)
  have tyu : ∀ {w : Ints a} {t i}, (H G S a).Reachable (p i) w → Ty a b t w.1 → t = τ i := fun r h => P.ty_unique (P.reach_ty r.symm h) (hτ _)
  -- not one type only
  have n1 : ¬∀ i, τ i = τ 0 := fun h => by
    obtain ⟨y1, y2, m1, m2, n12, t1, t2⟩ := P.two_types
    obtain ⟨i, r⟩ := al y1; obtain ⟨j, r'⟩ := al y2
    exact n12 (by rw [tyu r t1, tyu r' t2, h i, h j])
  -- not two and two
  have n2 : ∀ π : Equiv.Perm (Fin 4), ¬(τ (π 0) = τ (π 1) ∧ τ (π 2) = τ (π 3) ∧ τ (π 0) ≠ τ (π 2)) := fun π ⟨h1, h2, h3⟩ => by
    obtain ⟨k, k1, k2⟩ := third3 _ _ h3
    have four : ∀ i, i = π 0 ∨ i = π 1 ∨ i = π 2 ∨ i = π 3 := fun i => by
      obtain ⟨j, rfl⟩ := π.surjective i
      fin_cases j; exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))]
    refine P.no_22 D k1 h3 k2.symm (fun y => ?_) fun t y1 y2 y3 t1 t2 t3 => ?_
    · obtain ⟨i, r⟩ := al y
      have := P.reach_ty r (hτ i)
      rcases four i with rfl | rfl | rfl | rfl
      exacts [Or.inl this, Or.inl (h1 ▸ this), Or.inr this, Or.inr (h2 ▸ this)]
    · obtain ⟨i1, r1⟩ := al y1; obtain ⟨i2, r2⟩ := al y2; obtain ⟨i3, r3⟩ := al y3
      have e1 := tyu r1 t1; have e2 := tyu r2 t2; have e3 := tyu r3 t3
      have : i1 = i2 ∨ i1 = i3 ∨ i2 = i3 := by
        have a0 : τ (π 1) ≠ τ (π 2) := h1 ▸ h3
        have a1 : τ (π 0) ≠ τ (π 3) := h2 ▸ h3
        have a2 : τ (π 1) ≠ τ (π 3) := h2 ▸ a0
        rcases four i1 with rfl | rfl | rfl | rfl <;> rcases four i2 with rfl | rfl | rfl | rfl <;> rcases four i3 with rfl | rfl | rfl | rfl <;> first
          | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; simp_all)
      rcases this with rfl | rfl | rfl
      exacts [Or.inl (r1.symm.trans r2), Or.inr (Or.inl (r1.symm.trans r3)), Or.inr (Or.inr (r2.symm.trans r3))]
  -- a permutation
  have comb : ∀ τ : Fin 4 → Fin 3, (¬∀ i, τ i = τ 0) → (∀ π : Equiv.Perm (Fin 4), ¬(τ (π 0) = τ (π 1) ∧ τ (π 2) = τ (π 3) ∧ τ (π 0) ≠ τ (π 2))) →
      ∃ π : Equiv.Perm (Fin 4), τ (π 0) = τ (π 1) ∧ τ (π 2) ≠ τ (π 0) ∧ (τ (π 3) = τ (π 0) ∨ (τ (π 3) ≠ τ (π 0) ∧ τ (π 3) ≠ τ (π 2))) := by decide +kernel
  obtain ⟨π, h1, h2, h3⟩ := comb τ n1 n2
  obtain ⟨k, k1, k2⟩ := third3 _ _ h2
  refine ⟨p ∘ π, τ (π 2), k, τ (π 0), k1, h2, k2.symm, fun i j ij => ap _ _ fun e => ij (π.injective e), fun w => ?_, hτ _, by rw [h1]; exact hτ _, hτ _, ?_⟩
  · obtain ⟨i, r⟩ := al w; exact ⟨π.symm i, by simpa using r⟩
  · rcases h3 with h3 | ⟨h3, h4⟩
    · left; rw [← h3]; exact hτ _
    · right
      have : ∀ a b c d : Fin 3, b ≠ a → b ≠ c → a ≠ c → d ≠ a → d ≠ b → c = d := by decide
      rw [this _ _ _ _ h2 k1 k2 h3 h4]; exact hτ _

end

theorem theorem107s : Theorem107s := by
  intro V _ x S F h four
  obtain ⟨f, b, af, P⟩ := FourSignPaths.exists_pl_of_loss h
  have e4 := (paths_of h.crit af P).2
  rw [four] at e4
  have D := deg_of_critical h.crit
  obtain ⟨p, l, k, m, lk, lm, km, ap, al, t⟩ := lists_of_four P D e4.symm
  have typed := typed_of_four P D e4.symm
  have e : Interior x F = Int (co f x) := by
    funext v; refine propext (forall_congr' fun i => not_congr ?_)
    obtain ⟨r, r0, e⟩ := af i
    rw [e, real_inner_smul_left, mul_eq_zero, or_iff_right r0]
    show _ ↔ _ / _ = _
    rw [div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.2 (h.crit.ks.ne_zero v))]
  refine ⟨f, b, af, P, fun v hv => typed ⟨v, e ▸ hv⟩, fun i => (p i).1, l, k, m, lk, lm, km, ?_, t⟩
  have key : ∀ I : V → Prop, I = Int (co f x) → ∀ Γ : SimpleGraph {v // I v}, (∀ y z, Γ.Adj y z ↔ ∃ s ∈ S, Base (TriangleRules.orthGraph x) s y.1 z.1) →
      ∃ i : ∀ i, I (p i).1, (∀ j j', j ≠ j' → ¬Γ.Reachable ⟨_, i j⟩ ⟨_, i j'⟩) ∧ ∀ v, ∃ j, Γ.Reachable ⟨_, i j⟩ v := by
    rintro _ rfl Γ hΓ
    obtain rfl : Γ = H (TriangleRules.orthGraph x) S (co f x) := by
      ext y z; rw [hΓ]
      exact ⟨fun ⟨s, hs, h⟩ => (P.plane s hs).elim fun i hi => ⟨i, s, hs, hi, h⟩, fun ⟨i, s, hs, _, h⟩ => ⟨s, hs, h⟩⟩
    exact ⟨fun i => (p i).2, ap, al⟩
  obtain ⟨i, h1, h2⟩ := key _ e (sideGraph x S F) fun _ _ => Iff.rfl
  exact ⟨i, h1, h2⟩

end FourPathTypes
