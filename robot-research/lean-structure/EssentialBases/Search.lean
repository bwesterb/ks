import EssentialBases.Family
import EssentialBases.Coordinates
import EssentialBases.SearchSides
import EssentialBases.SearchTriples
import EssentialBases.Systems

/-!
# The computer-assisted part is proved: `equalitySearch : EqualitySearch`

`Srch.cubic.none`, `Srch.peres.none`: the two refutations.  `Coordinates.lean`: the equalities give the coordinates.  Here: the
six bases as patterns, and the plane rays of the side bases.
-/

open TwelveInterior SixSearch SixResidual

namespace EssentialBases

lemma move_dot (π : Equiv.Perm (Fin 3)) (u v : Vec) : dot (move π 1 u) (move π 1 v) = dot u v := by
  have e : ∀ u v : Vec, dot u v = ∑ i, u i * v i := fun u v => by rw [Fin.sum_univ_three]; rfl
  rw [e, e, ← Equiv.sum_comp π fun i => u i * v i]
  simp [move]

lemma move_pl (π : Equiv.Perm (Fin 3)) (u : Vec) (i : Fin 3) : Pl i (move π 1 u) ↔ Pl (π i) u := by
  simp only [Pl, move, Pi.one_apply, one_mul]
  refine and_congr_right fun _ => ⟨fun h j hj => ?_, fun h j hj => h _ (fun e => hj (π.injective e))⟩
  obtain ⟨j, rfl⟩ := π.surjective j
  exact h j fun e => hj (by rw [e])

/-- A ray of a plane orthogonal to an interior ray of the system belongs to the system, if the system has such a ray. -/
lemma rayOf_plane {W : Type*} {m : W → Vec} {i : Fin 3} {u r : Vec} (hu : Pl i u) (h0 : dot u r = 0) {w h : W} {s : ℝ}
    (hs : s ≠ 0) (hr : r = s • m w) (hw : ∀ j, r j ≠ 0) (hh : Pl i (m h)) (hd : dot (m h) (m w) = 0) : IsRayOf m u := by
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨t, ht, e⟩ := plane_unique hu hh ⟨j, hj, hw j⟩ h0 (by rw [hr, dot_comm, dot_smul, dot_comm, hd, mul_zero])
  exact ⟨h, t, ht, e⟩

/-- From the pair of ratios to the ray. -/
lemma ray_of_ratio {u v : Vec} (hu : ∀ i, u i ≠ 0) (hv : v 0 ≠ 0) (h : norm2 u = (v 1 / v 0, v 2 / v 0)) :
    ∃ s : ℝ, s ≠ 0 ∧ u = s • v := by
  refine ⟨u 0 / v 0, div_ne_zero (hu 0) hv, ?_⟩
  unfold norm2 at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have a := hu 0
  rw [div_eq_div_iff a hv] at h1 h2
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul]
  · field_simp
  · field_simp; linarith
  · field_simp; linarith

/-- The interior rays of the family, numbered base by base. -/
def list15 (A B C D F G : Fin 3 → Vec) (x : ℕ) : Vec :=
  ([A 0, A 1, A 2, B 0, B 1, B 2, C 0, C 1, C 2, D 0, D 1, F 0, F 1, G 0, G 1] : List Vec).getD x 0
def list12 (A B C D F G : Fin 3 → Vec) (x : ℕ) : Vec :=
  ([A 0, A 1, B 0, B 1, C 0, C 1, D 0, D 1, F 0, F 1, G 0, G 1] : List Vec).getD x 0

lemma edge_pl {i : Fin 3} {p q : Fin 4} {t : Fin 3 → Vec} (h : Edge i p q t) : Pl i (t 2) := ⟨h.2.2.2.1, h.2.2.2.2⟩

lemma word_dot {t : Fin 3 → Vec} (h : Orth t) : dot (t 0) (t 1) = 0 ∧ dot (t 0) (t 2) = 0 ∧ dot (t 1) (t 2) = 0 ∧
    dot (t 1) (t 0) = 0 ∧ dot (t 2) (t 0) = 0 ∧ dot (t 2) (t 1) = 0 :=
  ⟨h _ _ (by decide), h _ _ (by decide), h _ _ (by decide), h _ _ (by decide), h _ _ (by decide), h _ _ (by decide)⟩

theorem cubic_has {A B C D F G : Fin 3 → Vec} (hA : Word 0 1 2 A) (hB : Word 0 1 3 B) (hC : Word 0 2 3 C)
    (hD : Edge 0 2 3 D) (hF : Edge 1 1 3 F) (hG : Edge 2 1 2 G) :
    Srch.Has Srch.cubicP ![A, B, C, D, F, G] (list15 A B C D F G) where
  n15 := le_refl 15
  tail k hk := by
    show ((Srch.cubicP.C >>> (2 * k)) &&& 3) = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le (show Srch.cubicP.C < 2 ^ 30 by decide)
      (Nat.pow_le_pow_right (by omega) (by change 15 ≤ k at hk; omega)))]; rfl
  len := rfl
  octs k hk := by
    change k < 15 at hk
    interval_cases k
    exacts [⟨0, rfl, hA.2.1⟩, ⟨1, rfl, hA.2.2.1⟩, ⟨2, rfl, hA.2.2.2⟩, ⟨0, rfl, hB.2.1⟩, ⟨1, rfl, hB.2.2.1⟩, ⟨3, rfl, hB.2.2.2⟩,
      ⟨0, rfl, hC.2.1⟩, ⟨2, rfl, hC.2.2.1⟩, ⟨3, rfl, hC.2.2.2⟩, ⟨2, rfl, hD.2.1⟩, ⟨3, rfl, hD.2.2.1⟩, ⟨1, rfl, hF.2.1⟩,
      ⟨3, rfl, hF.2.2.1⟩, ⟨1, rfl, hG.2.1⟩, ⟨2, rfl, hG.2.2.1⟩]
  rays k x hx := by
    fin_cases k <;> simp [Srch.cubicP] at hx <;> rcases hx with rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩ <;> first
      | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  orth k x hx y hy hxy := by
    have a := word_dot hA.1; have b := word_dot hB.1; have c := word_dot hC.1
    have d := word_dot hD.1; have f := word_dot hF.1; have g := word_dot hG.1
    fin_cases k <;> simp [Srch.cubicP] at hx hy <;> rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
      | exact absurd rfl hxy
      | exact a.1 | exact a.2.1 | exact a.2.2.1 | exact a.2.2.2.1 | exact a.2.2.2.2.1 | exact a.2.2.2.2.2
      | exact b.1 | exact b.2.1 | exact b.2.2.1 | exact b.2.2.2.1 | exact b.2.2.2.2.1 | exact b.2.2.2.2.2
      | exact c.1 | exact c.2.1 | exact c.2.2.1 | exact c.2.2.2.1 | exact c.2.2.2.2.1 | exact c.2.2.2.2.2
      | exact d.1 | exact d.2.2.2.1 | exact f.1 | exact f.2.2.2.1 | exact g.1 | exact g.2.2.2.1
  side k hk := by
    have d := word_dot hD.1; have f := word_dot hF.1; have g := word_dot hG.1
    fin_cases k
    · exact absurd rfl hk
    · exact absurd rfl hk
    · exact absurd rfl hk
    · refine ⟨0, rfl, 2, edge_pl hD, fun x hx => ?_⟩
      simp [Srch.cubicP] at hx
      rcases hx with rfl | rfl
      exacts [d.2.2.2.2.1, d.2.2.2.2.2]
    · refine ⟨1, rfl, 2, edge_pl hF, fun x hx => ?_⟩
      simp [Srch.cubicP] at hx
      rcases hx with rfl | rfl
      exacts [f.2.2.2.2.1, f.2.2.2.2.2]
    · refine ⟨2, rfl, 2, edge_pl hG, fun x hx => ?_⟩
      simp [Srch.cubicP] at hx
      rcases hx with rfl | rfl
      exacts [g.2.2.2.2.1, g.2.2.2.2.2]

theorem peres_has {A B C D F G : Fin 3 → Vec} (hA : Edge 0 0 1 A) (hB : Edge 0 2 3 B) (hC : Edge 1 0 2 C)
    (hD : Edge 1 1 3 D) (hF : Edge 2 0 3 F) (hG : Edge 2 1 2 G) :
    Srch.Has Srch.peresP ![A, B, C, D, F, G] (list12 A B C D F G) where
  n15 := by decide
  tail k hk := by
    show ((Srch.peresP.C >>> (2 * k)) &&& 3) = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le (show Srch.peresP.C < 2 ^ 24 by decide)
      (Nat.pow_le_pow_right (by omega) (by change 12 ≤ k at hk; omega)))]; rfl
  len := rfl
  octs k hk := by
    change k < 12 at hk
    interval_cases k
    exacts [⟨0, rfl, hA.2.1⟩, ⟨1, rfl, hA.2.2.1⟩, ⟨2, rfl, hB.2.1⟩, ⟨3, rfl, hB.2.2.1⟩, ⟨0, rfl, hC.2.1⟩, ⟨2, rfl, hC.2.2.1⟩,
      ⟨1, rfl, hD.2.1⟩, ⟨3, rfl, hD.2.2.1⟩, ⟨0, rfl, hF.2.1⟩, ⟨3, rfl, hF.2.2.1⟩, ⟨1, rfl, hG.2.1⟩, ⟨2, rfl, hG.2.2.1⟩]
  rays k x hx := by
    fin_cases k <;> simp [Srch.peresP] at hx <;> rcases hx with rfl | rfl <;> refine ⟨by decide, ?_⟩ <;> first
      | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
  orth k x hx y hy hxy := by
    have a := word_dot hA.1; have b := word_dot hB.1; have c := word_dot hC.1
    have d := word_dot hD.1; have f := word_dot hF.1; have g := word_dot hG.1
    fin_cases k <;> simp [Srch.peresP] at hx hy <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first
      | exact absurd rfl hxy
      | exact a.1 | exact a.2.2.2.1 | exact b.1 | exact b.2.2.2.1 | exact c.1 | exact c.2.2.2.1
      | exact d.1 | exact d.2.2.2.1 | exact f.1 | exact f.2.2.2.1 | exact g.1 | exact g.2.2.2.1
  side k hk := by
    have go : ∀ {i : Fin 3} {p q : Fin 4} {t : Fin 3 → Vec} {x y : ℕ} {R : ℕ → Vec}, Edge i p q t → R x = t 0 → R y = t 1 →
        ∃ j, Pl i (t j) ∧ ∀ z ∈ [x, y], dot (t j) (R z) = 0 := by
      intro i p q t x y R h h0 h1
      have d := word_dot h.1
      refine ⟨2, edge_pl h, fun z hz => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · rw [h0]; exact d.2.2.2.2.1
      · rw [h1]; exact d.2.2.2.2.2
    fin_cases k
    exacts [⟨0, rfl, go hA rfl rfl⟩, ⟨0, rfl, go hB rfl rfl⟩, ⟨1, rfl, go hC rfl rfl⟩, ⟨1, rfl, go hD rfl rfl⟩,
      ⟨2, rfl, go hF rfl rfl⟩, ⟨2, rfl, go hG rfl rfl⟩]

set_option maxRecDepth 100000 in
/-- The plane rays of the three side bases of the cubic system. -/
lemma cubic_plane : ∀ w : Fin 2, ∀ x : Fin 3, let k := ![9, 11, 13] x
    let i := if w = 0 then x else Equiv.swap 1 2 x
    let c := if w = 0 then Srch.cname0 k else Srch.cname1 k
    CubicSystem.Listed (12, i) c ∧ CubicSystem.coef (12, i) i = 0 ∧ ∀ l, l ≠ i → CubicSystem.coef (12, i) l ≠ 0 := by
  decide +kernel

/-- **The computer-assisted part of 056d and 047b.** -/
theorem equalitySearch : EqualitySearch := by
  constructor
  · intro A B C D F G hA hB hC hD hF hG hs
    have H := cubic_has hA hB hC hD hF hG
    obtain ⟨g, hg, hE⟩ := Srch.goal_of_none Srch.cubic.none H hs
    set R := list15 A B C D F G with hR
    have hn := fun k => (H.fact k).1
    have ho := fun k => (H.fact k).2
    have ne : ∀ x < 15, ∀ i, R x i ≠ 0 := fun x hx => by obtain ⟨q, -, h⟩ := H.octs x hx; exact h.ne
    have p0 := H.perp 0 (x := 0) (y := 2) (by decide) (by decide) (by decide)
    have p1 := H.perp 1 (x := 3) (y := 5) (by decide) (by decide) (by decide)
    have p1' := H.perp 1 (x := 3) (y := 4) (by decide) (by decide) (by decide)
    have p4 := H.perp 4 (x := 11) (y := 12) (by decide) (by decide) (by decide)
    have p5 := H.perp 5 (x := 13) (y := 14) (by decide) (by decide) (by decide)
    -- from the interior rays to all rays
    have fin : ∀ (π : Equiv.Perm (Fin 3)) (nm : ℕ → CubicSystem.Ray),
        (∀ x < 15, ∃ s : ℝ, s ≠ 0 ∧ R x = s • move π 1 (cubicVec (nm x))) →
        (∀ x : Fin 3, CubicSystem.Listed (12, π x) (nm (![9, 11, 13] x)) ∧ CubicSystem.coef (12, π x) (π x) = 0 ∧
          ∀ l, l ≠ π x → CubicSystem.coef (12, π x) l ≠ 0) →
        ∀ k j, IsRayOf (fun w => move π 1 (cubicVec w)) (![A, B, C, D, F, G] k j) := by
      intro π nm h h'
      have I : ∀ x < 15, IsRayOf (fun w => move π 1 (cubicVec w)) (R x) := fun x hx => ⟨nm x, h x hx⟩
      have P : ∀ (i : Fin 3) (u : Vec), Pl i u → dot u (R (![9, 11, 13] i)) = 0 →
          IsRayOf (fun w => move π 1 (cubicVec w)) u := by
        intro i u hu h0
        have lt : ![9, 11, 13] i < 15 := by clear h0 hu; revert i; decide
        obtain ⟨s, hs, e⟩ := h _ lt
        obtain ⟨h1, h2, h3⟩ := h' i
        exact rayOf_plane (m := fun w => move π 1 (cubicVec w)) (h := (12, π i)) hu h0 hs e (ne _ lt)
          ((move_pl _ _ _).2 ⟨cubic_zero.2 h2, fun l hl e => h3 l hl (cubic_zero.1 e)⟩)
          (by rw [move_dot]; exact cubic_dot.2 h1)
      have d := word_dot hD.1; have f := word_dot hF.1; have g := word_dot hG.1
      intro k j
      fin_cases k <;> fin_cases j
      exacts [I 0 (by omega), I 1 (by omega), I 2 (by omega), I 3 (by omega), I 4 (by omega), I 5 (by omega), I 6 (by omega),
        I 7 (by omega), I 8 (by omega), I 9 (by omega), I 10 (by omega), P 0 _ (edge_pl hD) d.2.2.2.2.1, I 11 (by omega),
        I 12 (by omega), P 1 _ (edge_pl hF) f.2.2.2.2.1, I 13 (by omega), I 14 (by omega), P 2 _ (edge_pl hG) g.2.2.2.2.1]
    have pte : ∀ x < 15, Srch.pt Srch.cubicP.n R x = norm2 (R x) := fun x hx => ite_eq_left hx
    have cn : ∀ w x, x < 15 → ∀ i, cubicVec (if w = 0 then Srch.cname0 x else Srch.cname1 x) i ≠ 0 := by
      have : ∀ w < 2, ∀ x < 15, ∀ i, CubicSystem.coef (if w = 0 then Srch.cname0 x else Srch.cname1 x) i ≠ 0 := by
        decide +kernel
      intro w x hx i e
      by_cases hw : w = 0
      · exact this w (by omega) x hx i (cubic_zero.1 e)
      · rw [ite_eq_right hw] at e
        exact this 1 (by omega) x hx i (cubic_zero.1 e)
    have hg : g = Srch.cubicP.G.getD 0 [] ∨ g = Srch.cubicP.G.getD 1 [] := by
      simpa [Srch.cubicP] using hg
    rcases hg with rfl | rfl
    · have co := Srch.cubic_coords0 hn ho hE p4 p0
      refine ⟨1, fin 1 Srch.cname0 (fun x hx => ?_) (cubic_plane 0)⟩
      exact ray_of_ratio (ne x hx) (by simpa [move] using cn 0 x hx 0) ((pte x hx).symm.trans (by
        rw [co x hx]; simp [move, cubicVec]))
    · have co := Srch.cubic_coords1 hn ho hE p5 p1
      refine ⟨Equiv.swap 1 2, fin (Equiv.swap 1 2) Srch.cname1 (fun x hx => ?_) (cubic_plane 1)⟩
      have e0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
      exact ray_of_ratio (ne x hx) (by simpa [move, e0] using cn 1 x hx 0) ((pte x hx).symm.trans (by
        rw [co x hx]; simp [move, cubicVec, e0]))
  · intro A B C D F G hA hB hC hD hF hG hs
    have H := peres_has hA hB hC hD hF hG
    obtain ⟨g, hg, hE⟩ := Srch.goal_of_none Srch.peres.none H hs
    set R := list12 A B C D F G with hR
    have hn := fun k => (H.fact k).1
    have ho := fun k => (H.fact k).2
    have ne : ∀ x < 12, ∀ i, R x i ≠ 0 := fun x hx => by obtain ⟨q, -, h⟩ := H.octs x hx; exact h.ne
    have hg : g = Srch.peresP.G.getD 0 [] := by simpa [Srch.peresP] using hg
    subst hg
    have co := Srch.peres_coords hn ho hE (H.perp 0 (x := 0) (y := 1) (by decide) (by decide) (by decide))
    have pn : ∀ x < 12, ∀ i, Peres.z (Srch.pname x) i ≠ (0, 0) := by decide +kernel
    have h : ∀ x < 12, ∃ s : ℝ, s ≠ 0 ∧ R x = s • peresVec (Srch.pname x) := fun x hx =>
      ray_of_ratio (ne x hx) (fun e => pn x hx 0 (peres_zero.1 e))
        ((show Srch.pt Srch.peresP.n R x = norm2 (R x) from ite_eq_left hx).symm.trans (co x hx))
    have I : ∀ x < 12, IsRayOf peresVec (R x) := fun x hx => ⟨_, h x hx⟩
    have P : ∀ (i : Fin 3) (u : Vec) (x : ℕ), x < 12 → Pl i u → dot u (R x) = 0 → IsRayOf peresVec u := by
      intro i u x hx hu h0
      obtain ⟨s, hs, e⟩ := h x hx
      obtain ⟨g, h1, h2, h3⟩ := peres_contact _ (pn x hx) i
      exact rayOf_plane hu h0 hs e (ne x hx) ⟨peres_zero.2 h2, fun l hl e => h3 l hl (peres_zero.1 e)⟩ (peres_dot.2 h1)
    have a := word_dot hA.1; have b := word_dot hB.1; have c := word_dot hC.1
    have d := word_dot hD.1; have f := word_dot hF.1; have g := word_dot hG.1
    intro k j
    fin_cases k <;> fin_cases j
    exacts [I 0 (by omega), I 1 (by omega), P 0 _ 0 (by omega) (edge_pl hA) a.2.2.2.2.1,
      I 2 (by omega), I 3 (by omega), P 0 _ 2 (by omega) (edge_pl hB) b.2.2.2.2.1,
      I 4 (by omega), I 5 (by omega), P 1 _ 4 (by omega) (edge_pl hC) c.2.2.2.2.1,
      I 6 (by omega), I 7 (by omega), P 1 _ 6 (by omega) (edge_pl hD) d.2.2.2.2.1,
      I 8 (by omega), I 9 (by omega), P 2 _ 8 (by omega) (edge_pl hF) f.2.2.2.2.1,
      I 10 (by omega), I 11 (by omega), P 2 _ 10 (by omega) (edge_pl hG) g.2.2.2.2.1]

end EssentialBases
