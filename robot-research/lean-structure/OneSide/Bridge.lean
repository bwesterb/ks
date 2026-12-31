import OneSide.Lists

/-! # From the checks to the boards -/

open TriangleRules BowTies OneCut FifteenActive SeventeenActive

namespace OneSide.Machine

/-- A graph has a point with at most one neighbour, or passes the check. -/
inductive Item where
  | low (x : ℕ)
  | full (K : Cert)

def okItem (P : Par) (n A : ℕ) : Item → Bool
  | .low x => and (Nat.blt x n) (one (row A x))
  | .full K => okG P A K

/-- The graphs `k`, `k + 1`, ... of the list `D` pass. -/
def okItems (P : Par) (D n : ℕ) : ℕ → List Item → Bool
  | _, [] => true
  | k, a :: as => and (okItem P n (entry D k) a) (okItems P D n (Nat.succ k) as)

theorem okItems_spec {P : Par} {D n : ℕ} : ∀ {as : List Item} {k0 : ℕ}, okItems P D n k0 as = true →
    ∀ k, k0 ≤ k → k < k0 + as.length → ∃ a, okItem P n (entry D k) a = true
  | [], _, _, k, h1, h2 => by simp at h2; omega
  | a :: as, k0, h, k, h1, h2 => by
    rw [okItems, Bool.and_eq_true] at h
    by_cases e : k = k0
    · exact ⟨a, e ▸ h.1⟩
    · refine okItems_spec (k0 := k0 + 1) h.2 k (by omega) ?_
      simp only [List.length_cons] at h2; omega

/-- The parameters belong to the configuration. -/
structure Fits (P : Par) (c : Cfg) : Prop where
  k6 : c.k ≤ 6
  geo : P.geo = c.geo
  ini : ∀ x < 10, ∀ h ≤ c.k, tb P.init (7 * x + h) = true
  k1 : ∀ x < 10, tb P.init (7 * x + 1) = true
  mt6 : ∀ h ≤ 6, digit P.mt h ≤ 6
  mate : ∀ h ≤ 6, digit P.mt h ≠ 0 → (h, digit P.mt h) ∈ c.mates ∨ (digit P.mt h, h) ∈ c.mates
  labs : ∀ h ≤ c.k, h ≠ 0 → h ∈ P.labs
  labs0 : ∀ h ∈ P.labs, h ≠ 0
  fam : ∀ S ∈ P.fam, S.1 ∈ c.fam ∧ (∀ h ≤ c.k, h ≠ 0 → h ∈ S.1 ∨ h ∈ S.2) ∧ (∀ h ∈ S.1, h ≠ 0) ∧ ∀ h ∈ S.2, h ≠ 0
  ne : ∃ S, S ∈ c.fam

/-- **A full board that is not good gives a labelling of the graph in the list.** -/
theorem lab_of {W : Type} [Fintype W] {G : SimpleGraph W} {l : W → ℕ} {c : Cfg} {P : Par} (hP : Fits P c) (hb : IsBoard G l c)
    (hf : Full G l) (hg : ¬Good G l c) {n A : ℕ} (hn : n ≤ 10) (hW : Fintype.card W = n) (hA : ShapeN n A) (h : Listed n A G) :
    ∃ l', Lab A P l' := by
  classical
  obtain ⟨t, t1, t2⟩ := h
  have tinj : ∀ i < n, ∀ j < n, t i = t j → i = j := by
    have hsur : Function.Surjective fun i : Fin n => t i := fun w => by
      obtain ⟨i, hi, e⟩ := t1 w; exact ⟨⟨i, hi⟩, e⟩
    have hb := (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsur, by rw [Fintype.card_fin, hW]⟩
    intro i hi j hj e
    exact congrArg Fin.val (hb.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e)
  let l' : ℕ → ℕ := fun i => if i < n then l (t i) else 1
  have ll : ∀ {i}, i < n → l' i = l (t i) := fun h => by simp only [l', ite_eq_left h]
  have ad : ∀ {i j}, Ad A i j ↔ i < n ∧ j < n ∧ G.Adj (t i) (t j) := by
    intro i j
    constructor
    · intro a
      obtain ⟨i', hi, j', hj, e⟩ := hA _ a.2.2
      have := a.2.1
      have e1 : i = i' := by omega
      have e2 : j = j' := by omega
      subst e1; subst e2
      exact ⟨hi, hj, (t2 i hi j hj).2 a.2.2⟩
    · rintro ⟨hi, hj, a⟩; exact ⟨by omega, by omega, (t2 i hi j hj).1 a⟩
  have up : ∀ w, ∃ i, i < n ∧ t i = w := fun w => by obtain ⟨i, hi, e⟩ := t1 w; exact ⟨i, hi, e⟩
  have lt : ∀ {i}, l' i ≠ 1 → i < n := fun {i} h => by
    by_contra k; exact h (by simp only [l', ite_eq_right k])
  refine ⟨l', ⟨hA.shape hn, fun i j a => ?_, fun x _ => ?_, fun x hx => ?_, hP.mt6, fun x y d xy hx hy e e0 a a' => ?_,
    fun x y a hd => ?_, fun x _ h0 => ?_, fun x hx => ?_, fun S hS I hI hI' => ?_,
    ⟨fun S hS => ⟨(hP.fam S hS).2.2.1, (hP.fam S hS).2.2.2⟩, hP.labs0⟩, fun hg' => ?_, fun hg' => ?_, fun hg' => ?_⟩⟩
  · have := ad.1 a; exact ad.2 ⟨this.2.1, this.1, G.adj_symm this.2.2⟩
  · by_cases k : x < n
    · rw [ll k]; exact (hb.le _).trans hP.k6
    · simp only [l', ite_eq_right k]; norm_num
  · by_cases k : x < n
    · rw [ll k]; exact hP.ini x hx _ (hb.le _)
    · simp only [l', ite_eq_right k]; exact hP.k1 x hx
  · have h1 := ad.1 a
    have h2 := ad.1 a'
    rw [ll h1.1, ll h2.1] at e
    rw [ll h1.1] at e0
    exact hb.same _ _ _ (fun k => xy (tinj x h1.1 y h2.1 k)) e e0 h1.2.2 h2.2.2
  · have h1 := ad.1 a
    rw [ll h1.1] at hd ⊢
    rw [ll h1.2.1]
    intro e
    refine hb.mate _ _ h1.2.2 ?_
    rw [e]
    exact hP.mate _ ((hb.le _).trans hP.k6) hd
  · have hx := lt (i := x) (by rw [h0]; norm_num)
    rw [ll hx] at h0
    obtain ⟨b, d, e, n1, n2, n3, a1, a2, a3⟩ := (hf.deg (t x)).2 h0
    obtain ⟨b, hb', rfl⟩ := up b
    obtain ⟨d, hd', rfl⟩ := up d
    obtain ⟨e, he', rfl⟩ := up e
    exact ⟨b, d, e, fun k => n1 (by rw [k]), fun k => n2 (by rw [k]), fun k => n3 (by rw [k]), ad.2 ⟨hx, hb', a1⟩,
      ad.2 ⟨hx, hd', a2⟩, ad.2 ⟨hx, he', a3⟩⟩
  · obtain ⟨y, hy⟩ := hx
    have hx := (ad.1 hy).1
    rcases hf.cov (t x) with ⟨b, d, a1, a2, a3⟩ | ⟨b, a, e, h0⟩
    · obtain ⟨b, hb', rfl⟩ := up b
      obtain ⟨d, hd', rfl⟩ := up d
      exact Or.inl ⟨b, d, ad.2 ⟨hx, hb', a1⟩, ad.2 ⟨hb', hd', a2⟩, ad.2 ⟨hx, hd', a3⟩⟩
    · obtain ⟨b, hb', rfl⟩ := up b
      exact Or.inr ⟨b, ad.2 ⟨hx, hb', a⟩, by rw [ll hx, ll hb', e], by rw [ll hx]; exact hP.labs _ (hb.le _) h0⟩
  · obtain ⟨s1, s2, s3, s4⟩ := hP.fam S hS
    by_contra hn'
    push Not at hn'
    obtain ⟨n1, n2⟩ := hn'
    refine hg ⟨S.1, s1, {w | ∃ i < n, t i = w ∧ I i}, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨i, hi, rfl, Ii⟩ _ ⟨j, hj, rfl, Ij⟩ a
      exact hI i j Ii Ij (ad.2 ⟨hi, hj, a⟩)
    · rintro _ ⟨i, hi, rfl, Ii⟩ _ h
      exact n1 i (by omega) Ii (by rw [ll hi]; exact h)
    · intro a b d h1 h2 h3
      obtain ⟨a, ha, rfl⟩ := up a
      obtain ⟨b, hb', rfl⟩ := up b
      obtain ⟨d, hd, rfl⟩ := up d
      rcases hI' a b d (ad.2 ⟨ha, hb', h1⟩) (ad.2 ⟨hb', hd, h2⟩) (ad.2 ⟨ha, hd, h3⟩) with h | h | h
      exacts [Or.inl ⟨a, ha, rfl, h⟩, Or.inr (Or.inl ⟨b, hb', rfl, h⟩), Or.inr (Or.inr ⟨d, hd, rfl, h⟩)]
    · rintro a b ⟨h1, h2, h3⟩ hS'
      obtain ⟨a, ha, rfl⟩ := up a
      obtain ⟨b, hb', rfl⟩ := up b
      by_contra hn'
      push Not at hn'
      exact hn'.2 ⟨b, hb', rfl, n2 a b (ad.2 ⟨ha, hb', h1⟩) (by rw [ll ha, ll hb', h2])
        (by rw [ll ha]; exact (s2 _ (hb.le _) h3).resolve_left hS') (fun k => hn'.1 ⟨a, ha, rfl, k⟩)⟩
  · obtain ⟨g1, -, -, -⟩ := hb.geo (hP.geo ▸ hg')
    rintro ⟨a, b, d, e, f, g, h1, h2, h3, h4, h5, h6, l1, l2, l3, l4, l5, l6⟩
    have h1 := ad.1 h1; have h2 := ad.1 h2; have h3 := ad.1 h3; have h4 := ad.1 h4; have h5 := ad.1 h5; have h6 := ad.1 h6
    exact g1 ⟨⟨_, _, _, h1.2.2, h2.2.2, h3.2.2, ll h1.1 ▸ l1, ll h2.1 ▸ l2, ll h2.2.1 ▸ l3⟩,
      ⟨_, _, _, h4.2.2, h5.2.2, h6.2.2, ll h4.1 ▸ l4, ll h5.1 ▸ l5, ll h5.2.1 ▸ l6⟩⟩
  · obtain ⟨-, g2, -, -⟩ := hb.geo (hP.geo ▸ hg')
    rintro ⟨a, a', b, b', d, d', h1, h2, h3, h4, h5, h6, l1, l2, l3, n1, n2, n3, z1, z2, z3⟩
    have h1 := ad.1 h1; have h2 := ad.1 h2; have h3 := ad.1 h3; have h4 := ad.1 h4; have h5 := ad.1 h5; have h6 := ad.1 h6
    rw [ll h1.1] at l1 z1; rw [ll h1.2.1] at l1; rw [ll h2.1] at l2 z2; rw [ll h2.2.1] at l2
    rw [ll h3.1] at l3 z3; rw [ll h3.2.1] at l3
    exact g2 ⟨_, _, _, _, _, _, ⟨h1.2.2, l1, z1⟩, ⟨h2.2.2, l2, z2⟩, ⟨h3.2.2, l3, z3⟩,
      fun k => n1 (tinj _ h2.1 _ h1.1 k), fun k => n2 (tinj _ h3.1 _ h2.1 k), fun k => n3 (tinj _ h1.1 _ h3.1 k),
      h4.2.2, h5.2.2, h6.2.2⟩
  · obtain ⟨-, -, g3, g4⟩ := hb.geo (hP.geo ▸ hg')
    rintro i j hij ⟨p0, p1, p2, p3, p4, p6, p7, p8, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, l0, l4, l2, l6, l1, l7, l3, l8, n0⟩
    have h1 := ad.1 h1; have h2 := ad.1 h2; have h3 := ad.1 h3; have h4 := ad.1 h4; have h5 := ad.1 h5; have h6 := ad.1 h6
    have h7 := ad.1 h7; have h8 := ad.1 h8; have h9 := ad.1 h9; have h10 := ad.1 h10
    have key : Last G l i j := ⟨_, _, _, _, _, _, _, _, h1.2.2, h2.2.2, h3.2.2, h4.2.2, h5.2.2, h6.2.2, h7.2.2, h8.2.2,
      h9.2.2, h10.2.2, ll h1.1 ▸ l0, ll h4.2.1 ▸ l4, ll h8.1 ▸ l2, ll h8.2.1 ▸ l6, ll h4.1 ▸ l1, ll h2.2.1 ▸ l7,
      ll h1.2.1 ▸ l3, ll h5.2.1 ▸ l8, fun k => n0 (tinj _ h1.1 _ h4.2.1 k)⟩
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [g3 key, g4 key]

/-- The lists of the square-free graphs with `n` points: all, or those with all degrees at least `d ≤ 2`. -/
structure HasList (n : ℕ) (D c : ℕ) : Prop where
  shapes : okShapes D n c = true
  complete : ∃ d ≤ 2, Complete D c n d

/-- **From the checks to the boards.** -/
theorem fullBoards_of {c : Cfg} {P : Par} (hP : Fits P c) {N : ℕ} (hN : N ≤ 10) {D C : ℕ → ℕ}
    (hD : ∀ n, 1 ≤ n → n ≤ N → HasList n (D n) (C n))
    (h : ∀ n, 1 ≤ n → n ≤ N → ∀ k < C n, ∃ a, okItem P n (entry (D n) k) a = true) : FullBoards c N := by
  classical
  intro W _ G l hW hb hf
  by_contra hg
  by_cases h0 : Fintype.card W = 0
  · have := Fintype.card_eq_zero_iff.1 h0
    obtain ⟨S, hS⟩ := hP.ne
    exact hg ⟨S, hS, ∅, ⟨fun a => this.elim a, fun a => this.elim a, fun a => this.elim a, fun a => this.elim a⟩⟩
  obtain ⟨sh, d, hd, hc⟩ := hD _ (by omega) hW
  obtain ⟨k, hk, hl⟩ := hc W G rfl hb.sq fun x => by
    obtain ⟨⟨b, e, be, h1, h2⟩, -⟩ := hf.deg x
    have : ({b, e} : Set W) ⊆ {y | G.Adj x y} := by rintro w (rfl | rfl) <;> assumption
    have := Set.ncard_le_ncard this (Set.toFinite _)
    rw [Set.ncard_pair be] at this
    omega
  have hA := okShape_spec (below_spec sh k hk)
  obtain ⟨a, ha⟩ := h _ (by omega) hW k hk
  cases a with
  | low x =>
    rw [okItem, Bool.and_eq_true, blt_iff] at ha
    obtain ⟨t, t1, t2⟩ := hl
    have hx : x < 10 := by omega
    obtain ⟨⟨b, e, be, h1, h2⟩, -⟩ := hf.deg (t x)
    obtain ⟨b, hb', rfl⟩ := t1 b
    obtain ⟨e, he, rfl⟩ := t1 e
    have hs := hA.shape (by omega)
    have r1 := (row_bit hs hx).2 (⟨hx, by omega, (t2 x ha.1 b hb').1 h1⟩ : Ad _ x b)
    have r2 := (row_bit hs hx).2 (⟨hx, by omega, (t2 x ha.1 e he).1 h2⟩ : Ad _ x e)
    have := one_spec ha.2 r1 r2
    exact be (by rw [show b = e by omega])
  | full K =>
    obtain ⟨l', hl'⟩ := lab_of hP hb hf hg (by omega) rfl hA hl
    exact okG_sound ha hl'

end OneSide.Machine
