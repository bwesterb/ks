import AtMost37.Rows

/-!
# Row B

Every bow-tie sends one right angle from its centre to a wing of the next one; one loose ray `u` has four extra
neighbours.  Five wings must each meet the loose bases `g`, `g'` in one of four pairs of rays.
-/

namespace AtMost37

open Classical TriangleRules
open EndPrices
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {e : P ≃ V}

/-- The other wing in the same base. -/
def mate : P → P
  | .w i h a => .w i h (a + 1)
  | v => v

/-- The bow-tie of a ray (0 for loose rays). -/
def tie : P → Fin 4
  | .w i _ _ => i
  | .c i => i
  | .l _ _ => 0

theorem mate_facts : ∀ v ∈ Ws, mate v ∈ Ws ∧ Same v (mate v) ∧ mate (mate v) = v ∧ tie (mate v) = tie v ∧
    v ∈ Wi (tie v) ∧ Same (.c (tie v)) v := by decide +kernel
theorem tie_of : ∀ i, ∀ v ∈ Wi i, tie v = i := by decide +kernel
theorem lo_disj : ∀ i j, i ≠ j → ∀ v ∈ Lo i, v ∉ Lo j := by decide +kernel
theorem lo_card : ∀ i, (Lo i).card = 3 := by decide +kernel
theorem lo_Ls : ∀ i, Lo i ⊆ Ls := by decide +kernel
theorem lo_ex : ∀ v ∈ Ls, ∃ f, v ∈ Lo f := by decide +kernel
theorem c_not : ∀ i, P.c i ∉ Ws := by decide +kernel
theorem l_not : ∀ v ∈ Ls, v ∉ Ws := by decide +kernel
theorem others : ∀ f : Fin 3, ∃ g g', f ≠ g ∧ f ≠ g' ∧ g ≠ g' ∧ ∀ x : Fin 3, x = f ∨ x = g ∨ x = g' := by decide +kernel

theorem sum3 {f g g' : Fin 3} (h1 : f ≠ g) (h2 : f ≠ g') (h3 : g ≠ g') (h4 : ∀ x : Fin 3, x = f ∨ x = g ∨ x = g')
    (F : Fin 3 → ℕ) : ∑ x, F x = F f + (F g + F g') := by
  have : (Finset.univ : Finset (Fin 3)) = {f, g, g'} := by ext x; simpa using h4 x
  rw [this, Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]), Finset.sum_singleton]

theorem uniq_of_d {v a b : P} {S : Finset P} (hd : d G e v S ≤ 1) (ha : a ∈ S) (hb : b ∈ S) (ra : R G e v a)
    (rb : R G e v b) : a = b := by
  by_contra hab
  have := Finset.sum_le_sum_of_subset (f := fun x => n G e v x) (show ({a, b} : Finset P) ⊆ S by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
  rw [Finset.sum_pair hab] at this
  simp only [n_one ra, n_one rb] at this
  change 1 + 1 ≤ d G e v S at this
  omega

theorem d_zero {v : P} {S : Finset P} (h0 : ∀ u ∈ S, ¬R G e v u) : d G e v S = 0 :=
  Finset.sum_eq_zero fun u hu => n_zero (h0 u hu)

attribute [local irreducible] m q k d n D XX cnt Ws Cs Ls Wi Lo

section
variable (h : Layout G e)
include h

/-- A base of a bow-tie whose centre has no neighbour in loose bases meets every loose base. -/
theorem half_law (hC : Common G e) (h0 : D G e Cs Ls = 0) {v : P} (hv : v ∈ Ws) (j : Fin 3) :
    d G e v (Lo j) + d G e (mate v) (Lo j) = 1 := by
  have key : ∀ v ∈ Ws, ∃ i g a, v = .w i g a := by decide +kernel
  obtain ⟨i, g, a, rfl⟩ := key v hv
  have a1 := tight_tie h hC i j
  have a2 := D_half_lo h i 0 j
  have a3 := D_half_lo h i 1 j
  have a4 : d G e (.c i) (Lo j) = 0 := by
    rw [← sum_d, sum_Cs] at h0
    have := Finset.sum_eq_zero_iff.1 h0 i (Finset.mem_univ _)
    rw [d_Ls] at this
    exact Finset.sum_eq_zero_iff.1 this j (Finset.mem_univ _)
  rw [D_Wi] at a1
  have a5 : ∀ g, D G e (Hf i g) (Lo j) = d G e (.w i g 0) (Lo j) + d G e (.w i g 1) (Lo j) := fun g => by
    rw [← sum_d, sum_Hf]
  have a6 : D G e (Hf i g) (Lo j) = 1 := by fin_cases g <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  rw [a5] at a6
  fin_cases a
  · exact a6
  · rw [add_comm]; exact a6

theorem rowB (hC : Common G e) (h0 : D G e Cs Ls = 0) (hX : XX G e = 2)
    (hu : ∃ u ∈ Ls, m G e u = 4 ∧ q G e u = 0) : False := by
  obtain ⟨u, huL, um, uq⟩ := hu
  obtain ⟨s, s1, s2, sR⟩ := pairing h hC
  have half := fun {v : P} (hv : v ∈ Ws) (j : Fin 3) => half_law h hC h0 hv j
  have uk : k G e u = 4 := by rw [kL h huL]; omega
  -- the loose ray `u` and the low wings
  have low_of : ∀ v ∈ Ws, k G e v ≤ 3 → v ∈ lowW G e := fun v hv hk => by
    unfold lowW; exact Finset.mem_filter.2 ⟨hv, hk⟩
  have low_W : ∀ v ∈ lowW G e, v ∈ Ws ∧ m G e v = 2 ∧ q G e v = 0 := fun v hv => (low_iff h hC).1 hv
  have ulow : d G e u (lowW G e) = d G e u Ws := by
    have : ∀ v ∈ Ws, v ∉ lowW G e → n G e u v = 0 := fun v hv hn => n_zero fun r => hn (low_of v hv (by
      have := r.k_le h; omega))
    have sub : lowW G e ⊆ Ws := fun v hv => (low_W v hv).1
    unfold d
    exact Finset.sum_subset sub this
  have uL2 := d_Ls_le h huL
  have um' := m_eq (G := G) (e := e) u
  have Xsum : ∑ x ∈ Ls, d G e x (lowW G e) = 2 := by rw [sum_d, D_symm]; unfold XX at hX; exact hX
  have ule : d G e u (lowW G e) ≤ 2 := by
    rw [← Xsum]
    exact Finset.single_le_sum (f := fun x => d G e x (lowW G e)) (fun _ _ => Nat.zero_le _) huL
  have u2 : d G e u Ls = 2 := by omega
  have uW : d G e u (lowW G e) = 2 := by omega
  have only_u : ∀ v ∈ lowW G e, ∀ x ∈ Ls, R G e v x → x = u := by
    intro v hv x hx r
    by_contra hxu
    have a1 := Finset.sum_le_sum_of_subset (f := fun x => d G e x (lowW G e)) (show ({x, u} : Finset P) ⊆ Ls by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl <;> assumption)
    rw [Finset.sum_pair hxu, Xsum, uW] at a1
    have a2 := n_le_d (G := G) (e := e) (v := x) hv
    rw [n_one r.symm] at a2
    omega
  have lowL : ∀ v ∈ lowW G e, d G e v Ls ≤ 1 := fun v hv => d_le_one fun a ha b hb ra rb =>
    (only_u v hv a ha ra).trans (only_u v hv b hb rb).symm
  -- types
  have big : ∀ v ∈ Ws, q G e v = 0 → v ∉ lowW G e → m G e v = 3 ∧ k G e v = 4 := by
    intro v hv hq hl
    have a1 := hC.wing v hv
    have a2 : ¬(m G e v = 2 ∧ q G e v = 0) := fun y => hl ((low_iff h hC).2 ⟨hv, y⟩)
    have a3 := kW h hv
    omega
  have eqv := ww_exact h hC.exact2
  -- the arrows
  have cL : ∀ i, d G e (.c i) Ls = 0 := fun i => by
    rw [← sum_d, sum_Cs] at h0
    exact Finset.sum_eq_zero_iff.1 h0 i (Finset.mem_univ _)
  have cW : ∀ i, d G e (.c i) Ws = 1 := fun i => by have := (hC.centre i).2; rw [cL] at this; exact this
  have hN : ∀ i, ∃ v ∈ Ws, R G e (.c i) v := fun i => d_pos (by rw [cW]; exact one_pos)
  choose N NW NR using hN
  have Nu : ∀ i, ∀ v ∈ Ws, R G e (.c i) v → v = N i := fun i v hv r => uniq_of_d (cW i).le hv (NW i) r (NR i)
  obtain ⟨t, ht⟩ : ∃ t : Fin 4 → Fin 4, ∀ i, tie (N i) = t i := ⟨_, fun _ => rfl⟩
  have Nt : ∀ i, N i ∈ Wi (t i) := fun i => by rw [← ht]; exact (mate_facts _ (NW i)).2.2.2.2.1
  have t1 : ∀ i, t i ≠ i := fun i x => by
    have a1 := (own_c h i).2
    have a2 := n_le_d (G := G) (e := e) (v := .c i) (x ▸ Nt i)
    rw [n_one (NR i)] at a2; omega
  have t2 : ∀ i, t i ≠ s i := fun i x => by
    have a1 := (tie_tie h (s1 i).symm).1
    have a2 := n_le_d (G := G) (e := e) (v := .c i) (x ▸ Nt i)
    rw [n_one (NR i)] at a2; rw [n_one (sR i)] at a1; omega
  have tt : ∀ i, t (t i) = s i := fun i => by
    have a0 : t (t i) ≠ i := fun x => by
      have a1 := (tie_tie h (t1 i).symm).2
      have a2 := n_le_d (G := G) (e := e) (v := .c i) (Nt i)
      have a3 := n_le_d (G := G) (e := e) (v := .c (t i)) (x ▸ Nt (t i))
      rw [n_one (NR _)] at a2 a3; omega
    rcases split4 s s1 s2 i (t i) (t1 i) (t2 i) (t (t i)) with x | x | x | x
    · exact absurd x a0
    · exact x
    · exact absurd x (t1 _)
    · exact absurd x (t2 _)
  have tinj : ∀ i j, t i = t j → i = j := fun i j x => by
    have : s i = s j := by rw [← tt, ← tt, x]
    rw [← s2 i, this, s2]
  -- `N i` has its other extra neighbour in a loose base
  have Nq : ∀ i, q G e (N i) = 1 ∧ d G e (N i) Ws + d G e (N i) Ls = 1 := fun i => by
    have a1 : 1 ≤ q G e (N i) := by
      rw [q_eq]
      have := n_le_d (G := G) (e := e) (v := N i) (show P.c i ∈ Cs from mem_Cs.2 rfl)
      rwa [n_one (NR i).symm] at this
    have a2 := hC.wing _ (NW i)
    have a3 := m_eq (G := G) (e := e) (N i)
    omega
  have NWs : ∀ i, d G e (N i) Ws = 0 := fun i => d_zero fun x hx r => by
    have hx' := (mate_facts x hx).2.2.2.2
    rcases split4 s s1 s2 i (t i) (t1 i) (t2 i) (tie x) with y | y | y | y <;> rw [y] at hx'
    · have := ray_unique h (i := i) (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hx'.1) (NR i).symm r
      exact c_not i (this ▸ hx)
    · exact sq h (a := N i) (b := .c (s i)) (c := .c i) (d := x) (fun z => c_not (s i) (z ▸ NW i))
        (fun z => c_not i (z ▸ hx)) (NR i).symm.adj r.adj (sR i).symm.adj (h.same _ _ hx'.2)
    · have a1 := (own_tie h (Finset.mem_insert_of_mem (Nt i))).2
      have a2 := n_le_d (G := G) (e := e) (v := N i) hx'.1
      rw [n_one r] at a2; omega
    · have a1 := (no_tie h (sR (t i)) (Nt i)).2
      have a2 := n_le_d (G := G) (e := e) (v := N i) hx'.1
      rw [n_one r] at a2; omega
  -- its mate
  have MW : ∀ i, mate (N i) ∈ Ws := fun i => (mate_facts _ (NW i)).1
  have MN : ∀ i, mate (N i) ≠ N i := fun i x => same_ne (mate_facts _ (NW i)).2.1 x.symm
  have Mq : ∀ i, q G e (mate (N i)) = 0 := fun i => by
    rw [q_eq]
    refine d_zero fun x hx r => ?_
    obtain ⟨y, rfl⟩ : ∃ i, x = .c i := by
      have key : ∀ v ∈ Cs, ∃ i, v = .c i := by decide +kernel
      exact key x hx
    have a1 := Nu y _ (MW i) r.symm
    have a2 : t i = t y := by rw [← ht, ← ht, ← a1, (mate_facts _ (NW i)).2.2.2.1]
    rw [← tinj _ _ a2] at a1
    exact MN i a1
  have Ls3 : ∀ v ∈ Ws, d G e v Ls + d G e (mate v) Ls = 3 := fun v hv => by
    rw [d_Ls, d_Ls, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => half hv j]; rfl
  have ML : ∀ i, d G e (mate (N i)) Ls = 2 := fun i => by
    have a1 := Ls3 _ (NW i)
    have a2 := (Nq i).2
    rw [NWs] at a2
    omega
  have Mlow : ∀ i, mate (N i) ∉ lowW G e := fun i x => by have := lowL _ x; rw [ML] at this; omega
  have M3 : ∀ i, m G e (mate (N i)) = 3 ∧ k G e (mate (N i)) = 4 := fun i => big _ (MW i) (Mq i) (Mlow i)
  -- the low wing next to it
  have hA : ∀ y, ∃ a ∈ lowW G e, tie a = y ∧ R G e (mate (N (s y))) a := by
    intro y
    obtain ⟨i, hi⟩ : ∃ i, i = s y := ⟨_, rfl⟩
    rw [← hi]
    have yi : y = s i := by rw [hi, s2]
    have a1 := m_eq (G := G) (e := e) (mate (N i))
    rw [(M3 i).1, Mq, ML] at a1
    obtain ⟨a, haW, r⟩ := d_pos (G := G) (e := e) (v := mate (N i)) (S := Ws) (by omega)
    refine ⟨a, ?_, ?_, r⟩
    · by_contra hl
      have := eqv _ (MW i) a haW
      rw [if_neg (Mlow i), if_neg hl, n_one r] at this
      omega
    · have hx' := (mate_facts a haW).2.2.2.2
      have Mt : mate (N i) ∈ Wi (t i) := by
        have := (mate_facts _ (MW i)).2.2.2.2.1
        rwa [(mate_facts _ (NW i)).2.2.2.1, ht] at this
      rcases split4 s s1 s2 i (t i) (t1 i) (t2 i) (tie a) with z | z | z | z
      · rw [z] at hx'
        exact absurd (edge_unique h (NR i).symm r (Or.inr (mate_facts _ (NW i)).2.1) (Or.inr hx'.2)).1.symm (MN i)
      · rw [z, yi]
      · rw [z] at hx'
        have a1 := (own_tie h (Finset.mem_insert_of_mem Mt)).2
        have a2 := n_le_d (G := G) (e := e) (v := mate (N i)) hx'.1
        rw [n_one r] at a2; omega
      · rw [z] at hx'
        have a1 := (no_tie h (sR (t i)) Mt).2
        have a2 := n_le_d (G := G) (e := e) (v := mate (N i)) hx'.1
        rw [n_one r] at a2; omega
  choose A Alow At AR using hA
  have Ainj : Function.Injective A := fun x y hxy => by rw [← At x, hxy, At]
  have Aall : ∀ v ∈ lowW G e, ∃ y, v = A y := by
    have : Finset.univ.image A = lowW G e := by
      refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hv; exact Alow y
      · rw [hC.four, Finset.card_image_of_injective _ Ainj]; simp
    intro v hv
    rw [← this] at hv
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨y, rfl⟩
  have AW := fun y => (low_W _ (Alow y)).1
  -- the mates of the low wings
  have Hf := fun y => mate_facts _ (AW y)
  have Hlow : ∀ y, mate (A y) ∉ lowW G e := fun y x => by
    obtain ⟨z, hz⟩ := Aall _ x
    have : y = z := by rw [← At y, ← At z, ← hz, (Hf y).2.2.2.1]
    exact same_ne (Hf y).2.1 (by rw [hz, this])
  have Hq : ∀ y, q G e (mate (A y)) = 0 := fun y => by
    rw [q_eq]
    refine d_zero fun x hx r => ?_
    obtain ⟨i, rfl⟩ : ∃ i, x = .c i := by
      have key : ∀ v ∈ Cs, ∃ i, v = .c i := by decide +kernel
      exact key x hx
    have a1 := Nu i _ (Hf y).1 r.symm
    apply Mlow i
    rw [← a1, (Hf y).2.2.1]
    exact Alow y
  have Hk := fun y => (big _ (Hf y).1 (Hq y) (Hlow y)).2
  -- the loose bases
  obtain ⟨f, uf⟩ := lo_ex u huL
  obtain ⟨g, g', fg, fg', gg, hall⟩ := others f
  have split := fun v => (d_Ls (G := G) (e := e) v).trans (sum3 fg fg' gg hall _)
  have us := split u
  rw [u2, own_lo h uf] at us
  have ug := d_lo h u g
  have ug' := d_lo h u g'
  obtain ⟨b, hb, rb⟩ := d_pos (G := G) (e := e) (v := u) (S := Lo g) (by omega)
  obtain ⟨c, hc, rc⟩ := d_pos (G := G) (e := e) (v := u) (S := Lo g') (by omega)
  let Good : P → Prop := fun v => ∃ p : P × P, p ∈ (Lo g).erase b ×ˢ (Lo g').erase c ∧ R G e v p.1 ∧ R G e v p.2
  have good : ∀ v ∈ Ws, d G e v (Lo g) = 1 → d G e v (Lo g') = 1 →
      (∃ z, G.Adj (e v) (e z) ∧ G.Adj (e u) (e z) ∧ z ∉ Lo g ∧ z ∉ Lo g') → Good v := by
    rintro v hv d1 d2 ⟨z, vz, uz, zg, zg'⟩
    have vu : v ≠ u := fun x => l_not u huL (x ▸ hv)
    obtain ⟨x, hx, rx⟩ := d_pos (G := G) (e := e) (v := v) (S := Lo g) (by omega)
    obtain ⟨x', hx', rx'⟩ := d_pos (G := G) (e := e) (v := v) (S := Lo g') (by omega)
    refine ⟨(x, x'), Finset.mem_product.2 ⟨Finset.mem_erase.2 ⟨?_, hx⟩, Finset.mem_erase.2 ⟨?_, hx'⟩⟩, rx, rx'⟩
    · rintro rfl
      exact sq h vu (fun y => zg (by rw [y]; exact hx)) vz rx.adj uz rb.adj
    · rintro rfl
      exact sq h vu (fun y => zg' (by rw [y]; exact hx')) vz rx'.adj uz rc.adj
  have wing_not : ∀ v ∈ Ws, ∀ j, v ∉ Lo j := fun v hv j x => l_not v (lo_Ls j x) hv
  have Hgood : ∀ y, Good (mate (A y)) := by
    intro y
    have none : ∀ j, (∀ x ∈ Lo j, x ≠ u) → d G e (mate (A y)) (Lo j) = 1 := fun j hj => by
      have a1 : d G e (A y) (Lo j) = 0 := d_zero fun x hx r => hj x hx (only_u _ (Alow y) x (lo_Ls j hx) r)
      have a2 := half (AW y) j
      omega
    have ng : ∀ x ∈ Lo g, x ≠ u := fun x hx z => lo_disj f g fg u uf (z ▸ hx)
    have ng' : ∀ x ∈ Lo g', x ≠ u := fun x hx z => lo_disj f g' fg' u uf (z ▸ hx)
    refine good _ (Hf y).1 (none g ng) (none g' ng') ?_
    by_cases r : R G e (A y) u
    · exact ⟨A y, h.same _ _ (same_symm (Hf y).2.1), r.symm.adj, wing_not _ (AW y) g, wing_not _ (AW y) g'⟩
    · have a1 : d G e (A y) (Lo f) = 0 := d_zero fun x hx r' =>
        r (only_u _ (Alow y) x (lo_Ls f hx) r' ▸ r')
      have a2 := half (AW y) f
      obtain ⟨z, hz, rz⟩ := d_pos (G := G) (e := e) (v := mate (A y)) (S := Lo f) (by omega)
      have zu : z ≠ u := by
        rintro rfl
        have := rz.k_le h
        have := Hk y
        omega
      refine ⟨z, rz.adj, h.same _ _ ?_, lo_disj f g fg z hz, lo_disj f g' fg' z hz⟩
      exact (lo_same uf hz).resolve_left zu.symm
  -- the fifth wing
  obtain ⟨a, ha, ra⟩ := d_pos (G := G) (e := e) (v := u) (S := lowW G e) (by omega)
  obtain ⟨y, rfl⟩ := Aall a ha
  have Mgood : Good (mate (N (s y))) := by
    have Mu : mate (N (s y)) ≠ u := fun x => l_not u huL (x ▸ MW _)
    have a1 : d G e (mate (N (s y))) (Lo f) = 0 := d_zero fun x hx r => by
      by_cases xu : x = u
      · subst xu
        have := r.k_le h
        have := (M3 (s y)).2
        omega
      · exact sq h Mu (fun z => wing_not _ (AW y) f (by rw [z]; exact hx)) (AR y).adj r.adj ra.adj
          (h.same _ _ ((lo_same uf hx).resolve_left (Ne.symm xu)))
    have a2 := split (mate (N (s y)))
    rw [ML, a1] at a2
    have a3 := d_lo h (mate (N (s y))) g
    have a4 := d_lo h (mate (N (s y))) g'
    exact good _ (MW _) (by omega) (by omega) ⟨A y, (AR y).adj, ra.adj, wing_not _ (AW y) g, wing_not _ (AW y) g'⟩
  let S : Finset P := insert (mate (N (s y))) (Finset.univ.image fun y => mate (A y))
  have S5 : S.card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective]
    · simp
    · intro x z hxz
      apply Ainj
      rw [← (Hf x).2.2.1, ← (Hf z).2.2.1]
      exact congrArg mate hxz
    · intro x
      obtain ⟨z, -, hz⟩ := Finset.mem_image.1 x
      have a1 : A z = N (s y) := by
        rw [← (Hf z).2.2.1, ← (mate_facts _ (NW (s y))).2.2.1]; exact congrArg mate hz
      have a2 := (Nq (s y)).1
      rw [← a1, (low_W _ (Alow z)).2.2] at a2
      omega
  have Sgood : ∀ v ∈ S, Good v := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact Mgood
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hv; exact Hgood z
  choose! F hF using Sgood
  have T4 : ((Lo g).erase b ×ˢ (Lo g').erase c).card = 4 := by
    rw [Finset.card_product, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem hc, lo_card, lo_card]
  have := Finset.card_le_card_of_injOn F (fun v hv => (hF v hv).1) (by
    intro v hv w hw hvw
    by_contra hne
    have r1 := hF v hv
    have r2 := hF w hw
    rw [← hvw] at r2
    have a1 := Finset.mem_product.1 r1.1
    have hd : (F v).1 ≠ (F v).2 := fun x =>
      lo_disj g g' gg _ (Finset.mem_of_mem_erase a1.1) (x ▸ Finset.mem_of_mem_erase a1.2)
    exact sq h hne hd r1.2.1.adj r1.2.2.adj r2.2.1.adj r2.2.2.adj)
  omega

/-- **The counting form.** -/
theorem layout_le : numExtra G ≤ 37 := by
  by_contra hE
  obtain ⟨hC, ⟨h1, h2⟩ | ⟨h1, h2, h3⟩⟩ := rows h (by omega)
  · exact rowC h hC h1 h2
  · exact rowB h hC h1 h2 h3

end

end AtMost37
