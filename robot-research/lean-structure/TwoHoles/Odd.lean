import TwoHoles.Trees

/-!
# The exceptional row on 30 rays

With the averages as they are proved in `HighMultiplicity` one row is left that the text's table `D` excludes: 30 rays, the two bases of three shared rays meet
in `X`, one private ray may have only one extra neighbour, the shared rays have four in all, `X` has none.  It is impossible by hand.  (Not in the text.)
-/

open Classical TriangleRules OddHoles

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace TwoHoles
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The private rays with exactly one extra neighbour. -/
noncomputable def weak (G : SimpleGraph V) : Finset V := {v | r G v = 1 ∧ ex G v = 1}

/-- `k`, and one more at a weak ray. -/
noncomputable def kw (G : SimpleGraph V) (v : V) : ℕ := k G v + if v ∈ weak G then 1 else 0

/-- The number of weak neighbours. -/
noncomputable def nw (G : SimpleGraph V) (v : V) : ℕ := {u ∈ weak G | G.Adj v u}.card

namespace Slim
variable (H : Slim G) (one : ∀ v, r G v = 1 → 1 ≤ ex G v)
include H one

lemma kw_priv {p : V} {t : Finset V} (ht : t ∈ bases G) (hp : p ∈ t) (r1 : r G p = 1) : qq G t + 2 ≤ kw G p := by
  have e : ({t ∈ bases G | p ∈ t} : Finset (Finset V)) = {t} := by
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 (show ({t ∈ bases G | p ∈ t} : Finset (Finset V)).card = 1 from r1)
    have : t ∈ ({t ∈ bases G | p ∈ t} : Finset (Finset V)) := Finset.mem_filter.2 ⟨ht, hp⟩
    rw [hs, Finset.mem_singleton] at this
    rw [hs, this]
  have z : zz G p = qq G t := by rw [zz_eq H.h4, e, Finset.sum_singleton, qq_eq hp, if_neg (by omega)]; rfl
  have k := H.k_val p; have o := one p r1
  unfold kw
  by_cases h : ex G p = 1
  · have m : p ∈ weak G := Finset.mem_filter.2 ⟨Finset.mem_univ _, r1, h⟩
    rw [if_pos m]; omega
  · omega

/-- (5) with one weak ray. -/
lemma five_weak {v : V} {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) (vs : v ∈ s) (vt : v ∈ t) (st : s ≠ t) :
    (∑ p ∈ s.erase v, kw G p + ∑ p ∈ t.erase v, kw G p) + 2 * ex G v ≤ 14 + nw G v := by
  have h2 := H.shared_of hs ht vs vt st
  have h := second_identity H.h4 H.nr v
  have n : nw G v = ∑ p ∈ mates G v, (if p ∈ weak G then 1 else 0) + ∑ p ∈ extra G v, (if p ∈ weak G then 1 else 0) := by
    rw [← nbr_split, ← Finset.card_filter, nw]; congr 1; ext u; simp [and_comm]
  have m := sum_mates H.h4 v (kw G)
  rw [H.through_two hs ht vs vt st, Finset.sum_pair st] at m
  have m' : ∑ u ∈ mates G v, kw G u = ∑ u ∈ mates G v, k G u + ∑ p ∈ mates G v, (if p ∈ weak G then 1 else 0) := by
    unfold kw; rw [Finset.sum_add_distrib]
  have a : ex G v * 4 ≤ ∑ p ∈ extra G v, (k G p + r G p + if p ∈ weak G then 1 else 0) := by
    rw [ex, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun u hu => ?_
    have h1 : 1 ≤ es G u := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨extra_symm.1 hu, h2.ge⟩⟩
    have h1' : 1 ≤ ex G u := Finset.card_pos.2 ⟨v, extra_symm.1 hu⟩
    have h3 := H.k_val u; have h5 := H.cov u
    rcases Nat.lt_or_ge (r G u) 2 with h6 | h6
    · by_cases h7 : ex G u = 1
      · have m : u ∈ weak G := Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, h7⟩
        rw [if_pos m]; omega
      · omega
    · omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at a
  rw [h2, H.twelve] at h
  omega

/-- The two private rays of a base with one shared ray. -/
lemma leaf_weak {s : Finset V} (hs : s ∈ bases G) {v : V} (vs : v ∈ s) (sv : 2 ≤ r G v) (q : qq G s = 1) : 6 ≤ ∑ p ∈ s.erase v, kw G p := by
  obtain ⟨p, p', pp, pv, pv', e, hp, hp'⟩ := H.triple hs vs
  rw [e, Finset.sum_pair pp]
  have := H.kw_priv one hs hp (H.leaf hs q vs sv hp pv)
  have := H.kw_priv one hs hp' (H.leaf hs q vs sv hp' pv')
  omega

lemma erase_eq {s : Finset V} (hs : s ∈ bases G) {a b c : V} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : s.erase a = {b, c} := by
  have : (s.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, (mem_bases.1 hs).card_eq]
  refine (Finset.eq_of_subset_of_card_le ?_ (by rw [this, Finset.card_pair bc])).symm
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  exacts [Finset.mem_erase.2 ⟨ab.symm, hb⟩, Finset.mem_erase.2 ⟨ac.symm, hc⟩]

set_option maxHeartbeats 1000000 in
/-- The exceptional row, with names. -/
lemma odd_core (act : ∀ v, r G v = 2 → zz G v = 1 → 1 ≤ ex G v) (jw : (weak G).card ≤ 1) {A B D : Finset V} (hA : A ∈ bases G) (hB : B ∈ bases G) (hD : D ∈ bases G)
    (qA : qq G A = 3) (qB : qq G B = 3) (qD : qq G D = 2) (only3 : ∀ t ∈ bases G, qq G t = 3 → t = A ∨ t = B) (only2 : ∀ t ∈ bases G, qq G t = 2 → t = D)
    (AB : A ≠ B) (card : (sh G).card = 6) (M : ∑ v ∈ sh G, ex G v = 4) {X y z p : V} (XA : X ∈ A) (XB : X ∈ B) (eX : ex G X = 0)
    (yz : y ≠ z) (py : p ≠ y) (pz : p ≠ z) (yD : y ∈ D) (zD : z ∈ D) (pD : p ∈ D) (sy : 2 ≤ r G y) (sz : 2 ≤ r G z) (rp : r G p = 1)
    (yA : y ∉ A) (yB : y ∉ B) (zB : z ∈ B) : False := by
  have DA : D ≠ A := by rintro rfl; omega
  have DB : D ≠ B := by rintro rfl; omega
  have XD : X ∉ D := fun h => by
    have : D ∈ ({t ∈ bases G | X ∈ t} : Finset (Finset V)) := Finset.mem_filter.2 ⟨hD, h⟩
    rw [H.through_two hA hB XA XB AB] at this
    simp [DA, DB] at this
  have zX : z ≠ X := by rintro rfl; exact XD zD
  have zA : z ∉ A := fun h => AB (base_unique H.h4 hA hB zX h XA zB XB)
  have leafq : ∀ s ∈ bases G, ∀ v ∈ s, 2 ≤ r G v → s ≠ A → s ≠ B → s ≠ D → qq G s = 1 := fun s hs v vs sv n1 n2 n3 => by
    have h1 := H.q_pos vs sv; have h2 := H.q_le hs
    have h3 : qq G s ≠ 3 := fun h => by rcases only3 s hs h with e | e <;> contradiction
    have h4 : qq G s ≠ 2 := fun h => n3 (only2 s hs h)
    omega
  have kwk : ∀ v, k G v ≤ kw G v := fun v => Nat.le_add_right _ _
  have kX : 4 ≤ kw G X := by have := kwk X; have := H.k_val X; have := H.z_val hA hB XA XB AB; omega
  have kz : 3 + ex G z ≤ kw G z := by have := kwk z; have := H.k_val z; have := H.z_val hD hB zD zB DB; omega
  -- `y`
  obtain ⟨F, hF, yF, FD⟩ := H.other sy D
  have qF := leafq F hF y yF sy (by rintro rfl; exact yA yF) (by rintro rfl; exact yB yF) FD
  have ey := act y (H.shared_of hF hD yF yD FD) (by have := H.z_val hF hD yF yD FD; omega)
  have fy := H.five_weak one hF hD yF yD FD
  have ly := H.leaf_weak one hF yF sy qF
  have kp := H.kw_priv one hD pD rp
  rw [H.erase_eq one hD yD zD pD yz py.symm pz.symm, Finset.sum_pair pz.symm] at fy
  -- the third ray `b` of `B`
  obtain ⟨b, -, hb⟩ := third_of hB XB zB zX.symm
  obtain ⟨bX, bz⟩ := third_ne (by rw [← hb]; exact (mem_bases.1 hB).card_eq)
  have bB : b ∈ B := by rw [hb]; simp
  have sb := H.all_shared hB qB bB
  obtain ⟨L, hL, bL, LB⟩ := H.other sb B
  have LA : L ≠ A := by rintro rfl; exact LB (base_unique H.h4 hL hB bX bL XA bB XB)
  have LD : L ≠ D := by rintro rfl; exact LB (base_unique H.h4 hL hB bz bL zD bB zB)
  have fb := H.five_weak one hL hB bL bB LB
  have lb := H.leaf_weak one hL bL sb (leafq L hL b bL sb LA LB LD)
  rw [H.erase_eq one hB bB XB zB bX bz zX.symm, Finset.sum_pair zX.symm] at fb
  -- the two other rays of `A`
  obtain ⟨a, a', aa, aX, aX', eA, aA, aA'⟩ := H.triple hA XA
  have side : ∀ a a', a ≠ a' → a ≠ X → a' ≠ X → a ∈ A → a' ∈ A → ex G a' + 2 * ex G a ≤ 2 + nw G a := by
    intro a a' aa aX aX' aA aA'
    have sa := H.all_shared hA qA aA
    obtain ⟨N, hN, aN, NA⟩ := H.other sa A
    have NB : N ≠ B := by rintro rfl; exact NA (base_unique H.h4 hN hA aX aN XB aA XA)
    have ND : N ≠ D := by
      rintro rfl
      have : a ∈ N.filter fun u => 2 ≤ r G u := Finset.mem_filter.2 ⟨aN, sa⟩
      have e : ({y, z} : Finset V) = N.filter fun u => 2 ≤ r G u := Finset.eq_of_subset_of_card_le (fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        exacts [Finset.mem_filter.2 ⟨yD, sy⟩, Finset.mem_filter.2 ⟨zD, sz⟩]) (by rw [Finset.card_pair yz]; exact qD.le)
      rw [← e, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      exacts [yA aA, zA aA]
    have f := H.five_weak one hN hA aN aA NA
    have l := H.leaf_weak one hN aN sa (leafq N hN a aN sa NA NB ND)
    rw [H.erase_eq one hA aA XA aA' aX aa aX'.symm, Finset.sum_pair aX'.symm] at f
    have sa' := H.all_shared hA qA aA'
    obtain ⟨N', hN', aN', NA'⟩ := H.other sa' A
    have := kwk a'; have := H.k_val a'; have := H.z_val hN' hA aN' aA' NA'; have := H.q_pos aN' sa'
    omega
  have f1 := side a a' aa aX aX' aA aA'
  have f2 := side a' a aa.symm aX' aX aA' aA
  -- all shared rays
  have mA : ∀ v ∈ A, v ≠ X → v ∉ B := fun v h1 h2 h3 => AB (base_unique H.h4 hA hB h2 h1 XA h3 XB)
  have nab : a ≠ b := by rintro rfl; exact mA _ aA aX bB
  have nab' : a' ≠ b := by rintro rfl; exact mA _ aA' aX' bB
  have naz : a ≠ z := by rintro rfl; exact zA aA
  have naz' : a' ≠ z := by rintro rfl; exact zA aA'
  have nay : a ≠ y := by rintro rfl; exact yA aA
  have nay' : a' ≠ y := by rintro rfl; exact yA aA'
  have nby : b ≠ y := by rintro rfl; exact yB bB
  have nXy : X ≠ y := by rintro rfl; exact yA XA
  have six : ({X, a, a', b, z, y} : Finset V) = sh G := by
    refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [H.all_shared hA qA XA, H.all_shared hA qA aA, H.all_shared hA qA aA', sb, sz, sy]
    · rw [card, Finset.card_insert_of_notMem (by simp [aX.symm, aX'.symm, bX.symm, zX.symm, nXy]), Finset.card_insert_of_notMem (by simp [aa, nab, naz, nay]),
        Finset.card_insert_of_notMem (by simp [nab', naz', nay']), Finset.card_insert_of_notMem (by simp [bz, nby]), Finset.card_pair yz.symm]
  rw [← six, Finset.sum_insert (by simp [aX.symm, aX'.symm, bX.symm, zX.symm, nXy]), Finset.sum_insert (by simp [aa, nab, naz, nay]),
    Finset.sum_insert (by simp [nab', naz', nay']), Finset.sum_insert (by simp [bz, nby]), Finset.sum_pair yz.symm, eX] at M
  have nle : ∀ v, nw G v ≤ 1 := fun v => (Finset.card_filter_le _ _).trans jw
  have n1 := nle a; have n2 := nle a'; have n3 := nle b; have n4 := nle y
  have g1 : nw G a = 1 := by omega
  have g2 : nw G a' = 1 := by omega
  -- the weak ray is joined to both: a four-cycle
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < ({u ∈ weak G | G.Adj a u} : Finset V).card by change 0 < nw G a; omega)
  obtain ⟨w', hw'⟩ := Finset.card_pos.1 (show 0 < ({u ∈ weak G | G.Adj a' u} : Finset V).card by change 0 < nw G a'; omega)
  rw [Finset.mem_filter] at hw hw'
  obtain rfl := Finset.card_le_one.1 jw w hw.1 w' hw'.1
  have e := H.h4 a a' aa X w (adj_of hA aA XA aX) (adj_of hA aA' XA aX') hw.2 hw'.2
  have r1 := (Finset.mem_filter.1 hw.1).2.1
  have := H.all_shared hA qA XA
  rw [e] at this; omega

set_option maxHeartbeats 1000000 in
/-- **The exceptional row is impossible.** -/
theorem no_odd (act : ∀ v, r G v = 2 → zz G v = 1 → 1 ≤ ex G v) (jw : (weak G).card ≤ 1) (h1 : numQ G 1 = 4) (h2 : numQ G 2 = 1) (h3 : numQ G 3 = 2)
    (M : ∑ v ∈ sh G, ex G v = 4) {X : V} (cX : cc G X = 2) (eX : ex G X = 0) : False := by
  obtain ⟨A, B, AB, e3⟩ := Finset.card_eq_two.1 (show ({t ∈ bases G | X ∈ t ∧ qq G t = 3} : Finset (Finset V)).card = 2 from cX)
  obtain ⟨D, e2⟩ := Finset.card_eq_one.1 (show ({t ∈ bases G | qq G t = 2} : Finset (Finset V)).card = 1 from h2)
  obtain ⟨hA, XA, qA⟩ := Finset.mem_filter.1 (show A ∈ ({t ∈ bases G | X ∈ t ∧ qq G t = 3} : Finset (Finset V)) by rw [e3]; simp)
  obtain ⟨hB, XB, qB⟩ := Finset.mem_filter.1 (show B ∈ ({t ∈ bases G | X ∈ t ∧ qq G t = 3} : Finset (Finset V)) by rw [e3]; simp)
  obtain ⟨hD, qD⟩ := Finset.mem_filter.1 (show D ∈ ({t ∈ bases G | qq G t = 2} : Finset (Finset V)) by rw [e2]; simp)
  have only3 : ∀ t ∈ bases G, qq G t = 3 → t = A ∨ t = B := fun t ht q => by
    have e : ({A, B} : Finset (Finset V)) = {t ∈ bases G | qq G t = 3} := Finset.eq_of_subset_of_card_le (fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      exacts [Finset.mem_filter.2 ⟨hA, qA⟩, Finset.mem_filter.2 ⟨hB, qB⟩]) (by rw [Finset.card_pair AB]; exact h3.le)
    have : t ∈ ({A, B} : Finset (Finset V)) := by rw [e]; exact Finset.mem_filter.2 ⟨ht, q⟩
    simpa using this
  have only2 : ∀ t ∈ bases G, qq G t = 2 → t = D := fun t ht q => by
    have : t ∈ ({t ∈ bases G | qq G t = 2} : Finset (Finset V)) := Finset.mem_filter.2 ⟨ht, q⟩
    rw [e2] at this; simpa using this
  have DA : D ≠ A := by rintro rfl; omega
  have DB : D ≠ B := by rintro rfl; omega
  have hh := sum_sh_card' H.cov H.two
  have cU := Finset.card_union_add_card_inter A B
  have cA := (mem_bases.1 hA).card_eq
  have cB := (mem_bases.1 hB).card_eq
  have cI : (A ∩ B).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    by_contra ab
    rw [Finset.mem_inter] at ha hb
    exact AB (base_unique H.h4 hA hB ab ha.1 hb.1 ha.2 hb.2)
  have sub : A ∪ B ⊆ sh G := fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    rcases Finset.mem_union.1 hv with h | h
    exacts [H.all_shared hA qA h, H.all_shared hB qB h]⟩
  obtain ⟨d, d', dd, eq⟩ := Finset.card_eq_two.1 (show (D.filter fun u => 2 ≤ r G u).card = 2 from qD)
  obtain ⟨dD, sd⟩ := Finset.mem_filter.1 (show d ∈ D.filter fun u => 2 ≤ r G u by rw [eq]; simp)
  obtain ⟨dD', sd'⟩ := Finset.mem_filter.1 (show d' ∈ D.filter fun u => 2 ≤ r G u by rw [eq]; simp)
  obtain ⟨p, -, hp⟩ := third_of hD dD dD' dd
  obtain ⟨pd, pd'⟩ := third_ne (by rw [← hp]; exact (mem_bases.1 hD).card_eq)
  have pD : p ∈ D := by rw [hp]; simp
  have rp : r G p = 1 := by
    by_contra h
    have : p ∈ D.filter fun u => 2 ≤ r G u := Finset.mem_filter.2 ⟨pD, by have := H.cov p; omega⟩
    rw [eq] at this; simp [pd, pd'] at this
  have only3' : ∀ t ∈ bases G, qq G t = 3 → t = B ∨ t = A := fun t ht q => (only3 t ht q).symm
  have go : ∀ y z, y ≠ z → p ≠ y → p ≠ z → y ∈ D → z ∈ D → 2 ≤ r G y → 2 ≤ r G z → y ∉ A → y ∉ B → False := by
    intro y z yz py pz yD zD sy sz yA yB
    have zAB : z ∈ A ∨ z ∈ B := by
      by_contra hz
      push Not at hz
      have : insert y (insert z (A ∪ B)) ⊆ sh G := fun u hu => by
        rw [Finset.mem_insert, Finset.mem_insert] at hu
        rcases hu with rfl | rfl | hu
        exacts [Finset.mem_filter.2 ⟨Finset.mem_univ _, sy⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, sz⟩, sub hu]
      have := Finset.card_le_card this
      rw [Finset.card_insert_of_notMem (by simp [yz, yA, yB]), Finset.card_insert_of_notMem (by simp [hz])] at this
      omega
    rcases zAB with zA | zB
    · exact H.odd_core one act jw hB hA hD qB qA qD only3' only2 AB.symm (by omega) M XB XA eX yz py pz yD zD pD sy sz rp yB yA zA
    · exact H.odd_core one act jw hA hB hD qA qB qD only3 only2 AB (by omega) M XA XB eX yz py pz yD zD pD sy sz rp yA yB zB
  by_cases h : d ∈ A ∨ d ∈ B
  · by_cases h' : d' ∈ A ∨ d' ∈ B
    · rcases h with h | h <;> rcases h' with h' | h'
      · exact DA (base_unique H.h4 hD hA dd dD dD' h h')
      · exact H.no_triangle hA hB hD AB DA.symm DB.symm XA XB h' dD' dD h (by rintro rfl; exact DA (base_unique H.h4 hD hA dd dD dD' h XA))
      · exact H.no_triangle hA hB hD AB DA.symm DB.symm XA XB h dD dD' h' (by rintro rfl; exact DA (base_unique H.h4 hD hA dd dD dD' XA h'))
      · exact DB (base_unique H.h4 hD hB dd dD dD' h h')
    · push Not at h'
      exact go d' d dd.symm pd' pd dD' dD sd' sd h'.1 h'.2
  · push Not at h
    exact go d d' dd pd pd' dD dD' sd sd' h.1 h.2

end Slim
end TwoHoles
