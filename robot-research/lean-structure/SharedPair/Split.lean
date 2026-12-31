import SharedPair.Parts

/-!
# `C` in two pieces (section 2 of the text)

`h` inside the piece `C₁`, `g` inside `C₂ = C \ C₁`, no common ray.  Different from the text: `rule` (the parts and the smaller piece have at
least nine bases), `no_four` (a piece of four bases has an ordinary leaf), `parity` (two pieces of ten bases without private rays) leave
only two cases, pieces of 2 and 6 bases with a part of 7, and of 2 and 2 with two parts of 5.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree ThreeExtraEnds
open TwoExtraEnds hiding Inside
open NoFourfold (NoSquare)

namespace SharedPair
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g : V}

/-- A piece of `C`: no common ray with the rest of the list. -/
structure Piece (T C C₁ : Finset (Finset V)) (h g : V) : Prop where
  sub : C₁ ⊆ C
  closed : ∀ A ∈ C₁, ∀ B ∈ T, (baseGraph V).Adj A B → B ∈ C₁
  matched : Matchable (baseGraph V) C₁
  inh : Inside h C₁
  away : ∀ A ∈ C₁, g ∉ A

namespace Least
variable {P : Finset (Finset (Finset V))} {C C₁ : Finset (Finset V)}
variable (E : Least G T h g)
include E

/-- **No piece of four bases**: one of the two bases without `h` has only one neighbour. -/
theorem no_four (hC : C ⊆ T) (p : Piece T C C₁ h g) (h4 : C₁.card = 4) : False := by
  have hT := p.sub.trans hC
  obtain ⟨Q₁, q1, Q₂, q2, n, k1, k2⟩ := p.inh
  obtain ⟨m, hm⟩ := p.matched
  have pos : ∀ A ∈ C₁, 1 ≤ (nb C₁ A).card := fun A hA => Finset.card_pos.2 ⟨m A, mem_nb.2 ⟨(hm A hA).1, (hm A hA).2.1⟩⟩
  have c2 : ((C₁.erase Q₁).erase Q₂).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨n.symm, q2⟩), Finset.card_erase_of_mem q1, h4]
  obtain ⟨R₁, R₂, nR, eR⟩ := Finset.card_eq_two.1 c2
  have mR : ∀ R ∈ (C₁.erase Q₁).erase Q₂, R ∈ C₁ ∧ R ≠ Q₁ ∧ R ≠ Q₂ := fun R h => by
    obtain ⟨a, h⟩ := Finset.mem_erase.1 h; obtain ⟨b, h⟩ := Finset.mem_erase.1 h; exact ⟨h, b, a⟩
  obtain ⟨r1, r11, r12⟩ := mR R₁ (by rw [eR]; simp)
  obtain ⟨r2, r21, r22⟩ := mR R₂ (by rw [eR]; simp)
  have two : ∀ R ∈ C₁, R ≠ Q₁ → R ≠ Q₂ → 2 ≤ (nb C₁ R).card := fun R hR a b => by
    by_contra hcon
    have h1 := pos R hR
    obtain ⟨Z, hZ⟩ := Finset.card_eq_one.1 (by omega : (nb C₁ R).card = 1)
    obtain ⟨z1, z2, u, u1, u2⟩ := mem_nb.1 (by rw [hZ]; simp : Z ∈ nb C₁ R)
    refine E.no_leaf (hT hR) (hT z1) z2 u1 u2 (fun e => ?_) (fun e => p.away R hR (e ▸ u1)) fun B hB hRB => ?_
    · rcases E.two Q₁ (hT q1) Q₂ (hT q2) R (hT hR) h k1 k2 (e ▸ u1) with e | e | e
      · exact n e
      · exact a e.symm
      · exact b e.symm
    · have : B ∈ nb C₁ R := mem_nb.2 ⟨p.closed R hR B hB hRB, hRB⟩
      rw [hZ] at this; exact Finset.mem_singleton.1 this
  have all : ∀ X ∈ C₁, X = Q₁ ∨ X = Q₂ ∨ X = R₁ ∨ X = R₂ := fun X hX => by
    by_cases a : X = Q₁
    · exact Or.inl a
    by_cases b : X = Q₂
    · exact Or.inr (Or.inl b)
    have : X ∈ (C₁.erase Q₁).erase Q₂ := Finset.mem_erase.2 ⟨b, Finset.mem_erase.2 ⟨a, hX⟩⟩
    rw [eR] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact Or.inr (Or.inr this)
  have eC : C₁ = {Q₁, Q₂, R₁, R₂} := by
    ext X; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨all X, by rintro (rfl | rfl | rfl | rfl) <;> assumption⟩
  have sum : ∀ f : Finset V → ℕ, ∑ A ∈ C₁, f A = f Q₁ + (f Q₂ + (f R₁ + f R₂)) := fun f => by
    rw [eC, Finset.sum_insert (by simp [n, r11.symm, r21.symm]), Finset.sum_insert (by simp [r12.symm, r22.symm]), Finset.sum_pair nR]
  have sq := E.setting.sum_squares hT
  have ev := even_pairs (baseGraph V) C₁
  change Even (∑ A ∈ C₁, (nb C₁ A).card) at ev
  rw [sum] at sq ev
  rw [h4] at sq
  have t1 := two R₁ r1 r11 r12
  have t2 := two R₂ r2 r21 r22
  have p1 := pos Q₁ q1
  have p2 := pos Q₂ q2
  have m12 : Q₂ ∈ nb C₁ Q₁ := mem_nb.2 ⟨q2, n, h, k1, k2⟩
  have m21 : Q₁ ∈ nb C₁ Q₂ := mem_nb.2 ⟨q1, n.symm, h, k2, k1⟩
  -- not both `Q₁` and `Q₂` are leaves
  have not11 : ¬((nb C₁ Q₁).card = 1 ∧ (nb C₁ Q₂).card = 1) := fun ⟨a, b⟩ => by
    have : nb C₁ R₁ ⊆ {R₂} := fun X hX => by
      obtain ⟨x1, x2⟩ := mem_nb.1 hX
      rcases all X x1 with rfl | rfl | rfl | rfl
      · exact absurd (Finset.card_le_one.1 a.le _ (mem_nb.2 ⟨r1, x2.symm⟩) _ m12) r12
      · exact absurd (Finset.card_le_one.1 b.le _ (mem_nb.2 ⟨r1, x2.symm⟩) _ m21) r11
      · exact absurd rfl x2.ne
      · simp
    have := Finset.card_le_card this
    rw [Finset.card_singleton] at this; omega
  generalize (nb C₁ Q₁).card = a at *
  generalize (nb C₁ Q₂).card = b at *
  generalize (nb C₁ R₁).card = c at *
  generalize (nb C₁ R₂).card = d at *
  have ha : a ≤ 3 := by nlinarith
  have hb : b ≤ 3 := by nlinarith
  have hc : c ≤ 3 := by nlinarith
  have hd : d ≤ 3 := by nlinarith
  obtain ⟨k, hk⟩ := ev
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

variable (hs : Strict (baseGraph V) T ∅ P C)
include hs

/-- **From boundary rays and a colouring of `C₁` without `h` to a colouring.** -/
theorem fin2 (p : Piece T C C₁ h g) (hM : Matchable (baseGraph V) (C \ C₁)) {c : Set V} (hc : Ind (off G h g) c) (hh : h ∉ c)
    (hm : ∀ D ∈ P, ∃ v, IsBoundary D v ∧ v ∈ c) (hC : ∀ A ∈ C₁, ∃ v ∈ A, v ∈ c) : False := by
  have hT := Two.subC hs
  have ni : ∀ D ∈ P, ¬Inside h D := fun D hD ⟨A, hA, B, hB, n, a, b⟩ => by
    obtain ⟨Q, hQ, -, -, -, hhQ, -⟩ := p.inh
    exact Two.disjC hs hD hA (p.sub hQ) a hhQ
  refine E.bad (E.close hs (ind_of_off hc hh) hh (fun D hD => ?_) ⟨C \ C₁, Finset.sdiff_subset, matchable_use hM fun u hu ⟨A, hA, B, hB, n, a, b⟩ => ?_,
    fun A hA hAn => ?_⟩)
  · obtain ⟨v, v1, v2⟩ := hm D hD; exact Joined.done_bd hs hD v1 v2 (ni D hD)
  · obtain rfl := not_not.1 hu
    obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hA
    exact E.inside_only (p.sub.trans hT) p.inh (hT a1) a2 a
  · have hA1 : A ∈ C₁ := by by_contra h; exact hAn (Finset.mem_sdiff.2 ⟨hA, h⟩)
    obtain ⟨v, v1, v2⟩ := hC A hA1
    refine ⟨v, v1, v2, fun B hB hvB => ?_⟩
    obtain ⟨b1, b2⟩ := Finset.mem_sdiff.1 hB
    exact b2 (p.closed A hA1 B (hT b1) ⟨fun e => b2 (e ▸ hA1), v, v1, hvB⟩)

/-- **The parts and a piece have at least nine bases.** -/
theorem rule (p : Piece T C C₁ h g) (hM : Matchable (baseGraph V) (C \ C₁)) : 9 ≤ ∑ D ∈ P, D.card + C₁.card := by
  by_contra hcard
  have hT := Two.subC hs
  obtain ⟨Q, hQ, -, -, -, hhQ, -⟩ := id p.inh
  have QT := hT (p.sub hQ)
  obtain ⟨a, ha, ah⟩ := Finset.exists_mem_ne (by rw [E.three Q QT]; norm_num : 1 < Q.card) h
  set W := (P.biUnion id ∪ C₁).filter fun B => a ∉ B with hW
  have hWT : W ⊆ T := fun B hB => by
    rcases Finset.mem_union.1 (Finset.mem_filter.1 hB).1 with h | h
    · exact Two.subT hs h
    · exact hT (p.sub h)
  have hc7 : W.card ≤ 7 := by
    have h1 : W ⊆ (P.biUnion id ∪ C₁).erase Q := fun B hB => by
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hB
      exact Finset.mem_erase.2 ⟨fun e => b2 (e ▸ ha), b1⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem (Finset.mem_union_right _ hQ)] at h2
    have h3 := Finset.card_union_le (P.biUnion id) C₁
    have h4 : (P.biUnion id).card ≤ ∑ D ∈ P, D.card := Finset.card_biUnion_le
    omega
  obtain ⟨c, hc, hac, hm⟩ := E.fixed W hWT a (fun B hB => (Finset.mem_filter.1 hB).2) hc7
  have hm' : ∀ B ∈ P.biUnion id ∪ C₁, ∃ v ∈ B, v ∈ c := fun B hB => by
    by_cases e : a ∈ B
    · exact ⟨a, e, hac⟩
    · exact hm B (Finset.mem_filter.2 ⟨hB, e⟩)
  exact E.fin2 hs p hM (ind_off hc) (fun hh => hc h hh a hac (E.clique Q QT h hhQ a ha ah.symm))
    (fun D hD => E.bd_of hs hD hc fun B hB => hm' B (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨D, hD, hB⟩)))
    fun B hB => hm' B (Finset.mem_union_right _ hB)

/-- **The two bases of a piece through `h`**, with two rays each. -/
theorem mates (p : Piece T C C₁ h g) (h2 : C₁.card = 2) : ∃ a a' b b' : V, a ≠ a' ∧ b ≠ b' ∧ (∀ v ∈ ({a, a', b, b'} : Set V), v ≠ h ∧ (off G h g).Adj h v ∧ v ∈ C₁.biUnion id) ∧
    (∀ v ∈ ({a, a'} : Set V), ∀ w ∈ ({b, b'} : Set V), ¬(off G h g).Adj v w ∧ v ≠ w ∧ ∀ A ∈ C₁, v ∈ A ∨ w ∈ A) := by
  have hT := p.sub.trans (Two.subC hs)
  have S := E.setting
  obtain ⟨Q₁, q1, Q₂, q2, n, k1, k2⟩ := p.inh
  obtain ⟨a, ha, ah⟩ := Finset.exists_mem_ne (by rw [E.three Q₁ (hT q1)]; norm_num : 1 < Q₁.card) h
  obtain ⟨a', ha', a1, a2, -⟩ := third (E.three Q₁ (hT q1)) ha k1 ah
  obtain ⟨b, hb, bh⟩ := Finset.exists_mem_ne (by rw [E.three Q₂ (hT q2)]; norm_num : 1 < Q₂.card) h
  obtain ⟨b', hb', b1, b2, -⟩ := third (E.three Q₂ (hT q2)) hb k2 bh
  have eC : ∀ A ∈ C₁, A = Q₁ ∨ A = Q₂ := fun A hA => by
    have : ({Q₁, Q₂} : Finset (Finset V)) = C₁ := Finset.eq_of_subset_of_card_le (by
      intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX; rcases hX with rfl | rfl <;> assumption) (by rw [h2, Finset.card_pair n])
    rw [← this] at hA; simpa using hA
  have c1 := S.plain.clique Q₁ (hT q1) h k1
  have c2 := S.plain.clique Q₂ (hT q2) h k2
  have cross : ∀ v ∈ Q₁, v ≠ h → ∀ w ∈ Q₂, w ≠ h → ¬(off G h g).Adj v w ∧ v ≠ w := fun v hv vh w hw wh => by
    have hwQ : w ∉ Q₁ := fun e => wh (S.one_ray' (hT q1) (hT q2) n e hw k1 k2)
    exact ⟨fun e => vh (S.hit_eq (hT q1) hwQ hv k1 e.symm (c2 w hw wh.symm).symm), fun e => hwQ (e ▸ hv)⟩
  refine ⟨a, a', b, b', a1.symm, b1.symm, ?_, ?_⟩
  · rintro v (rfl | rfl | rfl | rfl)
    · exact ⟨ah, c1 _ ha ah.symm, mem_biU.2 ⟨_, q1, ha⟩⟩
    · exact ⟨a2, c1 _ ha' a2.symm, mem_biU.2 ⟨_, q1, ha'⟩⟩
    · exact ⟨bh, c2 _ hb bh.symm, mem_biU.2 ⟨_, q2, hb⟩⟩
    · exact ⟨b2, c2 _ hb' b2.symm, mem_biU.2 ⟨_, q2, hb'⟩⟩
  · rintro v (rfl | rfl) w (rfl | rfl)
    · exact ⟨(cross _ ha ah _ hb bh).1, (cross _ ha ah _ hb bh).2, fun A hA => (eC A hA).imp (fun e => by rw [e]; exact ha) fun e => by rw [e]; exact hb⟩
    · exact ⟨(cross _ ha ah _ hb' b2).1, (cross _ ha ah _ hb' b2).2, fun A hA => (eC A hA).imp (fun e => by rw [e]; exact ha) fun e => by rw [e]; exact hb'⟩
    · exact ⟨(cross _ ha' a2 _ hb bh).1, (cross _ ha' a2 _ hb bh).2, fun A hA => (eC A hA).imp (fun e => by rw [e]; exact ha') fun e => by rw [e]; exact hb⟩
    · exact ⟨(cross _ ha' a2 _ hb' b2).1, (cross _ ha' a2 _ hb' b2).2, fun A hA => (eC A hA).imp (fun e => by rw [e]; exact ha') fun e => by rw [e]; exact hb'⟩

/-- A ray of `C₁` is not in a part. -/
theorem out {C₁ : Finset (Finset V)} (p : Piece T C C₁ h g) {D : Finset (Finset V)} (hD : D ∈ P) {v : V} (hv : v ∈ C₁.biUnion id) : v ∉ D.biUnion id := fun hv' => by
  obtain ⟨A, hA, h1⟩ := mem_biU.1 hv
  obtain ⟨B, hB, h2⟩ := mem_biU.1 hv'
  exact Two.disjC hs hD hB (p.sub hA) h2 h1

theorem bd_h {C₁ : Finset (Finset V)} (p : Piece T C C₁ h g) {D : Finset (Finset V)} (hD : D ∈ P) {v : V} (hv : v ∈ bd D) : v ≠ h := fun e => by
  obtain ⟨A, hA, -, -, -, hhA, -⟩ := id p.inh
  exact E.out hs p hD (v := h) (mem_biU.2 ⟨A, hA, hhA⟩) (e ▸ mem_biU.2 (mem_bd.1 hv).1)

/-- **A piece of two bases and one part of at most seven.** -/
theorem two_one (p : Piece T C C₁ h g) (hM : Matchable (baseGraph V) (C \ C₁)) (h2 : C₁.card = 2) {F : Finset (Finset V)} (hF : F ∈ P)
    (hF1 : F.card ≠ 1) (h7 : F.card ≤ 7) (h5 : 5 ≤ (bd F).card) (hall : ∀ D ∈ P, D = F) : False := by
  have S := E.setting
  obtain ⟨a, a', b, b', na, nb', mem, cross⟩ := E.mates hs p h2
  have h1 := S.hits hs hF hF1 (E.out hs p hF (mem a (by simp)).2.2)
  have h3 := Finset.card_filter_add_card_filter_not (s := bd F) (fun u => (off G h g).Adj a u)
  obtain ⟨x, hx, w, hw, hxw⟩ := free_pair S.square (X := (bd F).filter fun u => ¬(off G h g).Adj a u) (Y := {b, b'}) (by omega) (by rw [Finset.card_pair nb'])
  obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
  have hw' : w = b ∨ w = b' := by simpa using hw
  have wm : w ∈ ({b, b'} : Set V) := by simpa using hw'
  have wh := (mem w (by rcases hw' with rfl | rfl <;> simp)).1
  obtain ⟨c1, c2, c3⟩ := cross a (by simp) w wm
  refine E.fin2 hs p hM (c := {a, x, w}) (ind_three x2 c1 hxw) ?_ (fun D hD => ⟨x, hall D hD ▸ mem_bd.1 x1, by simp⟩) fun A hA => ?_
  · rintro (e | e | e)
    · exact (mem a (by simp)).1 e.symm
    · exact E.bd_h hs p hF x1 e.symm
    · exact wh e.symm
  · rcases c3 A hA with k | k
    · exact ⟨a, k, by simp⟩
    · exact ⟨w, k, by simp⟩

/-- **A piece of two bases and two parts of five** (section 2, last case of the text). -/
theorem two_two (p : Piece T C C₁ h g) (hM : Matchable (baseGraph V) (C \ C₁)) (h2 : C₁.card = 2) {F J : Finset (Finset V)} (hF : F ∈ P) (hJ : J ∈ P)
    (hF5 : F.card = 5 ∧ (bd F).card = 5) (hJ5 : J.card = 5 ∧ (bd J).card = 5) (hall : ∀ D ∈ P, D = F ∨ D = J) : False := by
  have S := E.setting
  obtain ⟨a, a', b, b', na, nb', mem, cross⟩ := E.mates hs p h2
  -- hits of the four mates on a part: at most two each, no ray hit twice
  let H : Finset (Finset V) → V → Finset V := fun D v => (bd D).filter fun u => (off G h g).Adj v u
  have hits : ∀ D ∈ P, D.card = 5 → ∀ v ∈ ({a, a', b, b'} : Set V), (H D v).card ≤ 2 := fun D hD h5 v hv => by
    have := S.hits hs hD (by omega) (E.out hs p hD (mem v hv).2.2)
    change 2 * (H D v).card + 1 ≤ D.card at this; omega
  have dis : ∀ D ∈ P, ∀ v ∈ ({a, a', b, b'} : Set V), ∀ w ∈ ({a, a', b, b'} : Set V), v ≠ w → Disjoint (H D v) (H D w) := fun D hD v hv w hw n =>
    Finset.disjoint_left.2 fun u u1 u2 => by
      obtain ⟨u1, u3⟩ := Finset.mem_filter.1 u1
      obtain ⟨-, u4⟩ := Finset.mem_filter.1 u2
      exact nosq S.square (a := u) (b := h) (E.bd_h hs p hD u1) n u3.symm u4.symm (mem v hv).2.1 (mem w hw).2.1
  have nab := (cross a (by simp) b (by simp)).2.1
  have nab' := (cross a (by simp) b' (by simp)).2.1
  have na'b := (cross a' (by simp) b (by simp)).2.1
  have na'b' := (cross a' (by simp) b' (by simp)).2.1
  have total : ∀ D ∈ P, (bd D).card = 5 → (H D a).card + (H D a').card + (H D b).card + (H D b').card ≤ 5 := fun D hD h5 => by
    rw [← Finset.card_union_of_disjoint (dis D hD a (by simp) a' (by simp) na),
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨dis D hD a (by simp) b (by simp) nab, dis D hD a' (by simp) b (by simp) na'b⟩),
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨dis D hD a (by simp) b' (by simp) nab',
        dis D hD a' (by simp) b' (by simp) na'b'⟩, dis D hD b (by simp) b' (by simp) nb'⟩), ← h5]
    refine Finset.card_le_card fun u hu => ?_
    simp only [Finset.mem_union] at hu
    rcases hu with ((hu | hu) | hu) | hu <;> exact (Finset.mem_filter.1 hu).1
  obtain ⟨v, hv, w, hw, k1, k2⟩ : ∃ v ∈ ({a, a'} : Set V), ∃ w ∈ ({b, b'} : Set V), (H F v).card + (H F w).card ≤ 3 ∧ (H J v).card + (H J w).card ≤ 3 := by
    by_contra! hcon
    have x1 := hcon a (by simp) b (by simp); have x2 := hcon a (by simp) b' (by simp)
    have x3 := hcon a' (by simp) b (by simp); have x4 := hcon a' (by simp) b' (by simp)
    have t1 := total F hF hF5.2; have t2 := total J hJ hJ5.2
    have y1 := hits F hF hF5.1 a (by simp); have y2 := hits F hF hF5.1 a' (by simp); have y3 := hits F hF hF5.1 b (by simp)
    have y4 := hits F hF hF5.1 b' (by simp); have z1 := hits J hJ hJ5.1 a (by simp); have z2 := hits J hJ hJ5.1 a' (by simp)
    have z3 := hits J hJ hJ5.1 b (by simp); have z4 := hits J hJ hJ5.1 b' (by simp)
    omega
  obtain ⟨c1, c2, c3⟩ := cross v hv w hw
  have left : ∀ D ∈ P, (bd D).card = 5 → (H D v).card + (H D w).card ≤ 3 → 2 ≤ ((bd D).filter fun u => ¬(off G h g).Adj v u ∧ ¬(off G h g).Adj w u).card :=
    fun D hD h5 h3 => by
      have : bd D ⊆ ((bd D).filter fun u => ¬(off G h g).Adj v u ∧ ¬(off G h g).Adj w u) ∪ (H D v ∪ H D w) := fun u hu => by
        by_cases e1 : (off G h g).Adj v u
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, e1⟩))
        by_cases e2 : (off G h g).Adj w u
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, e2⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, e1, e2⟩)
      have := (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      omega
  obtain ⟨x, hx, y, hy, hxy⟩ := free_pair S.square (left F hF hF5.2 k1) (left J hJ hJ5.2 k2)
  obtain ⟨x1, x2, x3⟩ := Finset.mem_filter.1 hx
  obtain ⟨y1, y2, y3⟩ := Finset.mem_filter.1 hy
  have mv := mem v (by rcases hv with rfl | rfl <;> simp)
  have mw := mem w (by rcases hw with rfl | rfl <;> simp)
  refine E.fin2 hs p hM (c := {v, w, x, y}) (ind_four c1 x2 x3 y2 y3 hxy) ?_ (fun D hD => ?_) fun A hA => ?_
  · rintro (e | e | e | e)
    · exact mv.1 e.symm
    · exact mw.1 e.symm
    · exact E.bd_h hs p hF x1 e.symm
    · exact E.bd_h hs p hJ y1 e.symm
  · rcases hall D hD with rfl | rfl
    · exact ⟨x, mem_bd.1 x1, by simp⟩
    · exact ⟨y, mem_bd.1 y1, by simp⟩
  · rcases c3 A hA with k | k
    · exact ⟨v, k, by simp⟩
    · exact ⟨w, k, by simp⟩

omit hs in
/-- **Parity**: not all rays of a piece with an even number of bases are shared, if there is nothing but bases of `C`. -/
theorem parity (hC : C ⊆ T) (p : Piece T C C₁ h g) (ev : Even C₁.card) (hb : bd C₁ = ∅) : False := by
  have hT := p.sub.trans hC
  obtain ⟨Q, hQ, -⟩ := id p.inh
  obtain ⟨c, hc, hm⟩ := E.least (T.erase Q) (Finset.erase_ssubset (hT hQ))
  by_cases hq : ∃ v ∈ Q, v ∈ c
  · exact E.bad ⟨c, hc, fun B hB => by
      by_cases e : B = Q
      · exact e ▸ hq
      · exact hm B (Finset.mem_erase.2 ⟨e, hB⟩)⟩
  have key : ∀ A, A ∈ C₁.erase Q → ∃ B v, v ∈ A ∧ v ∈ B ∧ v ∈ c ∧ B ∈ C₁.erase Q ∧ A ≠ B := fun A hA => by
    obtain ⟨a1, a2⟩ := Finset.mem_erase.1 hA
    obtain ⟨v, v1, v2⟩ := hm A (Finset.mem_erase.2 ⟨a1, hT a2⟩)
    have nb : ¬IsBoundary C₁ v := fun h => by have := mem_bd.2 h; rw [hb] at this; simp at this
    by_contra! hcon
    refine nb ⟨⟨A, a2, v1⟩, fun X hX Y hY x y => ?_⟩
    have one : ∀ X ∈ C₁, v ∈ X → A = X := fun X hX x => by
      by_contra n
      exact n (hcon X v v1 x v2 (Finset.mem_erase.2 ⟨fun e => hq ⟨v, e ▸ x, v2⟩, hX⟩))
    exact (one X hX x).symm.trans (one Y hY y)
  have : Nonempty V := ⟨h⟩
  choose! m r k1 k2 k3 k4 k5 using key
  have : Matchable (baseGraph V) (C₁.erase Q) := ⟨m, fun A hA => ⟨k4 A hA, ⟨k5 A hA, r A, k1 A hA, k2 A hA⟩, by
    have a := k4 A hA
    have mT := fun {X} (hX : X ∈ C₁.erase Q) => hT (Finset.mem_of_mem_erase hX)
    have e : r (m A) = r A := by
      by_contra n
      exact hc _ (k3 _ a) _ (k3 A hA) (E.clique (m A) (mT a) _ (k1 _ a) _ (k2 A hA) n)
    have b := k2 _ a
    rw [e] at b
    rcases E.two A (mT hA) (m A) (mT a) (m (m A)) (mT (k4 _ a)) (r A) (k1 A hA) (k2 A hA) b with e | e | e
    · exact absurd e (k5 A hA)
    · exact e.symm
    · exact absurd e (k5 _ a)⟩⟩
  obtain ⟨j, hj⟩ := even_of_matchable this
  rw [Finset.card_erase_of_mem hQ] at hj
  have := Finset.card_pos.2 ⟨Q, hQ⟩
  obtain ⟨i, hi⟩ := ev
  omega

/-- **`C` is not in two pieces.** -/
theorem no_split {C₂ : Finset (Finset V)} (p : Piece T C C₁ h g) (p' : Piece T C C₂ g h) (e2 : C₂ = C \ C₁) : False := by
  have S := E.setting
  have hT := Two.subC hs
  have e1 : C₁ = C \ C₂ := by rw [e2, Finset.sdiff_sdiff_eq_self p.sub]
  have hM : Matchable (baseGraph V) (C \ C₁) := e2 ▸ p'.matched
  have hM' : Matchable (baseGraph V) (C \ C₂) := e1 ▸ p.matched
  obtain ⟨O, N, mO, mN, h30, hsum, hTc⟩ := S.sums hs E.card
  have hN := fun D (hD : D ∈ N) => S.table' hs ((mN D).1 hD).1 ((mN D).1 hD).2
  have hNP := fun D (hD : D ∈ N) => ((mN D).1 hD).1
  have all := fun D (hD : D ∈ N) => E.all_but hs (hNP D hD)
  have r1 := E.rule hs p hM
  have r2 := E.swap.rule hs p' hM'
  have f1 : C₁.card ≠ 4 := fun h => E.no_four hT p h
  have f2 : C₂.card ≠ 4 := fun h => E.swap.no_four hT p' h
  obtain ⟨a2, a4, a6, a8⟩ := cost S (p.sub.trans hT)
  obtain ⟨b2, b4, b6, b8⟩ := cost S (p'.sub.trans hT)
  have a0 := S.card_rays (p.sub.trans hT)
  have b0 := S.card_rays (p'.sub.trans hT)
  have ev1 := even_of_matchable p.matched
  have ev2 := even_of_matchable p'.matched
  have cC : C.card = C₁.card + C₂.card := by rw [e2, add_comm, Finset.card_sdiff_add_card_eq_card p.sub]
  have rC : (C₁.biUnion id).card + (C₂.biUnion id).card ≤ (C.biUnion id).card := by
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset (Finset.biUnion_subset_biUnion_of_subset_left _ p.sub) (Finset.biUnion_subset_biUnion_of_subset_left _ p'.sub))
    · refine Finset.disjoint_left.2 fun v h1 h2 => ?_
      obtain ⟨A, hA, h1⟩ := mem_biU.1 h1
      obtain ⟨B, hB, h2⟩ := mem_biU.1 h2
      have hB' := hB
      rw [e2] at hB'
      obtain ⟨c1, c2⟩ := Finset.mem_sdiff.1 hB'
      exact c2 (p.closed A hA B (hT c1) ⟨fun e => c2 (e ▸ hA), v, h1, h2⟩)
  obtain ⟨i, hi⟩ := id ev1
  obtain ⟨j, hj⟩ := id ev2
  have p1 : 0 < C₁.card := by obtain ⟨A, hA, -⟩ := p.inh; exact Finset.card_pos.2 ⟨A, hA⟩
  have p2 : 0 < C₂.card := by obtain ⟨A, hA, -⟩ := p'.inh; exact Finset.card_pos.2 ⟨A, hA⟩
  have hO0 : O.card = 0 → ∀ D ∈ P, D ∈ N := fun h D hD => (mN D).2 ⟨hD, fun h1 => by
    have := (mO D).2 ⟨hD, h1⟩; rw [Finset.card_eq_zero.1 h] at this; simp at this⟩
  have hN3 : N.card ≤ 2 := by
    have := Finset.card_nsmul_le_sum N (fun D => (D.biUnion id).card) 10 fun D hD => by have := hN D hD; omega
    rw [smul_eq_mul] at this
    omega
  have hcases : N.card = 0 ∨ N.card = 1 ∨ N.card = 2 := by omega
  rcases hcases with e | e | e
  · have e' := Finset.card_eq_zero.1 e
    rw [e', Finset.sum_empty] at h30 hsum hTc
    exact E.parity hT p ev1 (Finset.card_eq_zero.1 (by omega))
  · obtain ⟨F, e'⟩ := Finset.card_eq_one.1 e
    have hFN : F ∈ N := by rw [e']; simp
    have t := hN F hFN
    have a := all F hFN
    rw [e', Finset.sum_singleton] at h30 hsum hTc
    have o0 : O.card = 0 := by omega
    have hall : ∀ D ∈ P, D = F := fun D hD => by have := hO0 o0 D hD; rwa [e', Finset.mem_singleton] at this
    have h1 := ((mN F).1 hFN).2
    rcases (by omega : C₁.card = 2 ∨ C₂.card = 2) with h2 | h2
    · exact E.two_one hs p hM h2 (hNP F hFN) h1 (by omega) (by omega) hall
    · exact E.swap.two_one hs p' hM' h2 (hNP F hFN) h1 (by omega) (by omega) hall
  · obtain ⟨F, J, hFJ, e'⟩ := Finset.card_eq_two.1 e
    have hFN : F ∈ N := by rw [e']; simp
    have hJN : J ∈ N := by rw [e']; simp
    have tF := hN F hFN
    have tJ := hN J hJN
    rw [e', Finset.sum_pair hFJ] at h30 hsum hTc
    have o0 : O.card = 0 := by omega
    exact E.two_two hs p hM (by omega) (hNP F hFN) (hNP J hJN) (by omega) (by omega) fun D hD => by
      have := hO0 o0 D hD; rw [e'] at this; simpa using this

/-- **`C` is connected.** -/
theorem connected (h1 : Inside h C) (h2 : Inside g C) {C₁ : Finset (Finset V)} (hC : C₁ ⊆ C) (hne : C₁.Nonempty) (hne' : C₁ ≠ C) :
    ∃ A ∈ C₁, ∃ B ∈ C, B ∉ C₁ ∧ ∃ v, v ∈ A ∧ v ∈ B := by
  by_contra! hcon
  have hT := Two.subC hs
  have ne2 : (C \ C₁).Nonempty := Finset.sdiff_nonempty.2 fun h => hne' (hC.antisymm h)
  have cl1 : ∀ A ∈ C₁, ∀ B ∈ C, (baseGraph V).Adj A B → B ∈ C₁ := fun A hA B hB ⟨_, v, v1, v2⟩ => by
    by_contra n; exact hcon A hA B hB n v v1 v2
  have cl2 : ∀ A ∈ C \ C₁, ∀ B ∈ C, (baseGraph V).Adj A B → B ∈ C \ C₁ := fun A hA B hB hAB => by
    obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hA
    exact Finset.mem_sdiff.2 ⟨hB, fun h => a2 (cl1 B h A a1 hAB.symm)⟩
  have toC : ∀ A ∈ C, ∀ B ∈ T, (baseGraph V).Adj A B → B ∈ C := fun A hA B hB ⟨n, v, v1, v2⟩ => by
    rcases Two.cases_mem hs hB with ⟨D, hD, h⟩ | h
    · exact (Two.disjC hs hD h hA v2 v1).elim
    · exact h
  obtain ⟨m, hm⟩ := hs.matched
  have mat : ∀ C' ⊆ C, (∀ A ∈ C', ∀ B ∈ C, (baseGraph V).Adj A B → B ∈ C') → Matchable (baseGraph V) C' := fun C' hC' cl =>
    ⟨m, fun B hB => by obtain ⟨a, b, d⟩ := hm B (hC' hB); exact ⟨cl B hB _ a b, b, d⟩⟩
  -- a ray inside `C` is inside one of the two and in no base of the other
  have side : ∀ {u}, Inside u C → (Inside u C₁ ∧ ∀ A ∈ C \ C₁, u ∉ A) ∨ (Inside u (C \ C₁) ∧ ∀ A ∈ C₁, u ∉ A) := fun {u} ⟨A, hA, B, hB, n, k1, k2⟩ => by
    by_cases a : A ∈ C₁
    · have hi : Inside u C₁ := ⟨A, a, B, cl1 A a B hB ⟨n, u, k1, k2⟩, n, k1, k2⟩
      exact Or.inl ⟨hi, fun X hX => E.inside_only (hC.trans hT) hi (hT (Finset.mem_sdiff.1 hX).1) (Finset.mem_sdiff.1 hX).2⟩
    · have a' := Finset.mem_sdiff.2 ⟨hA, a⟩
      have hi : Inside u (C \ C₁) := ⟨A, a', B, cl2 A a' B hB ⟨n, u, k1, k2⟩, n, k1, k2⟩
      exact Or.inr ⟨hi, fun X hX => E.inside_only (Finset.sdiff_subset.trans hT) hi (hT (hC hX)) fun h => (Finset.mem_sdiff.1 h).2 hX⟩
  have no : ∀ {C' : Finset (Finset V)} {u}, (∀ A ∈ C', u ∉ A) → ¬Inside u C' := fun h ⟨A, hA, _, _, _, k, _⟩ => h A hA k
  have pc : ∀ {u w} C', C' ⊆ C → (∀ A ∈ C', ∀ B ∈ C, (baseGraph V).Adj A B → B ∈ C') → Inside u C' → (∀ A ∈ C', w ∉ A) → Piece T C C' u w := fun C' hC' cl hi hw =>
    ⟨hC', fun A hA B hB hAB => cl A hA B (toC A (hC' hA) B hB hAB) hAB, mat C' hC' cl, hi, hw⟩
  rcases side h1 with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases side h2 with ⟨b, b'⟩ | ⟨b, b'⟩
  · exact E.no_piece hs Finset.sdiff_subset ne2 cl2 (no a') (no b')
  · exact E.no_split hs (pc C₁ hC cl1 a b') (pc _ Finset.sdiff_subset cl2 b a') rfl
  · exact E.swap.no_split hs (pc C₁ hC cl1 b a') (pc _ Finset.sdiff_subset cl2 a b') rfl
  · exact E.no_piece hs hC hne cl1 (no a') (no b')

end Least

end SharedPair
