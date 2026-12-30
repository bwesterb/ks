import ThreeExtraEnds.Pentagon
import ThreeExtraEnds.RowE0
import ThreeExtraEnds.RowE1
import ThreeExtraEnds.RowE2

/-!
# Two parts of five bases and three single bases

`h` and `g` in different parts (`Loose.split_fives`).  Tools: `prescribe` (041e, 025b: seven bases with one ray given), `ends` (the five rays
of the two bases through `h`), `Rows.use` (a row for given points).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds
open NoFourfold (NoSquare)

namespace ThreeExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g p q : V}
variable {P : Finset (Finset (Finset V))} {F J : Finset (Finset V)}

/-- **A row for given points `f 0, …, f (n-1)`.** -/
theorem Rows.use (hG : NoSquare G) {sh : Rows.Shape} (hch : ∀ g, Rows.Gr sh g → Rows.Sol sh g) (f : ℕ → V)
    (inj : ∀ a < sh.n, ∀ b < sh.n, f a = f b → a = b) (hB : ∀ c ∈ sh.B, Rows.ca c < sh.n ∧ Rows.cb c < sh.n ∧ G.Adj (f (Rows.ca c)) (f (Rows.cb c)))
    (hX : ∀ m ∈ sh.X, ∀ a < sh.n, Rows.isIn m a = false → ∀ x < sh.n, ∀ y < sh.n, ∀ z < sh.n, Rows.isIn m x = true → Rows.isIn m y = true →
      Rows.isIn m z = true → x ≠ y → x ≠ z → y ≠ z → G.Adj (f a) (f x) → G.Adj (f a) (f y) → ¬G.Adj (f a) (f z)) (hL : ∀ l ∈ sh.L, l.2 ≤ sh.n) :
    ∃ c : Set V, Ind G c ∧ (∀ v ∈ c, ∃ l ∈ sh.L, ∃ a, l.1 ≤ a ∧ a < l.2 ∧ f a = v) ∧ ∀ l ∈ sh.L, ∃ a, l.1 ≤ a ∧ a < l.2 ∧ f a ∈ c := by
  let g : ℕ → ℕ → Prop := fun a b => a < sh.n ∧ b < sh.n ∧ G.Adj (f a) (f b)
  have hg : Rows.Gr sh g := ⟨fun a b h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun a h => h.2.2.ne rfl, fun a b h => h.1, fun a b c d n1 n2 h1 h2 h3 h4 => by
      rcases hG _ _ _ _ h1.2.2 h2.2.2 h3.2.2 h4.2.2 with h | h
      · exact n1 (inj _ h1.1 _ h2.2.1 h)
      · exact n2 (inj _ h1.2.1 _ h3.2.1 h), hB, fun m hm a ha x y z hx hy hz n1 n2 n3 g1 g2 g3 =>
    hX m hm a g1.1 ha x g1.2.1 y g2.2.1 z g3.2.1 hx hy hz n1 n2 n3 g1.2.2 g2.2.2 g3.2.2⟩
  obtain ⟨s, s1, s2⟩ := hch g hg
  refine ⟨{v | ∃ l ∈ sh.L, ∃ a, l.1 ≤ a ∧ a < l.2 ∧ s a ∧ f a = v}, ?_, ?_, fun l hl => ?_⟩
  · rintro _ ⟨l, hl, a, a1, a2, a3, rfl⟩ _ ⟨l', hl', b, b1, b2, b3, rfl⟩ hab
    exact s1 a b a3 b3 ⟨a2.trans_le (hL l hl), b2.trans_le (hL l' hl'), hab⟩
  · rintro _ ⟨l, hl, a, a1, a2, a3, rfl⟩
    exact ⟨l, hl, a, a1, a2, rfl⟩
  · obtain ⟨a, a1, a2⟩ := s2 l hl
    rw [Rows.isIn_iff] at a1
    exact ⟨a, a1.1, a1.2, l, hl, a, a1.1, a1.2, a2, rfl⟩

theorem inj_of_nodup {l : List V} (hl : l.Nodup) (d : V) : ∀ a < l.length, ∀ b < l.length, l.getD a d = l.getD b d → a = b := fun a ha b hb e => by
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at e
  exact (List.Nodup.getElem_inj_iff hl).1 e

/-- A clique of three from one member. -/
theorem Cl.list {K : Finset V} (hK : Cl G K) {a : V} (ha : a ∈ K) : ∃ b c, b ∈ K ∧ c ∈ K ∧ [a, b, c].Nodup ∧ (∀ v ∈ K, v = a ∨ v = b ∨ v = c) ∧
    G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  obtain ⟨b, hb, n⟩ := Finset.exists_mem_ne (by rw [hK.1]; norm_num : 1 < K.card) a
  obtain ⟨c, hc, n1, n2, hall⟩ := third hK.1 ha hb n.symm
  refine ⟨b, c, hb, hc, by simp [n.symm, n1.symm, n2.symm], fun v hv => ?_, hK.2 a ha b hb n.symm, hK.2 a ha c hc n1.symm, hK.2 b hb c hc n2.symm⟩
  have := hall v hv; tauto

/-- A clique of three from two members. -/
theorem Cl.list2 {K : Finset V} (hK : Cl G K) {a b : V} (ha : a ∈ K) (hb : b ∈ K) (n : a ≠ b) : ∃ c, c ∈ K ∧ [a, b, c].Nodup ∧ (∀ v ∈ K, v = a ∨ v = b ∨ v = c) ∧
    G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  obtain ⟨c, hc, n1, n2, hall⟩ := third hK.1 ha hb n
  refine ⟨c, hc, by simp [n, n1.symm, n2.symm], fun v hv => ?_, hK.2 a ha b hb n, hK.2 a ha c hc n1.symm, hK.2 b hb c hc n2.symm⟩
  have := hall v hv; tauto

/-- The rays of the two bases through `u`. -/
theorem Two.ends {C : Finset (Finset V)} (E : Two G T h g p q) (hs : Strict (baseGraph V) T ∅ P C) (hF : F ∈ P) (hF5 : F.card = 5 ∧ (bd F).card = 5) {u : V} (hu : Inside u F) :
    ∃ a b x y, [a, b, u, x, y].Nodup ∧ (∀ v ∈ [a, b, u, x, y], v ∈ F.biUnion id) ∧ Two.Safe u F a ∧ Two.Safe u F b ∧
      G.Adj a u ∧ G.Adj b u ∧ G.Adj a x ∧ G.Adj b y ∧ G.Adj u x ∧ G.Adj u y := by
  have hT := Two.subD hs hF
  obtain ⟨A₁, h1, A₂, h2, n, k1, k2⟩ := hu
  obtain ⟨a, a1, a2⟩ := E.one_each hs hF hF5 A₁ h1
  obtain ⟨b, b1, b2⟩ := E.one_each hs hF hF5 A₂ h2
  have au : a ≠ u := fun e => n (a2.2 _ h1 _ h2 a1 (e ▸ k2))
  have bu : b ≠ u := fun e => n (b2.2 _ h1 _ h2 (e ▸ k1) b1)
  have aA : a ∉ A₂ := fun h => n (a2.2 _ h1 _ h2 a1 h)
  have bA : b ∉ A₁ := fun h => n (b2.2 _ h1 _ h2 h b1)
  obtain ⟨x, hx, x1, x2, -⟩ := third (E.three A₁ (hT h1)) a1 k1 au
  obtain ⟨y, hy, y1, y2, -⟩ := third (E.three A₂ (hT h2)) b1 k2 bu
  have xA : x ∉ A₂ := fun h => x2 (E.one_ray' (hT h1) (hT h2) n hx h k1 k2)
  have c1 := E.clique A₁ (hT h1)
  have c2 := E.clique A₂ (hT h2)
  refine ⟨a, b, x, y, ?_, ?_, ⟨a2, A₁, h1, a1, E.safe_end hs hF h1 k1⟩, ⟨b2, A₂, h2, b1, E.safe_end hs hF h2 k2⟩, c1 a a1 u k1 au, c2 b b1 u k2 bu,
    c1 a a1 x hx x1.symm, c2 b b1 y hy y1.symm, c1 u k1 x hx x2.symm, c2 u k2 y hy y2.symm⟩
  · have e1 : a ≠ b := fun e => aA (e ▸ b1)
    have e2 : a ≠ y := fun e => aA (e ▸ hy)
    have e3 : b ≠ x := fun e => bA (e ▸ hx)
    have e4 : x ≠ y := fun e => xA (e ▸ hy)
    simp [e1, au, x1.symm, e2, bu, e3, y1.symm, x2.symm, y2.symm, e4]
  · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    exacts [mem_biU.2 ⟨_, h1, a1⟩, mem_biU.2 ⟨_, h2, b1⟩, mem_biU.2 ⟨_, h1, k1⟩, mem_biU.2 ⟨_, h1, hx⟩, mem_biU.2 ⟨_, h2, hy⟩]

namespace Loose
variable (L : Loose G T h g p q P F J)
include L

/-- **From boundary rays at bases with a suitable matching.** -/
theorem finR {c : Set V} (hc : Ind G c) (hf : ∃ u ∈ c, SafeR (Ok h g p q c) F u) (hj : ∃ u ∈ c, SafeR (Ok h g p q c) J u)
    (hm : ∀ D ∈ P, D ≠ F → D ≠ J → ∃ v ∈ bd D, v ∈ c) : False := by
  refine L.min.bad (L.two.close L.strict hc (fun D hD => ?_) (Done.full (by simp)))
  by_cases a : D = F
  · subst a; obtain ⟨u, u1, u2, A, hA, huA, hM⟩ := hf; exact Done.bd u2 u1 hA huA hM
  by_cases b : D = J
  · subst b; obtain ⟨u, u1, u2, A, hA, huA, hM⟩ := hj; exact Done.bd u2 u1 hA huA hM
  · obtain ⟨v, v1, v2⟩ := hm D hD a b
    exact L.two.done_of L.strict hD (mem_bd.1 v1) v2 (fun _ => (L.not_in hD).1 a) fun _ => (L.not_in hD).2 b

theorem okF (n : F ≠ J) {c : Set V} {u : V} (hu : IsBoundary F u) (hp : p ∈ c → Two.Safe h F u) : SafeR (Ok h g p q c) F u := by
  have inF := fun {A} (hA : A ∈ F) {m : Finset V → Finset V} {R : V → Prop} (hm : ∀ B ∈ F.erase A, m B ∈ F.erase A ∧ (Use R).Adj B (m B) ∧ m (m B) = B)
      (hR : ∀ v, R v → v ≠ g → Ok h g p q c v) => (show Matchable (Use (Ok h g p q c)) (F.erase A) from ⟨m, fun B hB => by
    obtain ⟨h3, ⟨h4, w, h5, h6, h7⟩, h8⟩ := hm B hB
    exact ⟨h3, ⟨h4, w, hR w h5 fun e => (L.not_in L.hF).2 n ⟨B, Finset.mem_of_mem_erase hB, m B, Finset.mem_of_mem_erase h3, h4, e ▸ h6, e ▸ h7⟩, h6, h7⟩, h8⟩⟩)
  by_cases hpc : p ∈ c
  · obtain ⟨-, A, hA, huA, m, hm⟩ := hp hpc
    exact ⟨hu, A, hA, huA, inF hA hm fun v h1 h2 => ⟨fun _ => h1, fun _ => h2⟩⟩
  · obtain ⟨A, hA, huA⟩ := hu.1
    obtain ⟨m, hm⟩ := matchable_use (R := fun _ => True) (L.strict.critical F L.hF A hA) fun v hv => absurd trivial hv
    exact ⟨hu, A, hA, huA, inF hA hm fun v h1 h2 => ⟨fun e => absurd e hpc, fun _ => h2⟩⟩

/-- **Seven bases with a given boundary ray `z` of another part.** -/
theorem prescribe {K : Finset (Finset V)} (hK : K ∈ P) (nK : K ≠ F) {W : Finset (Finset V)} (hW : W ⊆ F) (hW4 : W.card ≤ 4)
    {O : Finset (Finset (Finset V))} (hO : ∀ D ∈ O, D ∈ P ∧ D ≠ F ∧ D ≠ K ∧ D.card = 1) (hO3 : O.card ≤ 3) {z : V} (hz : IsBoundary K z) :
    ∃ c : Set V, Ind G c ∧ z ∈ c ∧ (∀ v ∈ c, v = z ∨ (∃ A ∈ W, v ∈ A) ∨ ∃ D ∈ O, v ∈ bd D) ∧ (∀ A ∈ W, ∃ v ∈ A, v ∈ c) ∧ ∀ D ∈ O, ∃ v ∈ bd D, v ∈ c := by
  have hs := L.strict
  obtain ⟨A₀, hA0, hzA⟩ := hz.1
  have hc1 : (O.biUnion id).card ≤ 3 := Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul O (fun D => (id D).card) 1 fun D hD => (hO D hD).2.2.2.le).trans
    (by rw [smul_eq_mul]; omega))
  obtain ⟨c, hc, hzc, hm⟩ := L.two.fixed (W ∪ O.biUnion id) (fun A hA => by
    rcases Finset.mem_union.1 hA with hA | hA
    · exact Two.subD hs L.hF (hW hA)
    · obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA; exact Two.subD hs (hO D hD).1 hA) z (fun A hA hzA' => by
    rcases Finset.mem_union.1 hA with hA | hA
    · exact nK (L.two.disj hs hK L.hF hA0 (hW hA) hzA hzA')
    · obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
      exact (hO D hD).2.2.1 (L.two.disj hs (hO D hD).1 hK hA hA0 hzA' hzA)) ((Finset.card_union_le _ _).trans (by omega))
  have hb : ∀ D ∈ O, ∃ v ∈ bd D, v ∈ c := fun D hD => by
    obtain ⟨v, v1, v2⟩ := L.two.bd_of hs (hO D hD).1 hc fun A hA => hm A (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨D, hD, hA⟩))
    exact ⟨v, mem_bd.2 v1, v2⟩
  refine ⟨{v | v ∈ c ∧ (v = z ∨ (∃ A ∈ W, v ∈ A) ∨ ∃ D ∈ O, v ∈ bd D)}, fun a ha b hb => hc a ha.1 b hb.1, ⟨hzc, Or.inl rfl⟩, fun v hv => hv.2,
    fun A hA => ?_, fun D hD => ?_⟩
  · obtain ⟨v, v1, v2⟩ := hm A (Finset.mem_union_left _ hA); exact ⟨v, v1, v2, Or.inr (Or.inl ⟨A, hA, v1⟩)⟩
  · obtain ⟨v, v1, v2⟩ := hb D hD; exact ⟨v, v1, v2, Or.inr (Or.inr ⟨D, hD, v1⟩)⟩

/-- A private ray in a base of a part is a boundary ray of it. -/
theorem priv {v : V} (hv : ¬IsShared T v) {D : Finset (Finset V)} (hD : D ∈ P) {A : Finset V} (hA : A ∈ D) (hvA : v ∈ A) : v ∈ bd D :=
  mem_bd.2 ⟨⟨A, hA, hvA⟩, fun B hB B' hB' b b' => by
    by_contra n; exact hv ⟨B, Two.subD L.strict hD hB, B', Two.subD L.strict hD hB', n, b, b'⟩⟩

section Split
variable (n : F ≠ J) (hF5 : F.card = 5 ∧ (bd F).card = 5) (hJ5 : J.card = 5 ∧ (bd J).card = 5) (hO : ∀ D ∈ (P.erase F).erase J, D.card = 1)
  (h3 : ((P.erase F).erase J).card = 3)
include n hF5 hJ5 hO h3

omit L n hF5 hJ5 hO h3 in
theorem mem_O {D : Finset (Finset V)} : D ∈ (P.erase F).erase J ↔ D ∈ P ∧ D ≠ F ∧ D ≠ J := by simp only [Finset.mem_erase]; tauto

theorem conf : ∃ (X : Fin 3 → Finset (Finset V)) (B : Fin 3 → Finset V), (∀ i, X i ∈ (P.erase F).erase J ∧ B i = bd (X i) ∧ B i ∈ T) ∧
    (∀ D ∈ (P.erase F).erase J, ∃ i, D = X i) ∧ FiveFive.Config G (bd F) (bd J) B := by
  obtain ⟨X, B, -, hX, hbB, hPX, conf⟩ := L.two.config L.strict L.hF L.hJ n hF5 hJ5 (fun D hD n1 n2 => hO D (mem_O.2 ⟨hD, n1, n2⟩)) h3
  refine ⟨X, B, fun i => ⟨mem_O.2 ⟨(hX i).1, (hX i).2.1, (hX i).2.2.1⟩, ?_, (hX i).2.2.2.2⟩, fun D hD => ?_, conf⟩
  · ext v; rw [mem_bd]; refine ⟨hbB i v, fun hv => ?_⟩
    obtain ⟨A, hA, hvA⟩ := hv.1
    rw [(hX i).2.2.2.1, Finset.mem_singleton] at hA; exact hA ▸ hvA
  · obtain ⟨d1, d2, d3⟩ := mem_O.1 hD
    exact ((hPX D d1).resolve_left d2).resolve_left d3

/-- `p` a boundary ray of `J`, or `F` and `J` are fine anyway; `q` in no single base. -/
theorem split_pJ (hp : p ∈ bd J) (hq : ∀ D ∈ (P.erase F).erase J, q ∉ bd D) : False := by
  have hF := L.hF
  have hpb := mem_bd.1 hp
  have hO' : ∀ D ∈ (P.erase F).erase J, D ∈ P ∧ D ≠ F ∧ D ≠ J ∧ D.card = 1 := fun D hD => by
    obtain ⟨a, b, c⟩ := mem_O.1 hD; exact ⟨a, b, c, hO D hD⟩
  have dFJ := Finset.disjoint_left.1 (L.pdisj hF L.hJ n)
  -- the set for a base `U` of `F` that is not safe
  have go : ∀ U ∈ F, ¬Matchable (Use (· ≠ h)) (F.erase U) → (q ∈ bd F → q ∈ U) → False := fun U hU hUn hqU => by
    obtain ⟨c, c1, c2, c3, c4, c5⟩ := L.prescribe L.hJ n.symm (Finset.erase_subset U F) (by rw [Finset.card_erase_of_mem hU, hF5.1]) hO' h3.le hpb
    have hhc : h ∉ c := fun hh => c1 h hh p c2 L.two.adj_h
    obtain ⟨u, u1, u2⟩ := L.two.safe_in L.strict hF hF5.1 L.inh hUn c1 hhc c4
    refine L.finR c1 ⟨u, u1, L.okF n u2.1 fun _ => u2⟩ ⟨p, c2, ?_⟩ fun D hD n1 n2 => c5 D (mem_O.2 ⟨hD, n1, n2⟩)
    have hqs : q ∈ c → Two.Safe g J p := fun hqc => by
      rcases c3 q hqc with e | ⟨A, hA, hqA⟩ | ⟨D, hD, hqD⟩
      · exact e ▸ L.two.swap.safe_z L.strict L.hJ hJ5.1 L.two.adj_g L.two.away_g (e ▸ hpb)
      · obtain ⟨a1, a2⟩ := Finset.mem_erase.1 hA
        have hqF := L.priv L.two.priv_q hF a2 hqA
        exact absurd ((mem_bd.1 hqF).2 A a2 U hU hqA (hqU hqF)) a1
      · exact absurd hqD (hq D hD)
    have := L.swap.okF n.symm hpb hqs
    unfold Ok at this ⊢; simpa only [and_comm] using this
  by_cases hqF : q ∈ bd F
  · obtain ⟨A, hA, hqA⟩ := (mem_bd.1 hqF).1
    by_cases hsafe : Matchable (Use (· ≠ h)) (F.erase A)
    · -- prescribe `q`
      obtain ⟨U, hU, hUn⟩ := L.two.swap.nonsafe L.strict L.hJ hJ5 L.ing
      have hO'' : ∀ D ∈ (P.erase F).erase J, D ∈ P ∧ D ≠ J ∧ D ≠ F ∧ D.card = 1 := fun D hD => by
        obtain ⟨a, b, c, d⟩ := hO' D hD; exact ⟨a, c, b, d⟩
      obtain ⟨c, c1, c2, c3, c4, c5⟩ := L.swap.prescribe hF n (Finset.erase_subset U J) (by rw [Finset.card_erase_of_mem hU, hJ5.1]) hO'' h3.le (mem_bd.1 hqF)
      have hgc : g ∉ c := fun hh => c1 g hh q c2 L.two.adj_g
      obtain ⟨u, u1, u2⟩ := L.two.swap.safe_in L.strict L.hJ hJ5.1 L.ing hUn c1 hgc c4
      refine L.finR c1 ⟨q, c2, L.okF n (mem_bd.1 hqF) fun _ => ⟨mem_bd.1 hqF, A, hA, hqA, hsafe⟩⟩ ⟨u, u1, ?_⟩ fun D hD n1 n2 => c5 D (mem_O.2 ⟨hD, n1, n2⟩)
      have := L.swap.okF (c := c) n.symm u2.1 fun _ => u2
      unfold Ok at this ⊢; simpa only [and_comm] using this
    · exact go A hA hsafe fun _ => hqA
  · obtain ⟨U, hU, hUn⟩ := L.two.nonsafe L.strict hF hF5 L.inh
    exact go U hU hUn fun h => absurd h hqF

/-- `p` in a single base, `q` in none. -/
theorem split_pB {K : Finset (Finset V)} (hK : K ∈ (P.erase F).erase J) (hp : p ∈ bd K) (hq : ∀ D ∈ (P.erase F).erase J, q ∉ bd D) : False := by
  have hF := L.hF
  obtain ⟨X, B, hX, hall, conf⟩ := L.conf n hF5 hJ5 hO h3
  obtain ⟨i, rfl⟩ := hall K hK
  rw [← (hX i).2.1] at hp
  obtain ⟨A₁, hA1, A₂, hA2, n', k1, k2⟩ := id L.inh
  obtain ⟨u₀, hu0, hb0⟩ := L.two.one_each L.strict hF hF5 A₁ hA1
  obtain ⟨u₁, hu1, hb1⟩ := L.two.one_each L.strict hF hF5 A₂ hA2
  obtain ⟨u, hu, v, hv, huv, hsol⟩ := exists_choice_two conf (p₀ := u₀) (p₁ := u₁)
    (fun e => n' (hb0.2 _ hA1 _ hA2 hu0 (e ▸ hu1))) (mem_bd.2 hb0) (mem_bd.2 hb1) (i₀ := i)
    (L.two.far L.strict hF L.inh L.two.adj_h L.two.away_h (hX i).2.2 hp hA1 k1 hu0 hb0) (L.two.far L.strict hF L.inh L.two.adj_h L.two.away_h (hX i).2.2 hp hA2 k2 hu1 hb1)
  obtain ⟨c, hc, huc, hvc, hcc, hBc⟩ := Two.of_solved huv hsol
  have hS : Two.Safe h F u := by
    rcases hu with rfl | rfl
    · exact ⟨hb0, A₁, hA1, hu0, L.two.safe_end L.strict hF hA1 k1⟩
    · exact ⟨hb1, A₂, hA2, hu1, L.two.safe_end L.strict hF hA2 k2⟩
  by_cases e : u = q
  · -- `q` is safe for `h`: prescribe it
    subst e
    obtain ⟨U, hU, hUn⟩ := L.two.swap.nonsafe L.strict L.hJ hJ5 L.ing
    have hO'' : ∀ D ∈ (P.erase F).erase J, D ∈ P ∧ D ≠ J ∧ D ≠ F ∧ D.card = 1 := fun D hD => by
      obtain ⟨a, b, c⟩ := mem_O.1 hD; exact ⟨a, c, b, hO D hD⟩
    obtain ⟨c, c1, c2, c3, c4, c5⟩ := L.swap.prescribe hF n (Finset.erase_subset U J) (by rw [Finset.card_erase_of_mem hU, hJ5.1]) hO'' h3.le hS.1
    have hgc : g ∉ c := fun hh => c1 g hh u c2 L.two.adj_g
    obtain ⟨w, w1, w2⟩ := L.two.swap.safe_in L.strict L.hJ hJ5.1 L.ing hUn c1 hgc c4
    refine L.finR c1 ⟨u, c2, L.okF n hS.1 fun _ => hS⟩ ⟨w, w1, ?_⟩ fun D hD n1 n2 => c5 D (mem_O.2 ⟨hD, n1, n2⟩)
    have := L.swap.okF (c := c) n.symm w2.1 fun _ => w2
    unfold Ok at this ⊢; simpa only [and_comm] using this
  · refine L.finR hc ⟨u, huc, L.okF n hS.1 fun _ => hS⟩ ⟨v, hvc, ?_⟩ fun D hD n1 n2 => ?_
    · have hqs : q ∈ c → Two.Safe g J v := fun hqc => by
        rcases hcc q hqc with e' | e' | ⟨j, hj⟩
        · exact absurd e'.symm e
        · exact e' ▸ L.two.swap.safe_z L.strict L.hJ hJ5.1 L.two.adj_g L.two.away_g (e' ▸ mem_bd.1 hv)
        · exact absurd ((hX j).2.1 ▸ hj) (hq _ (hX j).1)
      have := L.swap.okF (c := c) n.symm (mem_bd.1 hv) hqs
      unfold Ok at this ⊢; simpa only [and_comm] using this
    · obtain ⟨j, rfl⟩ := hall D (mem_O.2 ⟨hD, n1, n2⟩)
      obtain ⟨a, a1, a2⟩ := hBc j
      exact ⟨a, (hX j).2.1 ▸ a1, a2⟩

/-- `p` and `q` harmless. -/
theorem split_none (hp : p ∉ bd J) (hq : q ∉ bd F) (hp' : ∀ D ∈ (P.erase F).erase J, p ∉ bd D) (hq' : ∀ D ∈ (P.erase F).erase J, q ∉ bd D) : False := by
  obtain ⟨X, B, hX, hall, conf⟩ := L.conf n hF5 hJ5 hO h3
  obtain ⟨u, hu, v, hv, huv, hsol⟩ := conf.exists_choice
  obtain ⟨c, hc, huc, hvc, hcc, hBc⟩ := Two.of_solved huv hsol
  refine L.finR hc ⟨u, huc, L.okF n (mem_bd.1 hu) fun hpc => ?_⟩ ⟨v, hvc, ?_⟩ fun D hD n1 n2 => ?_
  · rcases hcc p hpc with e | e | ⟨j, hj⟩
    · exact e ▸ L.two.safe_z L.strict L.hF hF5.1 L.two.adj_h L.two.away_h (e ▸ mem_bd.1 hu)
    · exact absurd (e ▸ hv) hp
    · exact absurd ((hX j).2.1 ▸ hj) (hp' _ (hX j).1)
  · have hqs : q ∈ c → Two.Safe g J v := fun hqc => by
      rcases hcc q hqc with e | e | ⟨j, hj⟩
      · exact absurd (e ▸ hu) hq
      · exact e ▸ L.two.swap.safe_z L.strict L.hJ hJ5.1 L.two.adj_g L.two.away_g (e ▸ mem_bd.1 hv)
      · exact absurd ((hX j).2.1 ▸ hj) (hq' _ (hX j).1)
    have := L.swap.okF (c := c) n.symm (mem_bd.1 hv) hqs
    unfold Ok at this ⊢; simpa only [and_comm] using this
  · obtain ⟨j, rfl⟩ := hall D (mem_O.2 ⟨hD, n1, n2⟩)
    obtain ⟨a, a1, a2⟩ := hBc j
    exact ⟨a, (hX j).2.1 ▸ a1, a2⟩

end Split

end Loose

end ThreeExtraEnds
