import FourBlockers.Delete
import FourBlockers.Count
import Turns.Rays

/-!
# The graph of the centres of a family of ten bases

The vertices are the ten bases, the edges the centres (rays in two bases).  `exists_named`: up to the names of the bases it is one of the graphs of `Graph.lean`.
`Named`: the names, with the number `M` of the graph; `ends v`: the two bases of the centre `v`.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace FourBlockers

open ThreeForced
open EndPrices
open SharedWinner (basesAt)
open EndpointCaps (Sh mem_Sh)
open ManyMates (Tri)

variable {W : Type} [Fintype W] {y : W → E}

local notation "𝔾" => orthGraph y

/-- Ten names for the bases, such that the graph of the centres is `M`. -/
structure Named (y : W → E) (M : ℕ) (p : Fin 10 → Finset W) : Prop where
  mem : ∀ i, p i ∈ bases (orthGraph y)
  inj : Function.Injective p
  onto : ∀ t ∈ bases (orthGraph y), ∃ i, p i = t
  adj_iff : ∀ i j : Fin 10, adj M i j = true ↔ i ≠ j ∧ ∃ v, v ∈ p i ∧ v ∈ p j

theorem one_common (S : Bounded y 10) {s t : Finset W} (hs : s ∈ bases 𝔾) (ht : t ∈ bases 𝔾) (hst : s ≠ t) {a b : W} (as : a ∈ s) (at' : a ∈ t) (bs : b ∈ s)
    (bt : b ∈ t) : a = b :=
  Finset.card_le_one.1 (TurnsHarmonic.inter_le S.rays (mem_bases.1 hs) (mem_bases.1 ht) hst) a (Finset.mem_inter.2 ⟨as, at'⟩) b (Finset.mem_inter.2 ⟨bs, bt⟩)

theorem shared_of {s t : Finset W} (hs : s ∈ bases 𝔾) (ht : t ∈ bases 𝔾) (hst : s ≠ t) {a : W} (as : a ∈ s) (at' : a ∈ t) : a ∈ Sh 𝔾 :=
  mem_Sh.2 (Finset.one_lt_card.2 ⟨s, mem_basesAt.2 ⟨hs, as⟩, t, mem_basesAt.2 ⟨ht, at'⟩, hst⟩)

/-- A ray in three bases, two of them equal. -/
theorem three_bases (S : Bounded y 10) {r s t : Finset W} (hr : r ∈ bases 𝔾) (hs : s ∈ bases 𝔾) (ht : t ∈ bases 𝔾) (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t) {a : W}
    (ar : a ∈ r) (as : a ∈ s) (at' : a ∈ t) : False := by
  rcases two_bases S.flat hs ht st as at' hr ar with h | h
  exacts [rs h, rt h]

/-- **The names exist.** -/
theorem exists_named (S : Bounded y 10) (hw : (Sh 𝔾).card ≤ 7) : ∃ k ≤ 7, ∃ G ∈ graphs k, ∃ p, Named y G.1 p := by
  let q : Fin 10 ≃ {t // t ∈ bases 𝔾} := (Finset.equivFinOfCardEq S.card).symm
  have qi : ∀ {i j}, i ≠ j → (q i).1 ≠ (q j).1 := fun h h' => h (q.injective (Subtype.ext h'))
  let G : SimpleGraph (Fin 10) :=
    { Adj := fun i j => i ≠ j ∧ ∃ v, v ∈ (q i).1 ∧ v ∈ (q j).1
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ k => ⟨k.2, k.1⟩⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have thr : ∀ {i j k : Fin 10} {a : W}, i ≠ j → i ≠ k → j ≠ k → a ∈ (q i).1 → a ∈ (q j).1 → a ∈ (q k).1 → False := fun h1 h2 h3 =>
    three_bases S (q _).2 (q _).2 (q _).2 (qi h1) (qi h2) (qi h3)
  have g : Good G := by
    refine ⟨?_, ?_, ?_⟩
    · rintro v a b c d ⟨na, ra, a1, a2⟩ ⟨nb, rb, b1, b2⟩ ⟨nc, rc, c1, c2⟩ ⟨nd, rd, d1, d2⟩
      have key : ∀ {i j : Fin 10} {r : W}, v ≠ i → v ≠ j → r ∈ (q v).1 → r ∈ (q i).1 → r ∈ (q j).1 → i = j := fun h1 h2 h3 h4 h5 => by
        by_contra h; exact thr h1 h2 h h3 h4 h5
      by_contra hcon
      push Not at hcon
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hcon
      have m1 : ra ≠ rb := fun h => n1 (key na nb a1 a2 (h ▸ b2))
      have m2 : ra ≠ rc := fun h => n2 (key na nc a1 a2 (h ▸ c2))
      have m3 : ra ≠ rd := fun h => n3 (key na nd a1 a2 (h ▸ d2))
      have m4 : rb ≠ rc := fun h => n4 (key nb nc b1 b2 (h ▸ c2))
      have m5 : rb ≠ rd := fun h => n5 (key nb nd b1 b2 (h ▸ d2))
      have m6 : rc ≠ rd := fun h => n6 (key nc nd c1 c2 (h ▸ d2))
      have h1 : ({ra, rb, rc, rd} : Finset W) ⊆ (q v).1 := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> assumption
      have h2 := Finset.card_le_card h1
      rw [(mem_bases.1 (q v).2).card_eq] at h2
      have h3 : ({ra, rb, rc, rd} : Finset W).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [m1, m2, m3]), Finset.card_insert_of_notMem (by simp [m4, m5]), Finset.card_pair m6]
      omega
    · rintro a b c ⟨n1, r, r1, r2⟩ ⟨n2, s, s1, s2⟩ ⟨n3, t, t1, t2⟩
      have m1 : r ≠ s := fun h => thr n1 n3.symm n2 r1 r2 (h ▸ s2)
      have m2 : r ≠ t := fun h => thr n1 n3.symm n2 r1 r2 (h ▸ t1)
      have m3 : s ≠ t := fun h => thr n1 n3.symm n2 (h ▸ t2) s1 s2
      have hb := base_of (adj_of (q b).2 r2 s1 m1) (adj_of (q a).2 r1 t2 m2) (adj_of (q c).2 s2 t1 m3)
      have e1 : ({r, s, t} : Finset W) = (q a).1 := by
        by_contra h; exact m2 (one_common S hb (q a).2 h (by simp) r1 (by simp) t2)
      have e2 : ({r, s, t} : Finset W) = (q b).1 := by
        by_contra h; exact m1 (one_common S hb (q b).2 h (by simp) r2 (by simp) s1)
      exact qi n1 (e1.symm.trans e2)
    · rintro a b c d hac hbd ⟨n1, r, r1, r2⟩ ⟨n2, s, s1, s2⟩ ⟨n3, t, t1, t2⟩ ⟨n4, u, u1, u2⟩
      have m1 : r ≠ s := fun h => thr n1 hac n2 r1 r2 (h ▸ s2)
      have m2 : s ≠ t := fun h => thr n2 hbd n3 s1 s2 (h ▸ t2)
      have m3 : t ≠ u := fun h => thr n3 hac.symm n4 t1 t2 (h ▸ u2)
      have m4 : u ≠ r := fun h => thr n4 hbd.symm n1 u1 u2 (h ▸ r2)
      have m5 : r ≠ t := fun h => thr n1 hac n2 r1 r2 (h ▸ t1)
      have m6 : s ≠ u := fun h => thr n2 hbd n3 s1 s2 (h ▸ u1)
      exact S.sq r t s u m5 m6 (adj_of (q b).2 r2 s1 m1) (adj_of (q a).2 r1 u2 m4.symm) (adj_of (q c).2 t1 s2 m2.symm) (adj_of (q d).2 t2 u1 m3)
  -- not more edges than centres
  have hc : G.edgeFinset.card ≤ 7 := by
    refine le_trans ?_ hw
    have h : ∀ e : Sym2 (Fin 10), ∃ v : W, e ∈ G.edgeFinset → v ∈ Sh 𝔾 ∧ ∀ i ∈ e, v ∈ (q i).1 := by
      intro e
      by_cases he : e ∈ G.edgeFinset
      · induction e with | _ i j =>
        obtain ⟨h1, v, h2, h3⟩ : G.Adj i j := by simpa using he
        refine ⟨v, fun _ => ⟨shared_of (q i).2 (q j).2 (qi h1) h2 h3, fun k hk => ?_⟩⟩
        rcases Sym2.mem_iff.1 hk with rfl | rfl <;> assumption
      · obtain ⟨t, ht⟩ := Finset.card_pos.1 (by rw [S.card]; norm_num : 0 < (bases 𝔾).card)
        obtain ⟨v, -⟩ := Finset.card_pos.1 (by rw [(mem_bases.1 ht).card_eq]; norm_num : 0 < t.card)
        exact ⟨v, fun h => absurd h he⟩
    choose f hf using h
    refine Finset.card_le_card_of_injOn f (fun e he => (hf e he).1) fun e he e' he' h => ?_
    obtain ⟨-, h1⟩ := hf e he
    obtain ⟨-, h2⟩ := hf e' he'
    induction e with | _ i j =>
    induction e' with | _ k l =>
    have a1 : G.Adj i j := by simpa using he
    have a2 : G.Adj k l := by simpa using he'
    have i1 := h1 i (by simp)
    have i2 := h1 j (by simp)
    rw [h] at i1 i2
    have i3 := h2 k (by simp)
    have i4 := h2 l (by simp)
    have key : ∀ m, f s(k, l) ∈ (q m).1 → m = i ∨ m = j := fun m hm => by
      by_contra hcon
      push Not at hcon
      exact thr hcon.1 hcon.2 a1.1 hm i1 i2
    rw [Sym2.eq_iff]
    rcases key k i3 with rfl | rfl <;> rcases key l i4 with rfl | rfl
    · exact absurd rfl a2.1
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl a2.1
  obtain ⟨M, hM, s, hs⟩ := canon _ hc G g (by convert rfl)
  refine ⟨_, hc, M, hM, fun i => (q (s i)).1, fun i => (q _).2, fun i j h => s.injective (q.injective (Subtype.ext h)), fun t ht => ?_, fun i j => ?_⟩
  · exact ⟨s.symm (q.symm ⟨t, ht⟩), by simp⟩
  · rw [← hs]
    show (s i ≠ s j ∧ _) ↔ _
    rw [s.injective.ne_iff]

/-! ### The edges and the centres -/

theorem mem_edges {M : ℕ} {e : ℕ × ℕ} : e ∈ edges M ↔ ∃ i j : Fin 10, i < j ∧ e = (↑i, ↑j) ∧ adj M i j = true := by
  unfold edges
  rw [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, b⟩ := e
    have : ∀ x ∈ pairs, x.1 < x.2 ∧ x.2 < 10 := by decide
    obtain ⟨h3, h4⟩ := this _ h1
    exact ⟨⟨a, h3.trans h4⟩, ⟨b, h4⟩, h3, rfl, h2⟩
  · rintro ⟨i, j, h, rfl, h2⟩
    exact ⟨mem_pairs h, h2⟩

theorem nodup_edges (M : ℕ) : (edges M).Nodup := List.Nodup.filter _ (by decide)

section named
variable {M : ℕ} {p : Fin 10 → Finset W} (S : Bounded y 10) (A : Named y M p)
include S A

omit S in
theorem Named.symm {i j : Fin 10} (h : adj M i j = true) : adj M j i = true := by
  rw [A.adj_iff] at h ⊢
  exact ⟨h.1.symm, h.2.imp fun _ k => ⟨k.2, k.1⟩⟩

omit S in
/-- The two bases of a centre. -/
theorem Named.exists_ends {v : W} (hv : v ∈ Sh 𝔾) : ∃ i j : Fin 10, i < j ∧ v ∈ p i ∧ v ∈ p j := by
  obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.1 (mem_Sh.1 hv : 1 < (basesAt (bases 𝔾) v).card)
  obtain ⟨hs, vs⟩ := mem_basesAt.1 hs
  obtain ⟨ht, vt⟩ := mem_basesAt.1 ht
  obtain ⟨i, rfl⟩ := A.onto s hs
  obtain ⟨j, rfl⟩ := A.onto t ht
  rcases lt_trichotomy i j with h | h | h
  · exact ⟨i, j, h, vs, vt⟩
  · exact absurd (by rw [h]) hst
  · exact ⟨j, i, h, vt, vs⟩

theorem Named.at_most {v : W} {i j k : Fin 10} (hij : i ≠ j) (hi : v ∈ p i) (hj : v ∈ p j) (hk : v ∈ p k) : k = i ∨ k = j := by
  by_contra h
  push Not at h
  exact three_bases S (A.mem k) (A.mem i) (A.mem j) (A.inj.ne h.1) (A.inj.ne h.2) (A.inj.ne hij) hk hi hj

/-- The number of centres in a base is the degree. -/
theorem Named.deg_eq (i : Fin 10) : deg M i = {v ∈ p i | v ∈ Sh 𝔾}.card := by
  have h1 : deg M i = (Finset.univ.filter fun j : Fin 10 => adj M i j = true).card := by
    unfold deg
    have : (r10.filter fun j => adj M i j) = ((List.finRange 10).filter (fun j : Fin 10 => adj M i j)).map Fin.val := by
      rw [show r10 = (List.finRange 10).map Fin.val by decide, List.filter_map]; rfl
    rw [this, List.length_map, ← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange 10))]
    congr 1; ext j; simp
  rw [h1]
  have h2 : ∀ j : Fin 10, ∃ v : W, adj M i j = true → v ∈ p i ∧ v ∈ p j := fun j => by
    by_cases h : adj M i j = true
    · obtain ⟨-, v, hv⟩ := (A.adj_iff i j).1 h; exact ⟨v, fun _ => hv⟩
    · obtain ⟨v, -⟩ := Finset.card_pos.1 (by rw [(mem_bases.1 (A.mem i)).card_eq]; norm_num : 0 < (p i).card)
      exact ⟨v, fun h' => absurd h' h⟩
  choose f hf using h2
  refine Finset.card_bij (fun j _ => f j) (fun j hj => ?_) (fun j hj k hk h => ?_) fun v hv => ?_
  · have hj := (Finset.mem_filter.1 hj).2
    obtain ⟨a, b⟩ := hf j hj
    exact Finset.mem_filter.2 ⟨a, shared_of (A.mem i) (A.mem j) (A.inj.ne ((A.adj_iff i j).1 hj).1) a b⟩
  · have hj := (Finset.mem_filter.1 hj).2
    have hk := (Finset.mem_filter.1 hk).2
    have nj := ((A.adj_iff i j).1 hj).1
    have nk := ((A.adj_iff i k).1 hk).1
    rcases Named.at_most S A nj (hf j hj).1 (hf j hj).2 (h ▸ (hf k hk).2) with h' | h'
    · exact absurd h'.symm nk
    · exact h'.symm
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    obtain ⟨a, b, hab, ha, hb⟩ := Named.exists_ends A h2
    have key : ∀ j : Fin 10, i ≠ j → v ∈ p j → ∃ j, ∃ (_ : j ∈ Finset.univ.filter fun j : Fin 10 => adj M i j = true), f j = v := fun j hij hj => by
      have h3 := (A.adj_iff i j).2 ⟨hij, v, h1, hj⟩
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩, one_common S (A.mem i) (A.mem j) (A.inj.ne hij) (hf j h3).1 (hf j h3).2 h1 hj⟩
    rcases eq_or_ne i a with rfl | h
    · exact key b hab.ne hb
    · exact key a h ha

/-- The pair of names of the two bases of a centre. -/
noncomputable def ends (p : Fin 10 → Finset W) (v : W) : ℕ × ℕ :=
  if h : ∃ i j : Fin 10, i < j ∧ v ∈ p i ∧ v ∈ p j then ((h.choose : ℕ), (h.choose_spec.choose : ℕ)) else (0, 0)

omit S in
theorem Named.ends_spec {v : W} (hv : v ∈ Sh 𝔾) : ∃ i j : Fin 10, i < j ∧ v ∈ p i ∧ v ∈ p j ∧ ends p v = (↑i, ↑j) := by
  have h := Named.exists_ends A hv
  obtain ⟨h1, h2, h3⟩ := h.choose_spec.choose_spec
  exact ⟨_, _, h1, h2, h3, by unfold ends; rw [dite_eq_left h]⟩

theorem Named.ends_inj : Set.InjOn (ends p) (Sh 𝔾) := by
  intro v hv w hw h
  obtain ⟨i, j, h1, h2, h3, h4⟩ := Named.ends_spec A hv
  obtain ⟨k, l, h5, h6, h7, h8⟩ := Named.ends_spec A hw
  rw [h4, h8, Prod.mk.injEq, Fin.val_inj, Fin.val_inj] at h
  obtain ⟨rfl, rfl⟩ := h
  exact one_common S (A.mem _) (A.mem _) (A.inj.ne h1.ne) h2 h3 h6 h7

theorem Named.image_ends : (Sh 𝔾).image (ends p) = (edges M).toFinset := by
  ext e
  rw [List.mem_toFinset, mem_edges, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨i, j, h1, h2, h3, h4⟩ := Named.ends_spec A hv
    exact ⟨i, j, h1, h4, (A.adj_iff i j).2 ⟨h1.ne, v, h2, h3⟩⟩
  · rintro ⟨i, j, h1, rfl, h2⟩
    obtain ⟨-, v, h3, h4⟩ := (A.adj_iff i j).1 h2
    have hv := shared_of (A.mem i) (A.mem j) (A.inj.ne h1.ne) h3 h4
    refine ⟨v, hv, ?_⟩
    obtain ⟨k, l, h5, h6, h7, h8⟩ := Named.ends_spec A hv
    rw [h8]
    have a := Named.at_most S A h1.ne h3 h4 h6
    have b := Named.at_most S A h1.ne h3 h4 h7
    rcases a with rfl | rfl <;> rcases b with rfl | rfl
    · exact absurd h5 (lt_irrefl _)
    · rfl
    · exact absurd h5 h1.not_gt
    · exact absurd h5 (lt_irrefl _)

/-- The number of centres is the number of edges. -/
theorem Named.card_eq : (Sh 𝔾).card = (edges M).length := by
  rw [← List.toFinset_card_of_nodup (nodup_edges M), ← Named.image_ends S A, Finset.card_image_of_injOn (Named.ends_inj S A)]

theorem Named.sum_eq (f : ℕ × ℕ → ℕ) : ∑ v ∈ Sh 𝔾, f (ends p v) = ((edges M).map f).sum := by
  rw [← List.sum_toFinset _ (nodup_edges M), ← Named.image_ends S A, Finset.sum_image (Named.ends_inj S A)]

/-- The type of a centre from the degrees of its two bases. -/
theorem Named.type {v : W} (hv : v ∈ Sh 𝔾) {i j : Fin 10} (hij : i ≠ j) (hi : v ∈ p i) (hj : v ∈ p j) :
    1 ≤ deg M i ∧ 1 ≤ deg M j ∧ deg M i ≤ 3 ∧ deg M j ≤ 3 ∧ zz 𝔾 v + 2 = deg M i + deg M j ∧ (Tri y v ↔ deg M i = 3 ∨ deg M j = 3) := by
  have c3 := fun i => (mem_bases.1 (A.mem i)).card_eq
  rw [Named.deg_eq S A, Named.deg_eq S A]
  have pos : ∀ {i}, v ∈ p i → 1 ≤ {u ∈ p i | u ∈ Sh 𝔾}.card := fun h => Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨h, hv⟩⟩
  have le : ∀ i, {u ∈ p i | u ∈ Sh 𝔾}.card ≤ 3 := fun i => (Finset.card_filter_le _ _).trans (c3 i).le
  have full : ∀ i, {u ∈ p i | u ∈ Sh 𝔾}.card = 3 ↔ ∀ u ∈ p i, u ∈ Sh 𝔾 := fun i => by rw [← c3 i, Finset.card_filter_eq_iff]
  refine ⟨pos hi, pos hj, le i, le j, ?_, ?_⟩
  · have e : {u ∈ mates 𝔾 v | IsShared 𝔾 u} = ({u ∈ p i | u ∈ Sh 𝔾}.erase v) ∪ ({u ∈ p j | u ∈ Sh 𝔾}.erase v) := by
      ext u
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨hne, t, ht, vt, ut⟩ := TurnsHarmonic.mate_base h1
        obtain ⟨k, rfl⟩ := A.onto t ht
        have hu : u ≠ v := by
          simp only [mates, Finset.mem_filter] at h1; exact h1.2.1.ne'
        rcases Named.at_most S A hij hi hj vt with rfl | rfl
        · exact Or.inl ⟨hu, ut, mem_Sh.2 h2⟩
        · exact Or.inr ⟨hu, ut, mem_Sh.2 h2⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨TurnsHarmonic.mem_mates_of (A.mem i) hi h2 h1, mem_Sh.1 h3⟩
        · exact ⟨TurnsHarmonic.mem_mates_of (A.mem j) hj h2 h1, mem_Sh.1 h3⟩
    unfold zz
    have mi : v ∈ {u ∈ p i | u ∈ Sh 𝔾} := Finset.mem_filter.2 ⟨hi, hv⟩
    have mj : v ∈ {u ∈ p j | u ∈ Sh 𝔾} := Finset.mem_filter.2 ⟨hj, hv⟩
    rw [e, Finset.card_union_of_disjoint, Finset.card_erase_of_mem mi, Finset.card_erase_of_mem mj]
    · have := pos hi; have := pos hj; omega
    · rw [Finset.disjoint_left]
      intro u h1 h2
      obtain ⟨n, h1⟩ := Finset.mem_erase.1 h1
      obtain ⟨-, h2⟩ := Finset.mem_erase.1 h2
      exact n (one_common S (A.mem i) (A.mem j) (A.inj.ne hij) (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h2).1 hi hj)
  · rw [full, full]
    constructor
    · rintro ⟨t, ht, vt, h⟩
      obtain ⟨k, rfl⟩ := A.onto t ht
      rcases Named.at_most S A hij hi hj vt with rfl | rfl
      · exact Or.inl fun u hu => mem_Sh.2 (h u hu)
      · exact Or.inr fun u hu => mem_Sh.2 (h u hu)
    · rintro (h | h)
      · exact ⟨p i, A.mem i, hi, fun u hu => mem_Sh.1 (h u hu)⟩
      · exact ⟨p j, A.mem j, hj, fun u hu => mem_Sh.1 (h u hu)⟩

/-- **The sum of the costs of the centres.** -/
theorem Named.sum_cost {w : ℕ} (h1 : 1 ≤ w) (h7 : w ≤ 7) : ∑ v ∈ Sh 𝔾, sk y w v ≤ (total w M : ℕ) := by
  unfold total
  rw [← Named.sum_eq S A, Nat.cast_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  obtain ⟨i, j, h2, h3, h4, h5⟩ := Named.ends_spec A hv
  obtain ⟨a, b, c, d, e, f⟩ := Named.type S A hv h2.ne h3 h4
  rw [h5]
  exact sk_le_cst S (mem_Sh.1 hv) h1 h7 a b c d e f

end named

end FourBlockers
