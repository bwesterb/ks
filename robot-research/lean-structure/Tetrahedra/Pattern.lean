import Tetrahedra.Statement

/-!
# The two patterns (057zzbk, section 1)

READ THIS.  `numbers`: 5 terminals, 16 rays, 9 bases or 6, 18, 10.  Four bases are without a terminal (the cores).  Each terminal's base meets exactly two cores, different terminals different pairs (no ring of four
right angles); there are six pairs.  So all pairs but one, or all pairs, occur, and the incidences follow (`copy5`, `copy6`).  No list of graphs is used.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays NoSquare third same noSquare)
open EvenBases (mult used mem_used mult_pos)
open ListedSigns (frameGraph)
open ParityBlocks

namespace Tetrahedra

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)}

/-- What the counting gives. -/
structure Thin (T : Finset (Finset V)) : Prop where
  one : ∀ v ∈ boundary T, mult T v = 1
  two : ∀ v ∈ used T, v ∉ boundary T → mult T v = 2

theorem mult_le {v : V} {r s t : Finset V} (hr : r ∈ T) (hs : s ∈ T) (ht : t ∈ T) (vr : v ∈ r) (vs : v ∈ s) (vt : v ∈ t) (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t) : 3 ≤ mult T v := by
  have : ({r, s, t} : Finset (Finset V)) ⊆ T.filter fun t => v ∈ t := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [*]
  have c := card_le_card this
  rwa [card_eq_three.2 ⟨r, s, t, rs, rt, st, rfl⟩] at c

theorem Thin.le (h : Thin T) (v : V) : mult T v ≤ 2 := by
  by_cases u : v ∈ used T
  · by_cases b : v ∈ boundary T
    · rw [h.one v b]; decide
    · rw [h.two v u b]
  · have : ¬0 < mult T v := fun k => u (mult_pos.2 (by omega))
    omega

/-- **The numbers.** -/
theorem numbers (hx : RealRays x) (h : Bases x T) (s : Separated T) (n : (used T).card ≤ 18) (b : 5 ≤ (boundary T).card) :
    Thin T ∧ ((boundary T).card = 5 ∧ (used T).card = 16 ∧ T.card = 9 ∨ (boundary T).card = 6 ∧ (used T).card = 18 ∧ T.card = 10) := by
  obtain ⟨y, u, -⟩ := unit_of hx h
  have le : ∀ v ∈ used T, mult T v ≤ 2 := fun v hv => by
    have := count_rays u hv; have := privates_le s v
    by_contra k
    have r : mult T v = 3 := by omega
    have := privates_zero s (mem_boundary.2 (by rw [r]; decide)); omega
  have th : Thin T := by
    refine ⟨fun v hv => ?_, fun v hv nb => ?_⟩
    · have := le v (boundary_used hv); obtain ⟨j, hj⟩ := mem_boundary.1 hv; omega
    · have := le v hv; have := mult_pos.1 hv
      have : mult T v ≠ 1 := fun k => nb (mem_boundary.2 (by rw [k]; decide))
      omega
  have i : 3 * T.card + (boundary T).card = 2 * (used T).card := (quad_rows hx h s n).2.2 (card_pos.1 (by omega))
  -- the disjoint triples of the terminals
  have ex : ∀ v ∈ boundary T, ∃ t ∈ T, v ∈ t := fun v hv => mem_used.1 (boundary_used hv)
  choose! f f1 f2 using ex
  have dis : (boundary T : Set V).PairwiseDisjoint f := fun v hv w hw vw => by
    rw [Function.onFun, disjoint_left]; intro z zv zw
    have nz : z ≠ v ∧ z ≠ w := by
      constructor
      · rintro rfl; exact s.apart _ hv _ hw (frame_adj (f1 w hw) zw (f2 w hw) vw)
      · rintro rfl; exact s.apart _ hv _ hw (frame_adj (f1 v hv) (f2 v hv) zv vw)
    exact s.mates v hv w hw vw z ⟨frame_adj (f1 v hv) (f2 v hv) zv nz.1.symm, frame_adj (f1 w hw) (f2 w hw) zw nz.2.symm⟩
  have c : 3 * (boundary T).card ≤ (used T).card := by
    have e : ((boundary T).biUnion f).card = 3 * (boundary T).card := by
      rw [card_biUnion dis, sum_congr rfl fun v hv => h.three _ (f1 v hv), sum_const, smul_eq_mul, mul_comm]
    rw [← e]; exact card_le_card (biUnion_subset.2 fun v hv z hz => mem_used.2 ⟨_, f1 v hv, hz⟩)
  have b6 : (boundary T).card = 5 ∨ (boundary T).card = 6 := by omega
  refine ⟨th, ?_⟩
  rcases b6 with b6 | b6 <;> rw [b6] at i c ⊢ <;> omega

/-- **A terminal between two cores.** -/
structure Link (T : Finset (Finset V)) (c d : Finset V) (v p q : V) : Prop where
  term : v ∈ boundary T
  mem : ({v, p, q} : Finset V) ∈ T
  pc : p ∈ c
  qd : q ∈ d
  vp : v ≠ p
  vq : v ≠ q
  pq : p ≠ q
  pb : p ∉ boundary T
  qb : q ∉ boundary T

theorem Link.symm {c d : Finset V} {v p q : V} (h : Link T c d v p q) : Link T d c v q p := ⟨h.term, by rw [pair_comm]; exact h.mem, h.qd, h.pc, h.vq, h.vp, h.pq.symm, h.qb, h.pb⟩

/-- The cores: the bases without a terminal. -/
def cores (T : Finset (Finset V)) : Finset (Finset V) := T.filter fun t => Disjoint t (boundary T)

theorem mem_cores {c : Finset V} : c ∈ cores T ↔ c ∈ T ∧ ∀ v ∈ c, v ∉ boundary T := by rw [cores, mem_filter, disjoint_left]

/-- **The arrangement**: four cores; all pairs except perhaps the last are linked, and there are no other terminals or bases. -/
theorem layout (hx : RealRays x) (h : Bases x T) (s : Separated T) (th : Thin T) (k : T.card = (boundary T).card + 4) (b : (boundary T).card = 5 ∨ (boundary T).card = 6) :
    ∃ c₀ c₁ c₂ c₃, c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₀ ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧ cores T = {c₀, c₁, c₂, c₃} ∧ (∀ t ∈ T, t ∉ cores T → ∃ v ∈ boundary T, v ∈ t) ∧
      (∃ v p q, Link T c₀ c₁ v p q) ∧ (∃ v p q, Link T c₀ c₂ v p q) ∧ (∃ v p q, Link T c₀ c₃ v p q) ∧ (∃ v p q, Link T c₁ c₂ v p q) ∧ (∃ v p q, Link T c₁ c₃ v p q) ∧
      ((boundary T).card = 6 → ∃ v p q, Link T c₂ c₃ v p q) := by
  have sq := noSquare hx.1 hx.2
  have ex : ∀ v ∈ boundary T, ∃ t ∈ T, v ∈ t := fun v hv => mem_used.1 (boundary_used hv)
  choose! f f1 f2 using ex
  have uniq : ∀ v ∈ boundary T, ∀ t ∈ T, v ∈ t → t = f v := fun v hv t ht vt =>
    card_le_one.1 (th.one v hv).le t (mem_filter.2 ⟨ht, vt⟩) (f v) (mem_filter.2 ⟨f1 v hv, f2 v hv⟩)
  have nob : ∀ v ∈ boundary T, ∀ z ∈ f v, z ≠ v → z ∉ boundary T := fun v hv z hz zv k => s.apart v hv z k (frame_adj (f1 v hv) (f2 v hv) hz zv.symm)
  have dis : ∀ v ∈ boundary T, ∀ w ∈ boundary T, v ≠ w → ∀ z ∈ f v, z ∉ f w := fun v hv w hw vw z zv zw => by
    by_cases e : z = v
    · subst e; exact nob w hw z zw vw hv
    by_cases e' : z = w
    · subst e'; exact nob v hv z zv vw.symm hw
    exact s.mates v hv w hw vw z ⟨frame_adj (f1 v hv) (f2 v hv) zv (Ne.symm e), frame_adj (f1 w hw) (f2 w hw) zw (Ne.symm e')⟩
  have inj : Set.InjOn f (boundary T) := fun v hv w hw e => by
    by_contra vw; exact dis v hv w hw vw v (f2 v hv) (e ▸ f2 v hv)
  have out : ∀ t ∈ T, t ∉ cores T → ∃ v ∈ boundary T, v ∈ t := fun t ht nt => by
    by_contra k; push Not at k; exact nt (mem_cores.2 ⟨ht, fun v vt vb => k v vb vt⟩)
  have cc : cores T = T \ (boundary T).image f := by
    ext t; rw [mem_cores, mem_sdiff, mem_image]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun ⟨v, hv, e⟩ => h2 v (e ▸ f2 v hv) hv⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun v vt hv => h2 ⟨v, hv, (uniq v hv t h1 vt).symm⟩⟩
  have c4 : (cores T).card = 4 := by
    rw [cc, card_sdiff_of_subset (image_subset_iff.2 f1), card_image_of_injOn inj]; omega
  -- a ray next to a terminal is in one core
  have go : ∀ v ∈ boundary T, ∀ z ∈ f v, z ≠ v → ∃ c ∈ cores T, z ∈ c := fun v hv z hz zv => by
    have m := th.two z (mem_used.2 ⟨_, f1 v hv, hz⟩) (nob v hv z hz zv)
    obtain ⟨c, hc, cv⟩ := exists_mem_ne (by rw [← mult, m]; decide : 1 < (T.filter fun t => z ∈ t).card) (f v)
    obtain ⟨cT, zc⟩ := mem_filter.1 hc
    refine ⟨c, ?_, zc⟩
    by_contra k
    obtain ⟨w, hw, wc⟩ := out c cT k
    have e := uniq w hw c cT wc
    have vw : v ≠ w := fun e' => cv (by rw [e, ← e'])
    exact dis v hv w hw vw z hz (e ▸ zc)
  -- the links
  have links : ∀ v ∈ boundary T, ∃ c d p q, c ∈ cores T ∧ d ∈ cores T ∧ c ≠ d ∧ Link T c d v p q := fun v hv => by
    obtain ⟨p, q, pq, pv, qv, e⟩ := split3 (h.three _ (f1 v hv)) (f2 v hv)
    have hp : p ∈ f v := by rw [e]; simp
    have hq : q ∈ f v := by rw [e]; simp
    obtain ⟨c, hc, pc⟩ := go v hv p hp pv; obtain ⟨d, hd, qd⟩ := go v hv q hq qv
    refine ⟨c, d, p, q, hc, hd, fun k => ?_, hv, e ▸ f1 v hv, pc, qd, pv.symm, qv.symm, pq, nob v hv p hp pv, nob v hv q hq qv⟩
    subst k
    have := same sq (h c (mem_cores.1 hc).1) (h _ (f1 v hv)) pq pc qd hp hq
    exact (mem_cores.1 hc).2 v (this ▸ f2 v hv) hv
  choose! c d p q hc hd cd L using links
  have g1 : ∀ v ∈ boundary T, ({c v, d v} : Finset (Finset V)) ∈ (cores T).powersetCard 2 := fun v hv =>
    mem_powersetCard.2 ⟨insert_subset (hc v hv) (singleton_subset_iff.2 (hd v hv)), card_pair (cd v hv)⟩
  have fe : ∀ {c d : Finset V} {v p q : V}, Link T c d v p q → p ∈ f v ∧ q ∈ f v := fun {c d v p q} l => by
    have := uniq v l.term _ l.mem (by simp)
    rw [← this]; simp
  have ring : ∀ {c d : Finset V} {v w p q p' q' : V}, c ∈ cores T → d ∈ cores T → Link T c d v p q → Link T c d w p' q' → v = w := fun {c d v w p q p' q'} hc hd l l' => by
    by_contra vw
    have a := fe l; have a' := fe l'
    have D := dis v l.term w l'.term vw
    have n1 : p ≠ p' := fun e => D p a.1 (e ▸ a'.1)
    have n2 : p ≠ q' := fun e => D p a.1 (e ▸ a'.2)
    have n3 : q ≠ p' := fun e => D q a.2 (e ▸ a'.1)
    have n4 : q ≠ q' := fun e => D q a.2 (e ▸ a'.2)
    have hv := h _ (f1 v l.term); have hw := h _ (f1 w l'.term)
    have kc := h _ (mem_cores.1 hc).1; have kd := h _ (mem_cores.1 hd).1
    exact n3 (sq p q' q p' n2 (hv.isClique a.1 a.2 l.pq) (kd.isClique l'.qd l.qd n4.symm) (kc.isClique l.pc l'.pc n1) (hw.isClique a'.2 a'.1 l'.pq.symm))
  have ginj : Set.InjOn (fun v => ({c v, d v} : Finset (Finset V))) (boundary T) := fun v hv w hw e => by
    have e : ({c v, d v} : Finset (Finset V)) = {c w, d w} := e
    have e1 : c v ∈ ({c w, d w} : Finset (Finset V)) := e ▸ mem_insert_self _ _
    have e2 : d v ∈ ({c w, d w} : Finset (Finset V)) := by rw [← e]; simp
    simp only [mem_insert, mem_singleton] at e1 e2
    have l := L v hv; have l' := L w hw
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · exact absurd (e1.trans e2.symm) (cd v hv)
    · rw [e1, e2] at l; exact ring (hc w hw) (hd w hw) l l'
    · rw [e1, e2] at l; exact ring (hc w hw) (hd w hw) l.symm l'
    · exact absurd (e1.trans e2.symm) (cd v hv)
  set I := (boundary T).image (fun v => ({c v, d v} : Finset (Finset V))) with hI
  have Isub : I ⊆ (cores T).powersetCard 2 := image_subset_iff.2 g1
  have Ic : I.card = (boundary T).card := card_image_of_injOn ginj
  have P6 : ((cores T).powersetCard 2).card = 6 := by rw [card_powersetCard, c4]; rfl
  have get : ∀ {a b : Finset V}, ({a, b} : Finset (Finset V)) ∈ I → a ≠ b → ∃ v p q, Link T a b v p q := fun {a b} hab ne => by
    obtain ⟨v, hv, e⟩ := mem_image.1 hab
    have e1 : a ∈ ({c v, d v} : Finset (Finset V)) := by rw [e]; simp
    have e2 : b ∈ ({c v, d v} : Finset (Finset V)) := by rw [e]; simp
    simp only [mem_insert, mem_singleton] at e1 e2
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · exact absurd (e1.trans e2.symm) ne
    · rw [e1, e2]; exact ⟨_, _, _, L v hv⟩
    · rw [e1, e2]; exact ⟨_, _, _, (L v hv).symm⟩
    · exact absurd (e1.trans e2.symm) ne
  -- the last pair
  obtain ⟨M, hM, rest⟩ : ∃ M ∈ (cores T).powersetCard 2, ∀ N ∈ (cores T).powersetCard 2, N ≠ M → N ∈ I := by
    rcases b with b | b
    · have : ((cores T).powersetCard 2 \ I).card = 1 := by rw [card_sdiff_of_subset Isub]; omega
      obtain ⟨M, e⟩ := card_eq_one.1 this
      have hM : M ∈ (cores T).powersetCard 2 \ I := e ▸ mem_singleton_self M
      refine ⟨M, (mem_sdiff.1 hM).1, fun N hN ne => ?_⟩
      by_contra k; exact ne (mem_singleton.1 (e ▸ mem_sdiff.2 ⟨hN, k⟩))
    · have e := eq_of_subset_of_card_le Isub (by omega)
      obtain ⟨M, hM⟩ := card_pos.1 (by omega : 0 < ((cores T).powersetCard 2).card)
      exact ⟨M, hM, fun N hN _ => by rw [e]; exact hN⟩
  obtain ⟨M1, M2⟩ := mem_powersetCard.1 hM
  obtain ⟨c₂, c₃, n23, eM⟩ := card_eq_two.1 M2
  obtain ⟨c₀, c₁, n01, eN⟩ := card_eq_two.1 (by rw [card_sdiff_of_subset M1]; omega : (cores T \ M).card = 2)
  have m0 : c₀ ∈ cores T \ M := by rw [eN]; simp
  have m1 : c₁ ∈ cores T \ M := by rw [eN]; simp
  have m2 : c₂ ∈ M := by rw [eM]; simp
  have m3 : c₃ ∈ M := by rw [eM]; simp
  rw [mem_sdiff] at m0 m1
  have pr : ∀ {a b : Finset V}, a ∈ cores T → b ∈ cores T → a ≠ b → a ∉ M → ∃ v p q, Link T a b v p q := fun {a b} ha hb ab na =>
    get (rest _ (mem_powersetCard.2 ⟨insert_subset ha (singleton_subset_iff.2 hb), card_pair ab⟩) fun e => na (e ▸ mem_insert_self _ _)) ab
  have n02 : c₀ ≠ c₂ := fun e => m0.2 (e ▸ m2)
  have n03 : c₀ ≠ c₃ := fun e => m0.2 (e ▸ m3)
  have n12 : c₁ ≠ c₂ := fun e => m1.2 (e ▸ m2)
  have n13 : c₁ ≠ c₃ := fun e => m1.2 (e ▸ m3)
  refine ⟨c₀, c₁, c₂, c₃, n01, n02, n03, n12, n13, n23, ?_, out, pr m0.1 m1.1 n01 m0.2, pr m0.1 (M1 m2) n02 m0.2, pr m0.1 (M1 m3) n03 m0.2, pr m1.1 (M1 m2) n12 m1.2, pr m1.1 (M1 m3) n13 m1.2, fun b6 => ?_⟩
  · rw [← sdiff_union_of_subset M1, eN, eM]; ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
  · have e := eq_of_subset_of_card_le Isub (by omega)
    refine get ?_ n23
    rw [e, ← eM]; exact hM

end Tetrahedra
