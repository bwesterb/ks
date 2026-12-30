import TwoExtraEnds.Outside

/-!
# `h` inside a part (math-model 041e, section 4)
-/

set_option linter.unusedSectionVars false

open Classical
open SharedDegree

namespace TwoExtraEnds

/-! ### Two parts of five and three single bases, two rays allowed in the first part -/

section Five
open FiveFive
variable {V : Type} {G : SimpleGraph V} {X Y : Finset V} {B : Fin 3 → Finset V}

theorem card_two : ∀ i : Fin 3, ((Finset.univ : Finset (Fin 3)).erase i).offDiag.card = 2 := by decide

/-- For a fixed `p` at most two `q` force `B i` to `x`. -/
theorem card_force_fixed (C : Config G X Y B) {i : Fin 3} {x : V} (hx : x ∈ B i) (p : V) :
    ((force G X Y B i x).filter fun r => r.1 = p).card ≤ 2 := by
  obtain ⟨y, hy, z, hw, hyz, hall⟩ := C.force_cases hx
  have hp1 : p ∈ X → G.Adj p y → ¬G.Adj p z := fun hp a b =>
    hyz (hit_le C.square (C.cardB i) (C.clique i) (C.XB p hp i) hy hw a b)
  have hsub : ((force G X Y B i x).filter fun r => r.1 = p) ⊆
      (Y.filter fun u => G.Adj (if G.Adj p y then z else y) u).image fun q => (p, q) := by
    rintro ⟨p', q⟩ h
    obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 h
    obtain ⟨hp, hq, h2⟩ := hall _ _ h1
    refine Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, ?_⟩, rfl⟩
    have := hp1 hp
    simp only at *
    split_ifs with e
    · exact (h2.resolve_right fun f => this e f.1).2.symm
    · exact (h2.resolve_left fun f => e f.1).2.symm
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  split_ifs
  · exact C.hitY z (Or.inr ⟨i, hw⟩)
  · exact C.hitY y (Or.inr ⟨i, hy⟩)

/-- **The count of section 4, last case**: `p₀`, `p₁` hit no ray of the single base `B i₀`. -/
theorem exists_choice_two (C : Config G X Y B) {p₀ p₁ : V} (n : p₀ ≠ p₁) (h0 : p₀ ∈ X) (h1 : p₁ ∈ X) {i₀ : Fin 3}
    (hf0 : ∀ a ∈ B i₀, ¬G.Adj p₀ a) (hf1 : ∀ a ∈ B i₀, ¬G.Adj p₁ a) :
    ∃ p, (p = p₀ ∨ p = p₁) ∧ ∃ q ∈ Y, ¬G.Adj p q ∧ Solved G (left G B p q) := by
  have hne1 : ∀ i : Fin 3, i ≠ i + 1 := by decide
  choose hi lo' hhi hlo' hf' using fun i => C.one_pair (hne1 i)
  let lo : Fin 3 → V := fun i => lo' (i + 2)
  have hlo : ∀ i, lo i ∈ B i := fun i => by have := hlo' (i + 2); rwa [cyc] at this
  have hll : ∀ i, lo (i + 1) = lo' i := fun i => by
    have : i + 1 + 2 = i := by revert i; decide
    simp only [lo, this]
  have hf : ∀ p q i, ∀ a ∈ left G B p q i, ∀ b ∈ left G B p q (i + 1), G.Adj a b → a = hi i ∧ b = lo (i + 1) :=
    fun p q i a ha b hb e => by
      rw [hll]; exact hf' i a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 e
  by_contra! hno
  set N := (({p₀, p₁} : Finset V) ×ˢ Y).filter fun p => ¬G.Adj p.1 p.2 with hNd
  have mN : ∀ r ∈ N, (r.1 = p₀ ∨ r.1 = p₁) ∧ r.1 ∈ X ∧ r.2 ∈ Y ∧ ¬G.Adj r.1 r.2 := fun r hr => by
    obtain ⟨m, a⟩ := Finset.mem_filter.1 hr
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 m
    have hp : r.1 = p₀ ∨ r.1 = p₁ := by simpa using hp
    exact ⟨hp, by rcases hp with e | e <;> rw [e] <;> assumption, hq, a⟩
  have three : ∀ p ∈ X, 3 ≤ (Y.filter fun q => ¬G.Adj p q).card := fun p hp => by
    have h2 := Finset.card_filter_add_card_filter_not (s := Y) (fun q => G.Adj p q)
    have h3 := C.hitY p (Or.inl hp)
    have := C.cardY
    omega
  have hN : 6 ≤ N.card := by
    have e : N.card = (Y.filter fun q => ¬G.Adj p₀ q).card + (Y.filter fun q => ¬G.Adj p₁ q).card := by
      rw [hNd, Finset.card_filter, Finset.sum_product, Finset.sum_pair n, Finset.card_filter, Finset.card_filter]
    have := three p₀ h0
    have := three p₁ h1
    omega
  -- the base `i₀` is never forced
  have free : ∀ r ∈ N, ∀ a, left G B r.1 r.2 i₀ ≠ {a} := fun r hr a e => by
    obtain ⟨hp, -, hq, -⟩ := mN r hr
    have hsub : B i₀ ⊆ {a} ∪ (B i₀).filter fun b => G.Adj r.2 b := fun b hb => by
      by_cases h2 : G.Adj r.2 b
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hb, h2⟩)
      · refine Finset.mem_union_left _ ?_
        rw [← e]
        exact Finset.mem_filter.2 ⟨hb, by rcases hp with e | e <;> rw [e]; exacts [hf0 b hb, hf1 b hb], h2⟩
    have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 : ((B i₀).filter fun b => G.Adj r.2 b).card ≤ 1 := Finset.card_le_one.2 fun u hu v hv =>
      hit_le C.square (C.cardB i₀) (C.clique i₀) (C.YB _ hq i₀) (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hv).1
        (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hv).2
    rw [C.cardB i₀, Finset.card_singleton] at h2
    omega
  have hN' : ∀ r ∈ N, r ∈ X ×ˢ Y ∧ ¬Solved G (left G B r.1 r.2) ∧ ∀ i, (left G B r.1 r.2 i).Nonempty := fun r hr => by
    obtain ⟨hp, hpX, hq, a⟩ := mN r hr
    exact ⟨Finset.mem_product.2 ⟨hpX, hq⟩, hno _ hp _ hq a, C.left_nonempty hpX hq⟩
  by_cases hd : ∀ i, hi i ≠ lo i
  · have hsub : N ⊆ ((Finset.univ : Finset (Fin 3)).erase i₀).offDiag.biUnion fun ij => force G X Y B ij.1 (hi ij.1) ∩ force G X Y B ij.2 (lo ij.2) := by
      intro p hp
      obtain ⟨m, a, b⟩ := hN' p hp
      obtain ⟨i, j, hij, e1, e2⟩ := two_forced b (hf p.1 p.2) hd a
      have n1 : i ≠ i₀ := fun e => free p hp _ (e ▸ e1)
      have n2 : j ≠ i₀ := fun e => free p hp _ (e ▸ e2)
      exact Finset.mem_biUnion.2 ⟨(i, j), by simp [hij, n1, n2], Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨m, e1⟩, Finset.mem_filter.2 ⟨m, e2⟩⟩⟩
    have h2 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_card_nsmul _ _ 2 fun ij hij => C.card_force_two (Finset.mem_offDiag.1 hij).2.2 (hhi _) (hlo _)))
    have h3 : ((Finset.univ : Finset (Fin 3)).erase i₀).offDiag.card = 2 := card_two i₀
    rw [h3] at h2
    simp only [smul_eq_mul] at h2
    omega
  · push Not at hd
    obtain ⟨i, hd⟩ := hd
    have cases : ∀ r ∈ N, r ∈ force G X Y B i (hi i) ∨
        (left G B r.1 r.2 (i + 1) = {hi (i + 1)} ∧ left G B r.1 r.2 (i + 2) = {lo (i + 2)}) := fun p hp => by
      obtain ⟨m, a, b⟩ := hN' p hp
      by_contra hcon
      rw [not_or] at hcon
      have : ∃ c ∈ left G B p.1 p.2 i, c ≠ hi i := by
        by_contra! hc
        exact hcon.1 (Finset.mem_filter.2 ⟨m, Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨b i, hc⟩⟩)
      obtain ⟨c, hc, hc'⟩ := this
      exact a (solved_of_free b (hf p.1 p.2) hc hc' (hd ▸ hc') hcon.2)
    by_cases hi0 : i = i₀
    · have hsub : N ⊆ force G X Y B (i + 1) (hi (i + 1)) ∩ force G X Y B (i + 2) (lo (i + 2)) := fun p hp => by
        have m := (hN' p hp).1
        rcases cases p hp with h2 | ⟨e1, e2⟩
        · exact absurd (hi0 ▸ (Finset.mem_filter.1 h2).2) (free p hp _)
        · exact Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨m, e1⟩, Finset.mem_filter.2 ⟨m, e2⟩⟩
      have := (Finset.card_le_card hsub).trans (C.card_force_two (ne12 i) (hhi (i + 1)) (hlo (i + 2)))
      omega
    · have hsub : N ⊆ ((force G X Y B i (hi i)).filter fun r => r.1 = p₀) ∪ ((force G X Y B i (hi i)).filter fun r => r.1 = p₁) := fun p hp => by
        rcases cases p hp with h2 | ⟨e1, e2⟩
        · rcases (mN p hp).1 with e | e
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h2, e⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h2, e⟩)
        · have : i₀ = i ∨ i₀ = i + 1 ∨ i₀ = i + 2 := cover3 i i₀
          rcases this with e | e | e
          · exact absurd e.symm hi0
          · exact absurd (e ▸ e1) (free p hp _)
          · exact absurd (e ▸ e2) (free p hp _)
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have := card_force_fixed C (hhi i) p₀
      have := card_force_fixed C (hhi i) p₁
      omega

end Five

namespace Exc
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h z : V}
variable (E : Exc G T h z) {S : Finset (Finset V)} {P : Finset (Finset (Finset V))} {C : Finset (Finset V)}
  (hs : Strict (baseGraph V) T S P C) {F : Finset (Finset V)} (hF : F ∈ P) (hh : Inside h F)
include E hs hF hh

theorem card_ne : F.card ≠ 1 := fun e => by
  obtain ⟨X, rfl⟩ := Finset.card_eq_one.1 e
  obtain ⟨A, hA, B, hB, n, -⟩ := hh
  exact n ((Finset.mem_singleton.1 hA).trans (Finset.mem_singleton.1 hB).symm)

theorem hit_eq {A : Finset V} (hA : A ∈ T) {p u v : V} (hp : p ∉ A) (hu : u ∈ A) (hv : v ∈ A) (h1 : G.Adj p u) (h2 : G.Adj p v) : u = v :=
  hit_le E.square (E.three A hA) (E.clique A hA) hp hu hv h1 h2

/-- **Section 2, for bases**: a safe boundary ray exists. -/
theorem exists_safe : ∃ p, Safe h F p := by
  have h1 := E.card_ne hs hF hh
  have hpos := (hs.parts.part F hF).2.pos
  have key := fun A hA => E.setting.deg_add (E.subD hs hF) (A := A) hA
  obtain ⟨A₁, hA1, A₂, hA2, n, k1, k2⟩ := id hh
  have hT := E.subD hs hF
  obtain ⟨A, hA, h2, h3⟩ := avoid (H' := Use (· ≠ h)) (hs.critical F hF) (by omega) (fun A hA => by
    have := key A hA; change (nb F A).card ≤ 3; omega) (u := A₁) (v := A₂) fun A hA B hB ⟨n', v, h4, h5⟩ => by
      by_cases e : v = h
      · subst e
        have := E.two A (hT hA) B (hT hB) A₁ (hT hA1) v h4 h5 k1
        have := E.two A (hT hA) B (hT hB) A₂ (hT hA2) v h4 h5 k2
        have := E.two A₁ (hT hA1) A₂ (hT hA2) A (hT hA) v k1 k2 h4
        grind
      · exact Or.inl ⟨n', v, e, h4, h5⟩
  have h4 := key A hA
  change (nb F A).card = 2 at h2
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < (A.filter (IsBoundary F)).card)
  exact ⟨p, (Finset.mem_filter.1 hp).2, A, hA, (Finset.mem_filter.1 hp).1, h3⟩

/-- The bases through `h` are safe. -/
theorem safe_end {A : Finset V} (hA : A ∈ F) (hhA : h ∈ A) : Matchable (Use (· ≠ h)) (F.erase A) :=
  matchable_avoid (hs.critical F hF A hA) fun ⟨B, hB, B', hB', n, h1, h2⟩ => by
    obtain ⟨b1, b2⟩ := Finset.mem_erase.1 hB
    obtain ⟨b3, b4⟩ := Finset.mem_erase.1 hB'
    have hT := E.subD hs hF
    rcases E.two B (hT b2) B' (hT b4) A (hT hA) h h1 h2 hhA with e | e | e
    · exact n e
    · exact b1 e
    · exact b3 e

/-- **In a part of five bases `z` is safe.** -/
theorem safe_z (h5 : F.card = 5) (hz : IsBoundary F z) : Safe h F z := by
  have hT := E.subD hs hF
  obtain ⟨A₀, hA0, hzA⟩ := hz.1
  refine ⟨hz, A₀, hA0, hzA, ?_⟩
  by_cases hhA : h ∈ A₀
  · exact absurd hzA (E.away A₀ (hT hA0) hhA)
  obtain ⟨m, hm⟩ := hs.critical F hF A₀ hA0
  -- a base through `h` is no neighbour of `A₀`
  have far : ∀ B ∈ F, h ∈ B → ¬(baseGraph V).Adj A₀ B := fun B hB hhB ⟨n, r, r1, r2⟩ => by
    have hrz : r ≠ z := fun e => n (hz.2 _ hA0 _ hB hzA (e ▸ r2))
    have hrh : r ≠ h := fun e => hhA (e ▸ r1)
    exact hrh (E.hit_eq hs hF hh (hT hB) (E.away B (hT hB) hhB) r2 hhB (E.clique A₀ (hT hA0) _ hzA _ r1 hrz.symm) E.adj.symm)
  refine ⟨m, fun A hA => ?_⟩
  obtain ⟨h1, ⟨h2, v, h3, h4⟩, h6⟩ := hm A hA
  refine ⟨h1, ⟨h2, v, fun e => ?_, h3, h4⟩, h6⟩
  subst e
  obtain ⟨a1, a2⟩ := Finset.mem_erase.1 hA
  obtain ⟨b1, b2⟩ := Finset.mem_erase.1 h1
  have hR : ((F.erase A₀).erase A).erase (m A) = nb F A₀ := by
    refine (Finset.eq_of_subset_of_card_le (fun B hB => ?_) ?_).symm
    · obtain ⟨c1, c2⟩ := mem_nb.1 hB
      simp only [Finset.mem_erase]
      exact ⟨fun e => far _ b2 h4 (e ▸ c2), fun e => far _ a2 h3 (e ▸ c2), c2.1.symm, c1⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h2.symm, h1⟩), Finset.card_erase_of_mem hA, Finset.card_erase_of_mem hA0, h5]
      exact Setting.two_le_nb (hs.critical F hF) (by omega) hA0
  obtain ⟨B, hB⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (Setting.two_le_nb (hs.critical F hF) (by omega) hA0))
  have hB' := hB
  rw [← hR] at hB'
  simp only [Finset.mem_erase] at hB'
  obtain ⟨c1, c2, c3, c4⟩ := hB'
  obtain ⟨d1, d2, d3⟩ := hm B (Finset.mem_erase.2 ⟨c3, c4⟩)
  have hmB : m B ∈ nb F A₀ := by
    rw [← hR]
    simp only [Finset.mem_erase]
    exact ⟨fun e => c2 (by rw [← d3, e, h6]), fun e => c1 (by rw [← d3, e]), Finset.mem_erase.1 d1⟩
  exact E.setting.no_triangle (hT hA0) (hT c4) (hT (mem_nb.1 hmB).1) (mem_nb.1 hB).2 d2 (mem_nb.1 hmB).2.symm

/-- A colouring without `h` of four of five bases gives a safe ray, if the fifth base is not safe. -/
theorem safe_in (h5 : F.card = 5) {U : Finset V} (hU : ¬Matchable (Use (· ≠ h)) (F.erase U)) {c : Set V} (hc : Ind G c)
    (hhc : h ∉ c) (hm : ∀ A ∈ F.erase U, ∃ v ∈ A, v ∈ c) : ∃ p ∈ c, Safe h F p := by
  have hT := E.subD hs hF
  set M₀ := F.filter fun A => ∃ v B, v ∈ A ∧ v ∈ c ∧ B ∈ F ∧ B ≠ A ∧ v ∈ B with hM0
  have ex : ∀ A, ∃ v B, A ∈ M₀ → v ∈ A ∧ v ∈ c ∧ B ∈ F ∧ B ≠ A ∧ v ∈ B := fun A => by
    by_cases e : A ∈ M₀
    · obtain ⟨v, B, h1⟩ := (Finset.mem_filter.1 e).2; exact ⟨v, B, fun _ => h1⟩
    · exact ⟨h, A, fun h1 => absurd h1 e⟩
  choose v m hvm using ex
  have MF : ∀ {A}, A ∈ M₀ → A ∈ F := fun hA => (Finset.mem_filter.1 hA).1
  have hmat : Matchable (Use (· ≠ h)) M₀ := ⟨m, fun A hA => by
    obtain ⟨h1, h2, h3, h4, h6⟩ := hvm A hA
    have hvh : v A ≠ h := fun e => hhc (e ▸ h2)
    have hm : m A ∈ M₀ := Finset.mem_filter.2 ⟨h3, v A, A, h6, h2, MF hA, h4.symm, h1⟩
    refine ⟨hm, ⟨h4.symm, v A, hvh, h1, h6⟩, ?_⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := hvm _ hm
    have e : v (m A) = v A := by
      by_contra n; exact hc _ g2 _ h2 (E.clique _ (hT h3) _ g1 _ h6 n)
    rw [e] at g5
    rcases E.two _ (hT g3) _ (hT h3) _ (hT (MF hA)) _ g5 h6 h1 with e1 | e1 | e1
    · exact absurd e1 g4
    · exact e1
    · exact absurd e1 h4⟩
  obtain ⟨M, h1, h2, h3, h4⟩ := OneException.exists_max_superset (fun A hA => MF hA) hmat
  obtain ⟨A₁, hA1, -, -, -, k1, -⟩ := id hh
  have h6 := h4 _ (Finset.erase_subset _ _) (E.safe_end hs hF hh hA1 k1)
  rw [Finset.card_erase_of_mem hA1, h5] at h6
  have h7 := even_of_matchable h3
  have h8 := Finset.card_le_card h2
  have h9 : M.card = 4 := by obtain ⟨k, hk⟩ := h7; omega
  have h10 := Finset.card_sdiff_add_card_eq_card h2
  obtain ⟨A, hA⟩ := Finset.card_eq_one.1 (by omega : (F \ M).card = 1)
  have hAM : A ∈ F \ M := by rw [hA]; simp
  obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hAM
  have eM : M = F.erase A := Finset.eq_of_subset_of_card_le (fun B hB => Finset.mem_erase.2 ⟨fun e => a2 (e ▸ hB), h2 hB⟩)
    (by rw [Finset.card_erase_of_mem a1, h5, h9])
  have hAU : A ≠ U := fun e => hU (e ▸ eM ▸ h3)
  obtain ⟨p, hp, hpc⟩ := hm A (Finset.mem_erase.2 ⟨hAU, a1⟩)
  have only : ∀ B ∈ F, p ∈ B → B = A := fun B hB hpB => by
    by_contra n
    exact a2 (h1 (Finset.mem_filter.2 ⟨a1, p, B, hp, hpc, hB, n, hpB⟩))
  exact ⟨p, hpc, ⟨⟨A, a1, hp⟩, fun B hB B' hB' b b' => (only B hB b).trans (only B' hB' b').symm⟩, A, a1, hp, eM ▸ h3⟩

/-- **Two parts of five bases and three single bases.** -/
theorem five_five {J : Finset (Finset V)} (hJ : J ∈ P) (hFJ : F ≠ J) (hF5 : F.card = 5 ∧ (bd F).card = 5)
    (hJ5 : J.card = 5 ∧ (bd J).card = 5) (hO : ∀ D ∈ P, D ≠ F → D ≠ J → D.card = 1) (h3 : ((P.erase F).erase J).card = 3) : False := by
  have hT := E.subD hs hF
  obtain ⟨D₀, hD0, hz⟩ := E.z_boundary hs
  by_cases e0 : D₀ = F
  · subst e0
    obtain ⟨b, h1, h2⟩ := E.exists_choice hs
    by_cases e : b D₀ = z
    · exact E.choice_safe hs hF hh h1 h2 (e ▸ E.safe_z hs hF hh hF5.1 hz)
    · refine E.choice_avoid hs h1 h2 fun D hD e' => ?_
      by_cases n : D = D₀
      · exact e (n ▸ e')
      · exact E.bd_out hs hD0 hD (Ne.symm n) hz (e' ▸ mem_biU.2 (h1 D hD).1)
  have hJh : ¬Inside h J := fun h1 => hFJ (E.inside_unique hs hF hJ hh h1)
  by_cases e1 : D₀ = J
  · subst e1
    by_cases hall : ∀ A ∈ F, Matchable (Use (· ≠ h)) (F.erase A)
    · obtain ⟨b, h1, h2⟩ := E.exists_choice hs
      obtain ⟨A, hA, hbA⟩ := (h1 F hF).1
      exact E.choice_safe hs hF hh h1 h2 ⟨h1 F hF, A, hA, hbA, hall A hA⟩
    · push Not at hall
      obtain ⟨U, hUF, hU⟩ := hall
      obtain ⟨A₀, hA0, hzA⟩ := hz.1
      have hcard : (((P.erase F).erase D₀).biUnion id).card ≤ 3 := Finset.card_biUnion_le.trans (by
        rw [← h3, Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun D hD => ?_
        simp only [Finset.mem_erase] at hD
        exact (hO D hD.2.2 hD.2.1 hD.1).le)
      obtain ⟨c, hc, hzc, hm⟩ := E.seven hs hD0 hA0 hzA (X := F.erase U ∪ ((P.erase F).erase D₀).biUnion id) (fun A hA => by
        rcases Finset.mem_union.1 hA with hA | hA
        · exact Or.inl ⟨F, hF, hFJ, Finset.mem_of_mem_erase hA⟩
        · obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
          simp only [Finset.mem_erase] at hD
          exact Or.inl ⟨D, hD.2.2, hD.1, hA⟩) ((Finset.card_union_le _ _).trans (by
        rw [Finset.card_erase_of_mem hUF, hF5.1]; omega))
      obtain ⟨p, hpc, hp⟩ := E.safe_in hs hF hh hF5.1 hU hc (fun hhc => hc h hhc z hzc E.adj)
        fun A hA => hm A (Finset.mem_union_left _ hA)
      refine E.pick_safe hs hF hh hp hc.cut hpc fun D hD n => ?_
      by_cases n' : D = D₀
      · subst n'; exact ⟨z, hz, hzc⟩
      · obtain ⟨B, hB, -, -, hBb⟩ := E.single hs hD (hO D hD n n')
        obtain ⟨v, hv, hvc⟩ := hm B (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨D, by simp only [Finset.mem_erase]; exact ⟨n', n, hD⟩, by
          rw [hB]; simp⟩))
        exact ⟨v, hBb v hv, hvc⟩
  -- `z` in a single base
  obtain ⟨X₀, X₁, X₂, n01, n02, n12, hX⟩ := Finset.card_eq_three.1 h3
  let X : Fin 3 → Finset (Finset V) := ![X₀, X₁, X₂]
  have hXi : Function.Injective X := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [X, n01, n02, n12, n01.symm, n02.symm, n12.symm] at e ⊢
  have hXm : ∀ i, X i ≠ J ∧ X i ≠ F ∧ X i ∈ P := fun i => by
    have : X i ∈ (P.erase F).erase J := by rw [hX]; fin_cases i <;> simp [X]
    simpa only [Finset.mem_erase] using this
  have hXs : ∀ Y ∈ P, Y ≠ F → Y ≠ J → ∃ i, Y = X i := fun Y hY h1 h2 => by
    have : Y ∈ (P.erase F).erase J := by simp only [Finset.mem_erase]; exact ⟨h2, h1, hY⟩
    rw [hX] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e | e
    · exact ⟨0, e⟩
    · exact ⟨1, e⟩
    · exact ⟨2, e⟩
  choose B hXB hB hB3 hbB using fun i => E.single hs (hXm i).2.2 (hO _ (hXm i).2.2 (hXm i).2.1 (hXm i).1)
  have hBX : ∀ i, B i ∈ X i := fun i => by rw [hXB i]; simp
  have hits : ∀ D ∈ P, ∀ D' ∈ P, D ≠ D' → D'.card = 5 → ∀ v, IsBoundary D v → ((bd D').filter fun u => (cut G h z).Adj v u).card ≤ 2 :=
    fun D hD D' hD' n h5 v hv => by have := E.hits hs hD hD' n (by omega) hv; omega
  have conf : FiveFive.Config (cut G h z) (bd F) (bd J) B :=
    { square := E.setting.square
      cardX := hF5.2
      cardY := hJ5.2
      cardB := hB3
      clique := fun i => E.setting.plain.clique _ (hB i)
      XY := fun v hv hv' => E.bd_out hs hF hJ hFJ (mem_bd.1 hv) (mem_biU.2 (mem_bd.1 hv').1)
      XB := fun v hv i hv' => E.bd_out hs hF (hXm i).2.2 (hXm i).2.1.symm (mem_bd.1 hv) (mem_biU.2 ⟨B i, hBX i, hv'⟩)
      YB := fun v hv i hv' => E.bd_out hs hJ (hXm i).2.2 (hXm i).1.symm (mem_bd.1 hv) (mem_biU.2 ⟨B i, hBX i, hv'⟩)
      BB := fun i j hij v hv hv' => hij (hXi (E.disj hs (hXm i).2.2 (hXm j).2.2 (hBX i) (hBX j) hv hv'))
      hitX := by
        rintro w (hw | ⟨i, hw⟩)
        · exact hits J hJ F hF hFJ.symm hF5.1 w (mem_bd.1 hw)
        · exact hits _ (hXm i).2.2 F hF (hXm i).2.1 hF5.1 w (hbB i w hw)
      hitY := by
        rintro w (hw | ⟨i, hw⟩)
        · exact hits F hF J hJ hFJ hJ5.1 w (mem_bd.1 hw)
        · exact hits _ (hXm i).2.2 J hJ (hXm i).1 hJ5.1 w (hbB i w hw) }
  obtain ⟨i₀, rfl⟩ := hXs D₀ hD0 e0 e1
  have hzB : z ∈ B i₀ := by
    obtain ⟨A, hA, hzA⟩ := hz.1
    rw [hXB i₀, Finset.mem_singleton] at hA
    exact hA ▸ hzA
  -- every base of `F` has a boundary ray
  have one : ∀ A ∈ F, ∃ p ∈ A, IsBoundary F p := fun A hA => by
    by_contra! hcon
    have h1 := Setting.sum_bd (D := F)
    rw [← Finset.sum_erase_add F _ hA, Finset.filter_eq_empty_iff.2 fun p hp => hcon p hp, Finset.card_empty] at h1
    have h2 := Finset.sum_le_card_nsmul (F.erase A) (fun A => (A.filter (IsBoundary F)).card) 1 fun B hB =>
      bd_le_one E.setting hT (hs.critical F hF) (by omega) (Finset.mem_of_mem_erase hB)
    rw [Finset.card_erase_of_mem hA, smul_eq_mul] at h2
    omega
  obtain ⟨A₁, hA1, A₂, hA2, n, k1, k2⟩ := id hh
  obtain ⟨p₀, hp0, hb0⟩ := one A₁ hA1
  obtain ⟨p₁, hp1, hb1⟩ := one A₂ hA2
  have far : ∀ A ∈ F, h ∈ A → ∀ p ∈ A, IsBoundary F p → ∀ a ∈ B i₀, ¬(cut G h z).Adj p a := fun A hA hhA p hp hb a ha e => by
    have hph : p ≠ h := fun e => n (hb.2 _ hA1 _ hA2 (e ▸ k1) (e ▸ k2))
    have hzA := E.away A (hT hA) hhA
    have e' := E.clique A (hT hA) p hp h hhA hph
    by_cases haz : a = z
    · subst haz
      exact hph (E.hit_eq hs hF hh (hT hA) hzA hp hhA e.1.symm E.adj.symm)
    · rcases E.square p a z h e.1 (E.clique _ (hB i₀) a ha z hzB haz) E.adj.symm e'.symm with g | g
      · exact hzA (g ▸ hp)
      · exact E.away _ (hB i₀) (g ▸ ha) hzB
  obtain ⟨p, hp, q, hq, hpq, i, a, ha, b, hb, c, hc, hab, hbc, hca⟩ := exists_choice_two conf (p₀ := p₀) (p₁ := p₁)
    (fun e => n (hb0.2 _ hA1 _ hA2 hp0 (e ▸ hp1))) (mem_bd.2 hb0) (mem_bd.2 hb1) (i₀ := i₀) (far A₁ hA1 k1 p₀ hp0 hb0) (far A₂ hA2 k2 p₁ hp1 hb1)
  have hS : Safe h F p := by
    rcases hp with rfl | rfl
    · exact ⟨hb0, A₁, hA1, hp0, E.safe_end hs hF hh hA1 k1⟩
    · exact ⟨hb1, A₂, hA2, hp1, E.safe_end hs hF hh hA2 k2⟩
  obtain ⟨ha, hpa, hqa⟩ := Finset.mem_filter.1 ha
  obtain ⟨hb, hpb, hqb⟩ := Finset.mem_filter.1 hb
  obtain ⟨hc, hpc, hqc⟩ := Finset.mem_filter.1 hc
  clear hp
  refine E.pick_safe hs hF hh hS (c := {p, q, a, b, c}) ?_ (by simp) fun Y hY eD => ?_
  · rintro u (rfl | rfl | rfl | rfl | rfl) v (rfl | rfl | rfl | rfl | rfl) huv <;>
      first | exact huv.ne rfl | exact absurd huv ‹_› | exact absurd huv.symm ‹_›
  · by_cases eE : Y = J
    · subst eE; exact ⟨q, mem_bd.1 hq, by simp⟩
    obtain ⟨j, rfl⟩ := hXs Y hY eD eE
    have : j = i ∨ j = i + 1 ∨ j = i + 2 := cover3 i j
    rcases this with rfl | rfl | rfl
    · exact ⟨a, hbB _ a ha, by simp⟩
    · exact ⟨b, hbB _ b hb, by simp⟩
    · exact ⟨c, hbB _ c hc, by simp⟩

/-- **Section 4.** -/
theorem inside : False := by
  obtain ⟨p, hp⟩ := E.exists_safe hs hF hh
  obtain ⟨O, N, mO, mN, h30, hsum⟩ := E.sums hs
  have hC := matchable_avoid hs.matched (E.inside_C hs hF hh)
  have hFN : F ∈ N := (mN F).2 ⟨hF, E.card_ne hs hF hh⟩
  have hN := fun D (hD : D ∈ N) => E.table hs ((mN D).1 hD).1 ((mN D).1 hD).2
  have hNP := fun D (hD : D ∈ N) => ((mN D).1 hD).1
  have way : ∀ D ∈ N, O.card + ∑ D ∈ N, D.card ≤ 7 + D.card → False := fun D hD h7 => by
    have := hsum D (hNP D hD)
    by_cases e : D = F
    · subst e; exact E.all_but_seven hs hF hp (Or.inl ⟨by omega, hC⟩)
    · obtain ⟨q, hq⟩ := E.exists_bd hs (hNP D hD)
      exact E.all_but_seven hs (hNP D hD) (E.safe_of hs (hNP D hD) (fun h1 => e (E.inside_unique hs (hNP D hD) hF h1 hh)) hq)
        (Or.inl ⟨by omega, hC⟩)
  have tF := hN F hFN
  have hcard := Finset.card_erase_add_one hFN
  have r1 := Finset.add_sum_erase N (fun D => D.card) hFN
  have r2 := Finset.add_sum_erase N (fun D => (D.biUnion id).card) hFN
  have hN3 : N.card ≤ 3 := by
    have := Finset.card_nsmul_le_sum N (fun D => (D.biUnion id).card) 10 fun D hD => by have := hN D hD; omega
    rw [smul_eq_mul] at this
    omega
  have wF := way F hFN
  -- the parts outside `N`
  have rest : ∀ D ∈ P, D ∉ N → D ∈ O := fun D hD h1 => (mO D).2 ⟨hD, by by_contra h2; exact h1 ((mN D).2 ⟨hD, h2⟩)⟩
  -- hits of the safe ray
  have left : ∀ D ∈ N, D ≠ F → (bd D).card = ((bd D).filter fun u => (cut G h z).Adj p u).card + ((bd D).filter fun u => ¬(cut G h z).Adj p u).card ∧
      2 * ((bd D).filter fun u => (cut G h z).Adj p u).card + 1 ≤ D.card := fun D hD n =>
    ⟨(Finset.card_filter_add_card_filter_not _).symm, E.hits hs hF (hNP D hD) n.symm ((mN D).1 hD).2 hp.1⟩
  have hcases : (N.erase F).card = 0 ∨ (N.erase F).card = 1 ∨ (N.erase F).card = 2 := by omega
  rcases hcases with e | e | e
  · have e' := Finset.card_eq_zero.1 e
    rw [e', Finset.sum_empty] at r1 r2
    exact wF (by omega)
  · obtain ⟨J, e'⟩ := Finset.card_eq_one.1 e
    rw [e', Finset.sum_singleton] at r1 r2
    have hJ : J ∈ N.erase F := by rw [e']; simp
    obtain ⟨nJ, hJ⟩ := Finset.mem_erase.1 hJ
    have tJ := hN J hJ
    have wJ := way J hJ
    have two : ∀ D ∈ P, D ∉ O → D = F ∨ D = J := fun D hD h1 => by
      by_cases n : D = F
      · exact Or.inl n
      · have : D ∈ N.erase F := Finset.mem_erase.2 ⟨n, by by_contra h2; exact h1 (rest D hD h2)⟩
        rw [e', Finset.mem_singleton] at this
        exact Or.inr this
    by_cases c1 : O.card + (F.card + J.card) ≤ 7 + F.card
    · exact wF (by omega)
    by_cases c2 : O.card + (F.card + J.card) ≤ 7 + J.card
    · exact wJ (by omega)
    by_cases c3 : O.card = 0
    · exact E.two_free hs (F := F) (J := J) (by omega) (by omega) fun D hD => two D hD (by rw [Finset.card_eq_zero.1 c3]; simp)
    by_cases c4 : O.card = 1
    · obtain ⟨X, hX⟩ := Finset.card_eq_one.1 c4
      have hXO : X ∈ O := by rw [hX]; simp
      obtain ⟨hXP, hX1⟩ := (mO X).1 hXO
      obtain ⟨B, hB, hBT, hB3, hBb⟩ := E.single hs hXP hX1
      obtain ⟨l1, l2⟩ := left J hJ nJ
      obtain ⟨q, hq⟩ := Finset.card_pos.1 (by omega : 0 < ((bd J).filter fun u => ¬(cut G h z).Adj p u).card)
      obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
      have nXF : X ≠ F := fun e => (mN F).1 hFN |>.2 (e ▸ hX1)
      have nXJ : X ≠ J := fun e => (mN J).1 hJ |>.2 (e ▸ hX1)
      have one : ∀ D ∈ P, D ≠ X → ∀ r, IsBoundary D r → ((B.filter fun a => (cut G h z).Adj r a)).card ≤ 1 := fun D hD n r hr =>
        Finset.card_le_one.2 fun u hu v hv => E.hit_eq hs hF hh hBT
          (fun hrB => E.bd_out hs hD hXP n hr (mem_biU.2 ⟨B, by rw [hB]; simp, hrB⟩))
          (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hu).2.1 (Finset.mem_filter.1 hv).2.1
      obtain ⟨a, ha, a1, a2⟩ : ∃ a ∈ B, ¬(cut G h z).Adj p a ∧ ¬(cut G h z).Adj q a := by
        by_contra! hcon
        have h1 : B ⊆ (B.filter fun a => (cut G h z).Adj p a) ∪ (B.filter fun a => (cut G h z).Adj q a) := fun a ha => by
          by_cases g : (cut G h z).Adj p a
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, g⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, hcon a ha g⟩)
        have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
        have := one F hF nXF.symm p hp.1
        have := one J (hNP J hJ) nXJ.symm q (mem_bd.1 q1)
        omega
      refine E.pick_safe hs hF hh hp (c := {p, q, a}) ?_ (by simp) fun D hD n => ?_
      · rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) hab <;>
          first | exact hab.ne rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
      · by_cases g : D ∈ O
        · rw [hX, Finset.mem_singleton] at g
          subst g; exact ⟨a, hBb a ha, by simp⟩
        · rcases two D hD g with g | rfl
          · exact absurd g n
          · exact ⟨q, mem_bd.1 q1, by simp⟩
    · refine E.five_five hs hF hh (hNP J hJ) nJ.symm ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (fun D hD n1 n2 => ?_) ?_
      · by_contra g
        rcases two D hD (fun g' => g ((mO D).1 g').2) with g' | g'
        · exact n1 g'
        · exact n2 g'
      · have : (P.erase F).erase J = O := by
          ext D
          simp only [Finset.mem_erase]
          refine ⟨fun ⟨n2, n1, hD⟩ => ?_, fun hD => ⟨?_, ?_, ((mO D).1 hD).1⟩⟩
          · by_contra g
            rcases two D hD g with g' | g'
            · exact n1 g'
            · exact n2 g'
          · rintro rfl; exact ((mN D).1 hJ).2 ((mO D).1 hD).2
          · rintro rfl; exact ((mN D).1 hFN).2 ((mO D).1 hD).2
        rw [this]; omega
  · obtain ⟨J, K, nJK, e'⟩ := Finset.card_eq_two.1 e
    rw [e', Finset.sum_pair nJK] at r1 r2
    have hJ : J ∈ N.erase F := by rw [e']; simp
    have hK : K ∈ N.erase F := by rw [e']; simp
    obtain ⟨nJ, hJ⟩ := Finset.mem_erase.1 hJ
    obtain ⟨nK, hK⟩ := Finset.mem_erase.1 hK
    have tJ := hN J hJ
    have tK := hN K hK
    have hO : O = ∅ := Finset.card_eq_zero.1 (by omega)
    obtain ⟨l1, l2⟩ := left J hJ nJ
    obtain ⟨m1, m2⟩ := left K hK nK
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (by omega : 0 < ((bd J).filter fun u => ¬(cut G h z).Adj p u).card)
    obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
    have h1 := E.hits hs (hNP J hJ) (hNP K hK) nJK ((mN K).1 hK).2 (mem_bd.1 q1)
    obtain ⟨r, hr, r3, r4⟩ : ∃ r ∈ bd K, ¬(cut G h z).Adj p r ∧ ¬(cut G h z).Adj q r := by
      by_contra! hcon
      have h2 : bd K ⊆ ((bd K).filter fun u => (cut G h z).Adj p u) ∪ ((bd K).filter fun u => (cut G h z).Adj q u) := fun u hu => by
        by_cases g : (cut G h z).Adj p u
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, g⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, hcon u hu g⟩)
      have := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
      omega
    refine E.pick_safe hs hF hh hp (c := {p, q, r}) ?_ (by simp) fun D hD n => ?_
    · rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) hab <;>
        first | exact hab.ne rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
    · have : D ∈ N.erase F := Finset.mem_erase.2 ⟨n, by by_contra g; have := rest D hD g; rw [hO] at this; simp at this⟩
      rw [e'] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact ⟨q, mem_bd.1 q1, by simp⟩
      · exact ⟨r, mem_bd.1 hr, by simp⟩

end Exc

/-- **The graph form of the theorem**: the situation `Exc` does not occur. -/
theorem no_exc {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h z : V} (E : Exc G T h z) : False := by
  obtain ⟨S, P, C, hs⟩ := exists_strict (baseGraph V) T
  rcases E.inside_or hs with ⟨F, hF, hh⟩ | hC
  · exact E.inside hs hF hh
  · exact E.outside hs hC

end TwoExtraEnds
