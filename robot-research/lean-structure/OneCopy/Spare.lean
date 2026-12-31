import OneCopy.Units

/-! # At most two units outside a closed set (049zze, section 4) -/

open TriangleRules BowTies BalancedCuts
open scoped Classical

namespace OneCopy

variable {F M Q : Finset Ray} {k : ℕ}

/-- Degree three: a neighbour different from two given rays. -/
theorem third {S : Finset Ray} {v : Ray} (h : ¬LowDegree rep S v) (a b : Ray) : ∃ w ∈ S, Orth rep v w ∧ w ≠ a ∧ w ≠ b := by
  by_contra n
  push Not at n
  exact h ⟨a, b, fun w hw o => or_iff_not_imp_left.2 fun k => n w hw o k⟩

/-- A base of a ray outside the closed set `Q` contains another ray outside. -/
theorem partner (hQ : Closed Q) {S : Finset Ray} {m : Ray} (hm : m ∉ Q) (h : Covered rep S m) : ∃ a ∈ S, ∃ b ∈ S, Base rep m a b ∧ a ∉ Q := by
  obtain ⟨a, ha, b, hb, B⟩ := h
  by_cases k : a ∈ Q
  · exact ⟨b, hb, a, ha, B.swap, fun k' => no_two hQ hm B ⟨k, k'⟩⟩
  · exact ⟨a, ha, b, hb, B, k⟩

/-- **At most two units**: a set outside the closed set `Q` that is not empty, with every ray in a base and of degree at least three, is one of the tested ones. -/
theorem small (hQ : Closed Q) (hF : F ⊆ Q) (hd : Disjoint Q M) (hU : Units F M k) (hne : M.Nonempty) (hcov : ∀ v ∈ M, Covered rep (Q ∪ M) v) (hdeg : ∀ v ∈ M, ¬LowDegree rep (Q ∪ M) v) :
    (k = 1 → TestsOne Q F → Colourable (Q ∪ M)) ∧ (k = 2 → TestsTwo Q F → Colourable (Q ∪ M)) := by
  have hk : k ≤ 2 ∨ 2 < k := by omega
  rcases hk with hk | hk
  swap
  · exact ⟨fun e => by omega, fun e => by omega⟩
  have out : ∀ m ∈ M, m ∉ Q := fun m hm => Finset.disjoint_right.1 hd hm
  have cases_ : ∀ {w}, w ∈ Q ∪ M → w ∈ Q ∨ w ∈ M := fun h => Finset.mem_union.1 h
  -- both rays of a pair that is alone are anchored
  have both : ∀ {p x y}, M = {x, y} → Base rep p x y → Anchored Q p x ∧ Anchored Q p y := by
    intro p x y e B
    have xm : x ∈ M := by rw [e]; simp
    have ym : y ∈ M := by rw [e]; simp
    constructor
    · obtain ⟨w, hw, o, w1, w2⟩ := third (hdeg x xm) p y
      refine ⟨w, (cases_ hw).resolve_right fun h => ?_, w1, o⟩
      rw [e] at h
      rcases Finset.mem_insert.1 h with rfl | h
      exacts [perp_ne o rfl, w2 (Finset.mem_singleton.1 h)]
    · obtain ⟨w, hw, o, w1, w2⟩ := third (hdeg y ym) p x
      refine ⟨w, (cases_ hw).resolve_right fun h => ?_, w1, o⟩
      rw [e] at h
      rcases Finset.mem_insert.1 h with rfl | h
      exacts [w2 rfl, perp_ne o (Finset.mem_singleton.1 h).symm]
  rcases hU.two hk hd with c | ⟨p, hp, x, y, hx, xm, ym, e | ⟨k2, z, zx, zy, e⟩⟩ | ⟨k2, p, hp, q, hq, pq, x, y, u, v, hx, hu, xu, xv, yu, yv, e⟩
  · -- no pair at a loose body: two rays that form a pair somewhere
    obtain ⟨m, hm⟩ := hne
    obtain ⟨a, ha, b, hb, B, na⟩ := partner hQ (out m hm) (hcov m hm)
    have am := (cases_ ha).resolve_left na
    have s : {m, a} ⊆ M := Finset.insert_subset hm (by simpa using am)
    have c2 := Finset.card_pair (perp_ne B.1)
    have := Finset.card_le_card s
    have e : M = {m, a} := (Finset.eq_of_subset_of_card_le s (by omega)).symm
    have bQ : b ∈ Q := (cases_ hb).resolve_right fun h => by
      rw [e] at h
      rcases Finset.mem_insert.1 h with rfl | h
      exacts [perp_ne B.2.1 rfl, perp_ne B.2.2 (Finset.mem_singleton.1 h).symm]
    have B' : Base rep b m a := ⟨orth_symm B.2.1, orth_symm B.2.2, B.1⟩
    refine ⟨fun k1 => by omega, fun _ T => ?_⟩
    rw [e]
    exact T.pair b bQ m a ⟨B', out m hm, out a am⟩ (both e B').1 (both e B').2
  · rw [e]
    exact ⟨fun _ T => T p hp x y hx (both e hx.base).1 (both e hx.base).2, fun _ T => T.pair p (hF hp) x y hx (both e hx.base).1 (both e hx.base).2⟩
  · refine ⟨fun k1 => by omega, fun _ T => ?_⟩
    have zm : z ∈ M := by rw [e]; simp
    obtain ⟨a, ha, b, hb, B, na⟩ := partner hQ (out z zm) (hcov z zm)
    have am := (cases_ ha).resolve_left na
    have mem : ∀ w ∈ M, w = x ∨ w = y ∨ w = z := fun w hw => by simpa [e] using hw
    have zp : z ≠ p := fun h => out z zm (h ▸ hF hp)
    have xy := hx.base.2.2
    have bQ : b ∈ Q := (cases_ hb).resolve_right fun h => by
      rcases mem a am with rfl | rfl | rfl <;> rcases mem b h with rfl | rfl | rfl
      · exact perp_ne B.2.2 rfl
      · exact zp (normal_eq (perp_ne xy) B.1 B.2.1 hx.base.1 hx.base.2.1)
      · exact perp_ne B.2.1 rfl
      · exact zp (normal_eq (perp_ne xy) B.2.1 B.1 hx.base.1 hx.base.2.1)
      · exact perp_ne B.2.2 rfl
      · exact perp_ne B.2.1 rfl
      all_goals exact perp_ne B.1 rfl
    rcases mem a am with rfl | rfl | rfl
    · rw [e]
      exact T.three p hp a y z hx b bQ (fun h => zy (normal_eq (perp_ne B.2.2) B.1 B.2.1 (orth_symm xy) (h ▸ orth_symm hx.base.2.1))) ⟨orth_symm B.2.2, orth_symm B.2.1, orth_symm B.1⟩ (out z zm)
    · rw [e, Finset.insert_comm]
      exact T.three p hp a x z hx.swap b bQ (fun h => zx (normal_eq (perp_ne B.2.2) B.1 B.2.1 xy (h ▸ orth_symm hx.base.1))) ⟨orth_symm B.2.2, orth_symm B.2.1, orth_symm B.1⟩ (out z zm)
    · exact absurd rfl (perp_ne B.1)
  · refine ⟨fun k1 => by omega, fun _ T => ?_⟩
    -- one ray of each pair is anchored
    have anch : ∀ {p q x y u v}, p ∈ F → q ∈ F → PairAt Q p x y → PairAt Q q u v → x ≠ u → x ≠ v → y ≠ u → y ≠ v → M = {x, y, u, v} → Anchored Q p x ∨ Anchored Q p y := by
      intro p q x y u v hp hq hx hu xu xv yu yv e
      have mem : ∀ w ∈ M, w = x ∨ w = y ∨ w = u ∨ w = v := fun w hw => by simpa [e] using hw
      obtain ⟨w, hw, o, w1, w2⟩ := third (hdeg x (by rw [e]; simp)) p y
      obtain ⟨w', hw', o', w1', w2'⟩ := third (hdeg y (by rw [e]; simp)) p x
      rcases cases_ hw with hw | hw
      · exact Or.inl ⟨w, hw, w1, o⟩
      rcases cases_ hw' with hw' | hw'
      · exact Or.inr ⟨w', hw', w1', o'⟩
      exfalso
      have bad : ∀ {t}, t ∉ Q → Orth rep x t → Orth rep y t → False := fun ht o1 o2 => ht (normal_eq (perp_ne hx.base.2.2) (orth_symm o1) (orth_symm o2) hx.base.1 hx.base.2.1 ▸ hF hp)
      have xy := hx.base.2.2
      have uv := hu.base.2.2
      rcases mem w hw with rfl | rfl | rfl | rfl
      · exact perp_ne o rfl
      · exact w2 rfl
      · rcases mem w' hw' with rfl | rfl | rfl | rfl
        · exact w2' rfl
        · exact perp_ne o' rfl
        · exact bad hu.left o o'
        · exact no_ring xv yu.symm o uv (orth_symm o') (orth_symm xy)
      · rcases mem w' hw' with rfl | rfl | rfl | rfl
        · exact w2' rfl
        · exact perp_ne o' rfl
        · exact no_ring xu yv.symm o (orth_symm uv) (orth_symm o') (orth_symm xy)
        · exact bad hu.right o o'
    have e' : M = {u, v, x, y} := by rw [e]; ext r; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rcases anch hp hq hx hu xu xv yu yv e with a1 | a1 <;> rcases anch hq hp hu hx xu.symm yu.symm xv.symm yv.symm e' with a2 | a2
    · rw [e]; exact T.four p hp q hq pq x y u v hx hu a1 a2 xu xv yu yv
    · have : M = {x, y, v, u} := by rw [e]; ext r; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [this]; exact T.four p hp q hq pq x y v u hx hu.swap a1 a2 xv xu yv yu
    · have : M = {y, x, u, v} := by rw [e]; ext r; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [this]; exact T.four p hp q hq pq y x u v hx.swap hu a1 a2 yu yv xu xv
    · have : M = {y, x, v, u} := by rw [e]; ext r; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [this]; exact T.four p hp q hq pq y x v u hx.swap hu.swap a1 a2 yv yu xv xu

/-- **At most two units extend.** -/
theorem spare (hQ : Closed Q) (hF : F ⊆ Q) (hd : Disjoint Q M) (hU : Units F M k) (hc : Colourable Q) (h1 : k = 1 → TestsOne Q F) (h2 : k = 2 → TestsTwo Q F) (hk : k ≤ 2) : Colourable (Q ∪ M) := by
  by_contra n
  obtain ⟨N, hN, hU, n, hcov, hdeg⟩ := minimise hU hd n
  have hd := hd.mono_right hN
  have hne : N.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl
    exact n (by rwa [Finset.union_empty])
  have := Finset.card_pos.2 hne
  have := hU.card_le
  obtain ⟨s1, s2⟩ := small hQ hF hd hU hne hcov hdeg
  have : k = 1 ∨ k = 2 := by omega
  rcases this with e | e
  exacts [n (s1 e (h1 e)), n (s2 e (h2 e))]

end OneCopy
