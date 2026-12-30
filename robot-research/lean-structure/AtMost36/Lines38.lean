import AtMost36.Cap
import AtMost36.Check38a
import AtMost36.Check38b
import AtMost36.Check38c

/-!
# At most 38 extra pairs, without a computer search (not in the text)

`cap38`: every graph with 11 bases on 29 rays, every ray in one or two of them, that satisfies the rules has at most
38 extra pairs.  031 gives 39 for lines 1 to 5; there the text of 031c uses the runs at `E = 39`.
-/

namespace AtMost36

open Classical TriangleRules
open EndPrices
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {G : SimpleGraph (Fin 29)}

theorem facts_of {V : Type} [Fintype V] {G : SimpleGraph V} (hf : EndPrices.Flat G) (h29 : Fintype.card V = 29)
    (h11 : (bases G).card = 11) (hR : Rules G) : EndpointCaps.Facts G where
  noSquare := hR.square
  flat := hf
  pair := fun v u h => by have := hR.pair v u h; omega
  five := fun v => by
    split_ifs with h
    · have := hR.centre v h; omega
    · have := hR.private_ v h; omega
  card := h11
  four := by
    obtain ⟨c1, c2⟩ := counts hf
    rw [EndpointCaps.numShared_eq]; omega

theorem lt39 {i : ℕ} {X : Data} (h : 2 * X.R.h * (numExtra G : ℤ) ≤ X.total i) (ht : X.total i < 2 * X.R.h * 39)
    (h0 : 0 < X.R.h) : numExtra G ≤ 38 := by
  by_contra hn
  have : (39 : ℤ) ≤ numExtra G := by exact_mod_cast not_le.1 hn
  nlinarith

theorem shared2 : ∀ v : Fin 29, (places 1 v).length = 2 ↔ v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 9 := by decide +kernel
theorem base2 : ray 1 0 0 = 0 ∧ ray 1 0 1 = 1 ∧ ray 1 0 2 = 2 := by decide
theorem cl2 : ∀ j < 11, j ≠ 0 → c2a.cl.getD j 0 ≠ 0 ∧ c2b.cl.getD j 0 ≠ 0 ∧ c2c.cl.getD j 0 ≠ 0 := by decide

/-- Line 2: the extra pairs of shared rays. -/
theorem line2_shared (hf : EndPrices.Flat G) (hD : bases G = FlatFits.triples 29 (EndpointCaps.lines.getD 1 [])) : (∀ v, IsShared G v ↔ v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 9) ∧
      qq G 9 ≤ 1 ∧ qq G 0 + qq G 1 + qq G 2 = qq G 9 := by
  have hb := hD.trans (triples_eq (by norm_num : 1 < 7))
  have sh : ∀ v, IsShared G v ↔ v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 9 := fun v =>
    (shared_len hf (by norm_num) hb v).trans (shared2 v)
  have b0 : bs 1 0 ∈ bases G := hb ▸ Finset.mem_image_of_mem _ (by simp)
  have m : ∀ v : Fin 29, v = 0 ∨ v = 1 ∨ v = 2 → v ∈ bs 1 0 := by
    rintro v (rfl | rfl | rfl)
    exacts [base2.1 ▸ ray_mem 1 0 (by norm_num), base2.2.1 ▸ ray_mem 1 0 (by norm_num), base2.2.2 ▸ ray_mem 1 0 (by norm_num)]
  have np : ∀ v u : Fin 29, (v = 0 ∨ v = 1 ∨ v = 2) → (u = 0 ∨ u = 1 ∨ u = 2) → ¬Partner G v u := fun v u hv hu h =>
    (partner_iff.1 h).2 ⟨_, b0, m v hv, m u hu⟩
  have q3 : ∀ v : Fin 29, (v = 0 ∨ v = 1 ∨ v = 2) → qq G v = if Partner G 9 v then 1 else 0 := by
    intro v hv
    have : ({u ∈ partners G v | IsShared G u} : Finset (Fin 29)) = if Partner G 9 v then {9} else ∅ := by
      ext u
      simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and, sh]
      constructor
      · rintro ⟨h, h0 | h0 | h0 | h0⟩
        · exact absurd h (np v u hv (.inl h0))
        · exact absurd h (np v u hv (.inr (.inl h0)))
        · exact absurd h (np v u hv (.inr (.inr h0)))
        · subst h0; rw [if_pos (partner_symm h)]; simp
      · split_ifs with h
        · intro hu
          rw [Finset.mem_singleton] at hu
          subst hu; exact ⟨partner_symm h, by simp⟩
        · intro hu; exact absurd hu (Finset.notMem_empty _)
    unfold qq; rw [this]; split_ifs <;> rfl
  have q9 : qq G 9 = (if Partner G 9 0 then 1 else 0) + ((if Partner G 9 1 then 1 else 0) + if Partner G 9 2 then 1 else 0) := by
    have : ({u ∈ partners G 9 | IsShared G u} : Finset (Fin 29)) = ({0, 1, 2} : Finset (Fin 29)).filter fun u => Partner G 9 u := by
      ext u
      simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and, sh, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h, h0 | h0 | h0 | h0⟩
        · exact ⟨.inl h0, h⟩
        · exact ⟨.inr (.inl h0), h⟩
        · exact ⟨.inr (.inr h0), h⟩
        · subst h0; exact absurd rfl h.1.ne
      · rintro ⟨h0, h⟩; exact ⟨h, by tauto⟩
    unfold qq
    rw [this, Finset.card_filter, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have one : ∀ v u : Fin 29, (v = 0 ∨ v = 1 ∨ v = 2) → (u = 0 ∨ u = 1 ∨ u = 2) → v ≠ u → Partner G 9 v → ¬Partner G 9 u :=
    fun v u hv hu hvu h h' => h.2 ⟨u, h'.1, adj_of b0 (m v hv) (m u hu) hvu⟩
  have o1 := one 0 1 (by simp) (by simp) (by decide)
  have o2 := one 0 2 (by simp) (by simp) (by decide)
  have o3 := one 1 2 (by simp) (by simp) (by decide)
  refine ⟨sh, ?_, ?_⟩
  · rw [q9]
    by_cases a : Partner G 9 0 <;> by_cases b : Partner G 9 1 <;> by_cases c : Partner G 9 2 <;> simp_all
  · rw [q9, q3 0 (by simp), q3 1 (by simp), q3 2 (by simp), add_assoc]

/-- **At most 38**, for every line. -/
theorem cap38 (hf : EndPrices.Flat G) {i : ℕ} (hi : i < 7)
    (hD : bases G = FlatFits.triples 29 (EndpointCaps.lines.getD i [])) (hR : Rules G) : numExtra G ≤ 38 := by
  have free1 : ∀ v, free v (qq G v) = true := fun _ => rfl
  interval_cases i
  · exact lt39 (cap_sound hf (by norm_num) hD hR c1 c1_fits free free1 c1_full freeEx (fun _ _ => rfl) c1_check) c1_total (by decide)
  · obtain ⟨sh, h9, h3⟩ := line2_shared hf hD
    by_cases h0 : qq G 9 = 0
    · have n1 : ∀ v, noCC v (qq G v) = true := by
        intro v
        by_cases h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 9
        · have : qq G v = 0 := by rcases h with rfl | rfl | rfl | rfl <;> omega
          simp [noCC, this]
        · have : ¬(v.val ≤ 2 ∨ v.val = 9) := by
            simp only [Fin.ext_iff] at h
            change ¬(v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 9) at h
            omega
          simp [noCC, this]
      by_cases hm : mm G 0 + mm G 1 + mm G 2 ≤ 3
      · refine lt39 (cap_sound hf (by norm_num) hD hR c2a c2a_fits noCC n1 c2a_full low (fun j hj => ?_) c2a_check) c2a_total (by decide)
        by_cases hj0 : j = 0
        · subst hj0; rw [base2.1, base2.2.1, base2.2.2]; simp [low, hm]
        · have := (cl2 j hj hj0).1; simp only [low, decide_eq_true this, Bool.true_or]
      · refine lt39 (cap_sound hf (by norm_num) hD hR c2b c2b_fits noCC n1 c2b_full high (fun j hj => ?_) c2b_check) c2b_total (by decide)
        by_cases hj0 : j = 0
        · have : 4 ≤ mm G 0 + mm G 1 + mm G 2 := by omega
          subst hj0; rw [base2.1, base2.2.1, base2.2.2]; simp [high, this]
        · have := (cl2 j hj hj0).2.1; simp only [high, decide_eq_true this, Bool.true_or]
    · have h1 : qq G 9 = 1 := by omega
      have n1 : ∀ v, oneCC v (qq G v) = true := by
        intro v
        by_cases h : v = 9
        · subst h; simp [oneCC, h1]
        · have : ¬v.val = 9 := fun e => h (Fin.ext e)
          simp [oneCC, this]
      refine lt39 (cap_sound hf (by norm_num) hD hR c2c c2c_fits oneCC n1 c2c_full oneQ (fun j hj => ?_) c2c_check) c2c_total (by decide)
      by_cases hj0 : j = 0
      · have : qq G 0 + qq G 1 + qq G 2 = 1 := by omega
        subst hj0; rw [base2.1, base2.2.1, base2.2.2]; simp [oneQ, this]
      · have := (cl2 j hj hj0).2.2; simp only [oneQ, decide_eq_true this, Bool.true_or]
  · exact lt39 (cap_sound hf (by norm_num) hD hR c3 c3_fits free free1 c3_full freeEx (fun _ _ => rfl) c3_check) c3_total (by decide)
  · exact lt39 (cap_sound hf (by norm_num) hD hR c4 c4_fits free free1 c4_full freeEx (fun _ _ => rfl) c4_check) c4_total (by decide)
  · exact lt39 (cap_sound hf (by norm_num) hD hR c5 c5_fits free free1 c5_full freeEx (fun _ _ => rfl) c5_check) c5_total (by decide)
  · have F := facts_of hf (Fintype.card_fin 29) (by rw [hD, triples_eq (by norm_num), Finset.card_image_of_injOn (bs_inj (by norm_num)), Finset.card_range]) hR
    have h : FlatFits.IsCopyOf (bases G) 29 (EndpointCaps.lines.getD 5 []) :=
      ⟨⟨by norm_num⟩, Function.Embedding.refl _, by rw [hD]; ext s; simp⟩
    obtain ⟨_, e, he⟩ := h
    exact EndpointCaps.six_graph F (by rw [EndpointCaps.numWith_copy he, EndpointCaps.count_lines 5 (by norm_num) 2 (by norm_num)]; decide)
      (by rw [EndpointCaps.numWith_copy he, EndpointCaps.count_lines 5 (by norm_num) 3 (by norm_num)]; decide)
  · have F := facts_of hf (Fintype.card_fin 29) (by rw [hD, triples_eq (by norm_num), Finset.card_image_of_injOn (bs_inj (by norm_num)), Finset.card_range]) hR
    have h : FlatFits.IsCopyOf (bases G) 29 (EndpointCaps.lines.getD 6 []) :=
      ⟨⟨by norm_num⟩, Function.Embedding.refl _, by rw [hD]; ext s; simp⟩
    obtain ⟨_, e, he⟩ := h
    exact EndpointCaps.six_graph F (by rw [EndpointCaps.numWith_copy he, EndpointCaps.count_lines 6 (by norm_num) 2 (by norm_num)]; decide)
      (by rw [EndpointCaps.numWith_copy he, EndpointCaps.count_lines 6 (by norm_num) 3 (by norm_num)]; decide)

theorem flat_line {i : ℕ} (hi : i < 7) (hD : bases G = FlatFits.triples 29 (EndpointCaps.lines.getD i [])) :
    EndPrices.Flat G := fun v => by
  rw [numBases_len hi (hD.trans (triples_eq hi))]
  rcases places_len i hi v with ⟨a, -, e⟩ | ⟨a, -, b, -, e⟩ <;> rw [e] <;> simp

/-- **The finite statement is proved for `E ≥ 39`**, all lines: there is no such graph. -/
theorem runs39 {i N : ℕ} (hi : i < 7) (hN : 39 ≤ N) : FiniteCheck i N := fun G hD hE hR _ => by
  have := cap38 (flat_line hi hD) hi hD hR; omega

end AtMost36
