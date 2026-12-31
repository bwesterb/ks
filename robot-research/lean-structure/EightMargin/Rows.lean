import EightMargin.SignSound
import EightMargin.Runs.AB
import EightMargin.Runs.E
import EightMargin.Runs.P
import EightMargin.Runs.C0
import EightMargin.Runs.C1
import EightMargin.Runs.C2
import EightMargin.Runs.D4
import EightMargin.Runs.D5
import EightMargin.Runs.D6
import EightMargin.Runs.D7
import EightMargin.Runs.D8
import EightMargin.Runs.D13
import EightMargin.Runs.D14
import NineRequired.Rows

/-!
# The five contact patterns of 027d are impossible

`no_A`, …, `no_E`: the rows of the table in 027d.
-/

open scoped InnerProductSpace
open TriangleRules
open NineRequired (ds ds_comm ds_zero sg_two canon_perm)

namespace EightMargin

variable {V : Type} {y : V → E} {b f : ℕ} {p : ℕ → ℕ → V} {g : Fin f → ℕ → V} {C : ℕ → ℕ → Prop}

namespace SignModel

/-- New numbers for the rays inside the contexts. -/
theorem relabel (M : SignModel y b f p g C) (φ : ℕ → ℕ → ℕ) (π : Fin f → ℕ → ℕ) (h1 : ∀ i, ∀ s < 2, φ i s < 2)
    (h2 : ∀ i, ∀ s < 2, ∀ t < 2, φ i s = φ i t → s = t) (h3 : ∀ i, ∀ s < 2, ∃ s' < 2, φ i s' = s) (k1 : ∀ j, ∀ s < 3, π j s < 3)
    (k2 : ∀ j, ∀ s < 3, ∀ t < 3, π j s = π j t → s = t) (k3 : ∀ j, ∀ s < 3, ∃ s' < 3, π j s' = s) :
    SignModel y b f (fun i s => p i (φ i s)) (fun j s => g j (π j s)) C where
  rays := M.rays
  unit := M.unit
  p_orth i hi := M.p_orth' hi (h1 i 0 (by norm_num)) (h1 i 1 (by norm_num)) fun h => by simpa using h2 i 0 (by norm_num) 1 (by norm_num) h
  g_orth j s hs t ht hst := M.g_orth j _ (k1 j s hs) _ (k1 j t ht) fun h => hst (k2 j s hs t ht h)
  p_ne i hi s hs i' hi' s' hs' h := by
    obtain ⟨e1, e2⟩ := M.p_ne i hi _ (h1 i s hs) i' hi' _ (h1 i' s' hs') h
    subst e1; exact ⟨rfl, h2 i s hs s' hs' e2⟩
  g_ne j s hs j' s' hs' h := by
    obtain ⟨e1, e2⟩ := M.g_ne j _ (k1 j s hs) j' _ (k1 j' s' hs') h
    subst e1; exact ⟨rfl, k2 j s hs s' hs' e2⟩
  pg_ne i hi s hs j t ht := M.pg_ne i hi _ (h1 i s hs) j _ (k1 j t ht)
  pg_con i hi j := by
    obtain ⟨s, hs, t, ht, h⟩ := M.pg_con i hi j
    obtain ⟨s', hs', rfl⟩ := h3 i s hs
    obtain ⟨t', ht', rfl⟩ := k3 j t ht
    exact ⟨s', hs', t', ht', h⟩
  gg_con j k hjk := by
    obtain ⟨s, hs, t, ht, h⟩ := M.gg_con j k hjk
    obtain ⟨s', hs', rfl⟩ := k3 j s hs
    obtain ⟨t', ht', rfl⟩ := k3 k t ht
    exact ⟨s', hs', t', ht', h⟩
  pp_con i hi j hj hij hC := by
    obtain ⟨s, hs, t, ht, h⟩ := M.pp_con i hi j hj hij hC
    obtain ⟨s', hs', rfl⟩ := h3 i s hs
    obtain ⟨t', ht', rfl⟩ := h3 j t ht
    exact ⟨s', hs', t', ht', h⟩
  pp_non i hi j hj hij hC s hs t ht := M.pp_non i hi j hj hij hC _ (h1 i s hs) _ (h1 j t ht)
  plus_pp i hi j hj hij t ht := by
    obtain ⟨s, hs, h⟩ := M.plus_pp i hi j hj hij _ (h1 j t ht)
    obtain ⟨s', hs', rfl⟩ := h3 i s hs
    exact ⟨s', hs', h⟩
  plus_pg i hi j t ht := by
    obtain ⟨s, hs, h⟩ := M.plus_pg i hi j _ (k1 j t ht)
    obtain ⟨s', hs', rfl⟩ := h3 i s hs
    exact ⟨s', hs', h⟩
  plus_gp i hi s hs j := by
    obtain ⟨t, ht, h⟩ := M.plus_gp i hi _ (h1 i s hs) j
    obtain ⟨t', ht', rfl⟩ := k3 j t ht
    exact ⟨t', ht', h⟩
  plus_gg j k hjk s hs := by
    obtain ⟨t, ht, h⟩ := M.plus_gg j k hjk _ (k1 j s hs)
    obtain ⟨t', ht', rfl⟩ := k3 k t ht
    exact ⟨t', ht', h⟩

/-- New numbers for the pairs. -/
theorem perm (M : SignModel y b f p g C) (σ : ℕ → ℕ) (h1 : ∀ i < b, σ i < b) (h2 : ∀ i < b, ∀ j < b, σ i = σ j → i = j) :
    SignModel y b f (fun i => p (σ i)) g (fun i j => C (σ i) (σ j)) where
  rays := M.rays
  unit := M.unit
  p_orth i hi := M.p_orth _ (h1 i hi)
  g_orth := M.g_orth
  p_ne i hi s hs i' hi' s' hs' h := by
    obtain ⟨e1, e2⟩ := M.p_ne _ (h1 i hi) s hs _ (h1 i' hi') s' hs' h
    exact ⟨h2 i hi i' hi' e1, e2⟩
  g_ne := M.g_ne
  pg_ne i hi := M.pg_ne _ (h1 i hi)
  pg_con i hi := M.pg_con _ (h1 i hi)
  gg_con := M.gg_con
  pp_con i hi j hj hij := M.pp_con _ (h1 i hi) _ (h1 j hj) fun h => hij (h2 i hi j hj h)
  pp_non i hi j hj hij := M.pp_non _ (h1 i hi) _ (h1 j hj) fun h => hij (h2 i hi j hj h)
  plus_pp i hi j hj hij := M.plus_pp _ (h1 i hi) _ (h1 j hj) fun h => hij (h2 i hi j hj h)
  plus_pg i hi := M.plus_pg _ (h1 i hi)
  plus_gp i hi := M.plus_gp _ (h1 i hi)
  plus_gg := M.plus_gg

/-- **Normal form**: a chosen ray of each pair becomes number 0; the rays of each full triple are numbered in the order of
first contact with the pairs. -/
theorem normalize (M : SignModel y b f p g C) (hb : b ≤ 4) (z : ℕ → ℕ) (hz : ∀ i, z i < 2) :
    ∃ (p' : ℕ → ℕ → V) (g' : Fin f → ℕ → V), SignModel y b f p' g' C ∧
      (∀ j, ∀ i < b, ∀ s < 2, ∀ t < 3, ⟪y (p' i s), y (g' j t)⟫_ℝ = 0 → t = 0 ∨
        ∃ i' < i, ∃ s' < 2, ∃ t' < 3, ⟪y (p' i' s'), y (g' j t')⟫_ℝ = 0 ∧ t ≤ t' + 1) ∧
      (∀ i, p' i 0 = p i (z i)) ∧ ∀ i, ∀ s < 2, ∃ s' < 2, p i s' = p' i s ∧ ∀ t < 2, t ≠ s → ∃ t' < 2, p i t' = p' i t ∧ t' ≠ s' := by
  classical
  have hc : ∀ (j : Fin f) (i : ℕ), ∃ t : Fin 3, i < b → ∃ s < 2, ⟪y (p i s), y (g j t)⟫_ℝ = 0 := by
    intro j i
    by_cases hi : i < b
    · obtain ⟨s, hs, t, ht, h⟩ := M.pg_con i hi j
      exact ⟨⟨t, ht⟩, fun _ => ⟨s, hs, h⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose c hc using hc
  choose σ hσ using fun j => canon_perm fun i => c j i
  let π : Fin f → ℕ → ℕ := fun j s => if h : s < 3 then ((σ j).symm ⟨s, h⟩).val else 0
  have hπ : ∀ (j) (s : Fin 3), π j s = ((σ j).symm s).val := fun j s => by simp only [π, s.2, dite_true]
  let φ : ℕ → ℕ → ℕ := fun i s => (s + z i) % 2
  have φs : ∀ i, ∀ s < 2, ∃ s' < 2, φ i s' = s := fun i s hs => by
    have := hz i
    exact ⟨(s + z i) % 2, Nat.mod_lt _ (by norm_num), by simp only [φ]; omega⟩
  have M' := M.relabel φ π (fun i s _ => Nat.mod_lt _ (by norm_num)) (fun i s hs t ht h => by
      have := hz i; simp only [φ] at h; omega) φs
    (fun j s hs => by rw [hπ j ⟨s, hs⟩]; exact Fin.is_lt _)
    (fun j s hs t ht h => by
      rw [hπ j ⟨s, hs⟩, hπ j ⟨t, ht⟩] at h
      exact congrArg Fin.val ((σ j).symm.injective (Fin.ext h)))
    (fun j s hs => ⟨(σ j ⟨s, hs⟩).val, Fin.is_lt _, by rw [hπ]; simp⟩)
  refine ⟨_, _, M', ?_, ?_, ?_⟩
  · have col : ∀ j, ∀ i < b, ∃ s < 2, ⟪y (p i (φ i s)), y (g j (π j (σ j (c j i)).val))⟫_ℝ = 0 := by
      intro j i hi
      obtain ⟨s, hs, h⟩ := hc j i hi
      obtain ⟨s', hs', rfl⟩ := φs i s hs
      exact ⟨s', hs', by rw [hπ, Equiv.symm_apply_apply]; exact h⟩
    intro j i hi s hs t ht h
    obtain ⟨s₁, hs₁, h₁⟩ := col j i hi
    have e := (M'.uniq_pg hi j hs ht hs₁ (Fin.is_lt _) h h₁).2
    rcases hσ j ⟨i, by omega⟩ with h2 | ⟨i', hi', h2⟩
    · exact Or.inl (e.trans h2)
    · right
      obtain ⟨s₂, hs₂, h₂⟩ := col j i' (lt_trans hi' hi)
      exact ⟨i', hi', s₂, hs₂, _, Fin.is_lt _, h₂, e ▸ h2⟩
  · intro i
    change p i ((0 + z i) % 2) = _
    rw [zero_add, Nat.mod_eq_of_lt (hz i)]
  · intro i s hs
    refine ⟨φ i s, Nat.mod_lt _ (by norm_num), rfl, fun t ht hts => ⟨φ i t, Nat.mod_lt _ (by norm_num), rfl, ?_⟩⟩
    have := hz i
    simp only [φ]; omega

theorem swp_dig {q r : ℕ → V} {c : ℕ} (hc : c < 15) (h : ∀ s < 2, ∀ t < 2, dig c s t = ds y (q s) (r t)) :
    swp c < 15 ∧ ∀ s < 2, ∀ t < 2, dig (swp c) s t = ds y (r s) (q t) :=
  ⟨(dig_swp c hc 0 (by norm_num) 0 (by norm_num)).1, fun s hs t ht => by rw [(dig_swp c hc t ht s hs).2, h t ht s hs, ds_comm]⟩

theorem good3 (M : SignModel y 3 f p g C) {a b' c : ℕ} (ha : a < 15) (hb : b' < 15) (hc : c < 15)
    (h1 : ∀ s < 2, ∀ t < 2, dig a s t = ds y (p 0 s) (p 1 t)) (h2 : ∀ s < 2, ∀ t < 2, dig b' s t = ds y (p 0 s) (p 2 t))
    (h3 : ∀ s < 2, ∀ t < 2, dig c s t = ds y (p 1 s) (p 2 t)) : M.Good (arr3 a b' c) := by
  intro i hi j hj hij
  interval_cases i <;> interval_cases j <;>
    first
    | exact absurd rfl hij
    | exact ⟨ha, h1⟩
    | exact ⟨hb, h2⟩
    | exact ⟨hc, h3⟩
    | exact swp_dig ha h1
    | exact swp_dig hb h2
    | exact swp_dig hc h3

theorem good4 (M : SignModel y 4 f p g C) {a b' c d e k : ℕ} (ha : a < 15) (hb : b' < 15) (hc : c < 15) (hd : d < 15) (he : e < 15)
    (hk : k < 15)
    (h1 : ∀ s < 2, ∀ t < 2, dig a s t = ds y (p 0 s) (p 1 t)) (h2 : ∀ s < 2, ∀ t < 2, dig b' s t = ds y (p 0 s) (p 2 t))
    (h3 : ∀ s < 2, ∀ t < 2, dig c s t = ds y (p 0 s) (p 3 t)) (h4 : ∀ s < 2, ∀ t < 2, dig d s t = ds y (p 1 s) (p 2 t))
    (h5 : ∀ s < 2, ∀ t < 2, dig e s t = ds y (p 1 s) (p 3 t)) (h6 : ∀ s < 2, ∀ t < 2, dig k s t = ds y (p 2 s) (p 3 t)) :
    M.Good (arr4 a b' c d e k) := by
  intro i hi j hj hij
  interval_cases i <;> interval_cases j <;>
    first
    | exact absurd rfl hij
    | exact ⟨ha, h1⟩
    | exact ⟨hb, h2⟩
    | exact ⟨hc, h3⟩
    | exact ⟨hd, h4⟩
    | exact ⟨he, h5⟩
    | exact ⟨hk, h6⟩
    | exact swp_dig ha h1
    | exact swp_dig hb h2
    | exact swp_dig hc h3
    | exact swp_dig hd h4
    | exact swp_dig he h5
    | exact swp_dig hk h6

/-- The other ray of a pair. -/
theorem other {s t : ℕ} (hs : s < 2) (ht : t < 2) (h : s ≠ t) : s = 1 - t := by omega

/-- A zero in place `(s, t)` of the matrix, after renumbering. -/
theorem find {p' : ℕ → ℕ → V} (es : ∀ i, ∀ s < 2, ∃ s' < 2, p i s' = p' i s ∧ ∀ t < 2, t ≠ s → ∃ t' < 2, p i t' = p' i t ∧ t' ≠ s')
    {i s : ℕ} (hs : s < 2) : ∃ s' < 2, p' i s' = p i s := by
  obtain ⟨a, ha, h1, h2⟩ := es i 0 (by norm_num)
  obtain ⟨b, hb, h3, h4⟩ := h2 1 (by norm_num) (by norm_num)
  by_cases h : a = s
  · exact ⟨0, by norm_num, by rw [← h1, h]⟩
  · exact ⟨1, by norm_num, by rw [← h3]; congr 1; omega⟩

end SignModel

open SignModel

/-! ### The runs -/

theorem runA {a b c : ℕ} (ha : a ∈ con00) (hb : b ∈ con1) (hc : c ∈ con) : refute 3 4 (arr3 a b c) = true := by
  have : rowA a = true := by
    simp only [con00, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    exacts [rA0, rA9]
  exact List.all_eq_true.1 (List.all_eq_true.1 this b hb) c hc

theorem runB {a b c : ℕ} (ha : a ∈ non) (hb : b ∈ con00) (hc : c ∈ con0) : refute 3 5 (arr3 a b c) = true := by
  have : rowB a = true := by
    simp only [non, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rB4, rB5, rB6, rB7, rB8, rB13, rB14]
  exact List.all_eq_true.1 (List.all_eq_true.1 this b hb) c hc

theorem runE {a b c d e k : ℕ} (ha : a ∈ con00) (hb : b ∈ con1) (hc : c ∈ con1) (hd : d ∈ con) (he : e ∈ con) (hk : k ∈ con) :
    refute 4 2 (arr4 a b c d e k) = true := by
  have : con.all (row4 2 con a b c) = true := by
    simp only [con00, con1, List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl
    exacts [rE0_0_0, rE0_0_1, rE0_0_9, rE0_0_10, rE0_1_0, rE0_1_1, rE0_1_9, rE0_1_10, rE0_9_0, rE0_9_1, rE0_9_9, rE0_9_10, rE0_10_0, rE0_10_1, rE0_10_9, rE0_10_10, rE9_0_0, rE9_0_1, rE9_0_9, rE9_0_10, rE9_1_0, rE9_1_1, rE9_1_9, rE9_1_10, rE9_9_0, rE9_9_1, rE9_9_9, rE9_9_10, rE9_10_0, rE9_10_1, rE9_10_9, rE9_10_10]
  exact List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 this d hd) e he) k hk

theorem low {c : ℕ} (h : c < 4) : c ∈ [0, 1, 2, 3] := by interval_cases c <;> simp

theorem runC {a b c d e k : ℕ} (ha : a ∈ non) (hb : b ∈ con00) (hc : c ∈ con1) (hd : d ∈ con0) (he : e ∈ con) (hk : k ∈ con)
    (h9 : b = 9 ∨ (c < 4 ∧ d < 4 ∧ e < 4)) : refute 4 3 (arr4 a b c d e k) = true := by
  by_cases hb9 : b = 9
  · subst hb9
    have : row4 3 con a 9 c d = true := by
      simp only [non, con0, con1, List.mem_cons, List.not_mem_nil, or_false] at ha hc hd
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl
      exacts [rC4_0_0, rC4_0_2, rC4_0_9, rC4_0_11, rC4_1_0, rC4_1_2, rC4_1_9, rC4_1_11, rC4_9_0, rC4_9_2, rC4_9_9, rC4_9_11, rC4_10_0, rC4_10_2, rC4_10_9, rC4_10_11, rC5_0_0, rC5_0_2, rC5_0_9, rC5_0_11, rC5_1_0, rC5_1_2, rC5_1_9, rC5_1_11, rC5_9_0, rC5_9_2, rC5_9_9, rC5_9_11, rC5_10_0, rC5_10_2, rC5_10_9, rC5_10_11, rC6_0_0, rC6_0_2, rC6_0_9, rC6_0_11, rC6_1_0, rC6_1_2, rC6_1_9, rC6_1_11, rC6_9_0, rC6_9_2, rC6_9_9, rC6_9_11, rC6_10_0, rC6_10_2, rC6_10_9, rC6_10_11, rC7_0_0, rC7_0_2, rC7_0_9, rC7_0_11, rC7_1_0, rC7_1_2, rC7_1_9, rC7_1_11, rC7_9_0, rC7_9_2, rC7_9_9, rC7_9_11, rC7_10_0, rC7_10_2, rC7_10_9, rC7_10_11, rC8_0_0, rC8_0_2, rC8_0_9, rC8_0_11, rC8_1_0, rC8_1_2, rC8_1_9, rC8_1_11, rC8_9_0, rC8_9_2, rC8_9_9, rC8_9_11, rC8_10_0, rC8_10_2, rC8_10_9, rC8_10_11, rC13_0_0, rC13_0_2, rC13_0_9, rC13_0_11, rC13_1_0, rC13_1_2, rC13_1_9, rC13_1_11, rC13_9_0, rC13_9_2, rC13_9_9, rC13_9_11, rC13_10_0, rC13_10_2, rC13_10_9, rC13_10_11, rC14_0_0, rC14_0_2, rC14_0_9, rC14_0_11, rC14_1_0, rC14_1_2, rC14_1_9, rC14_1_11, rC14_9_0, rC14_9_2, rC14_9_9, rC14_9_11, rC14_10_0, rC14_10_2, rC14_10_9, rC14_10_11]
    exact List.all_eq_true.1 (List.all_eq_true.1 this e he) k hk
  · obtain ⟨c4, d4, e4⟩ := h9.resolve_left hb9
    simp only [non, con0, con1, con00, List.mem_cons, List.not_mem_nil, or_false] at ha hb hc hd
    obtain rfl := hb.resolve_right hb9
    have : row4p 3 con a c d = true := by
      have hc : c = 0 ∨ c = 1 := by omega
      have hd : d = 0 ∨ d = 2 := by omega
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
      exacts [rCp4_0_0, rCp4_0_2, rCp4_1_0, rCp4_1_2, rCp5_0_0, rCp5_0_2, rCp5_1_0, rCp5_1_2, rCp6_0_0, rCp6_0_2, rCp6_1_0, rCp6_1_2, rCp7_0_0, rCp7_0_2, rCp7_1_0, rCp7_1_2, rCp8_0_0, rCp8_0_2, rCp8_1_0, rCp8_1_2, rCp13_0_0, rCp13_0_2, rCp13_1_0, rCp13_1_2, rCp14_0_0, rCp14_0_2, rCp14_1_0, rCp14_1_2]
    exact List.all_eq_true.1 (List.all_eq_true.1 this e (low e4)) k hk

theorem runD {a b c d e k : ℕ} (ha : a ∈ non) (hb : b ∈ con00) (hc : c ∈ con1) (hd : d ∈ con0) (he : e ∈ con) (hk : k ∈ non)
    (h9 : b = 9 ∨ (c < 4 ∧ d < 4 ∧ e < 4)) : refute 4 4 (arr4 a b c d e k) = true := by
  by_cases hb9 : b = 9
  · subst hb9
    have : row4 4 non a 9 c d = true := by
      simp only [non, con0, con1, List.mem_cons, List.not_mem_nil, or_false] at ha hc hd
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl
      exacts [rD4_0_0, rD4_0_2, rD4_0_9, rD4_0_11, rD4_1_0, rD4_1_2, rD4_1_9, rD4_1_11, rD4_9_0, rD4_9_2, rD4_9_9, rD4_9_11, rD4_10_0, rD4_10_2, rD4_10_9, rD4_10_11, rD5_0_0, rD5_0_2, rD5_0_9, rD5_0_11, rD5_1_0, rD5_1_2, rD5_1_9, rD5_1_11, rD5_9_0, rD5_9_2, rD5_9_9, rD5_9_11, rD5_10_0, rD5_10_2, rD5_10_9, rD5_10_11, rD6_0_0, rD6_0_2, rD6_0_9, rD6_0_11, rD6_1_0, rD6_1_2, rD6_1_9, rD6_1_11, rD6_9_0, rD6_9_2, rD6_9_9, rD6_9_11, rD6_10_0, rD6_10_2, rD6_10_9, rD6_10_11, rD7_0_0, rD7_0_2, rD7_0_9, rD7_0_11, rD7_1_0, rD7_1_2, rD7_1_9, rD7_1_11, rD7_9_0, rD7_9_2, rD7_9_9, rD7_9_11, rD7_10_0, rD7_10_2, rD7_10_9, rD7_10_11, rD8_0_0, rD8_0_2, rD8_0_9, rD8_0_11, rD8_1_0, rD8_1_2, rD8_1_9, rD8_1_11, rD8_9_0, rD8_9_2, rD8_9_9, rD8_9_11, rD8_10_0, rD8_10_2, rD8_10_9, rD8_10_11, rD13_0_0, rD13_0_2, rD13_0_9, rD13_0_11, rD13_1_0, rD13_1_2, rD13_1_9, rD13_1_11, rD13_9_0, rD13_9_2, rD13_9_9, rD13_9_11, rD13_10_0, rD13_10_2, rD13_10_9, rD13_10_11, rD14_0_0, rD14_0_2, rD14_0_9, rD14_0_11, rD14_1_0, rD14_1_2, rD14_1_9, rD14_1_11, rD14_9_0, rD14_9_2, rD14_9_9, rD14_9_11, rD14_10_0, rD14_10_2, rD14_10_9, rD14_10_11]
    exact List.all_eq_true.1 (List.all_eq_true.1 this e he) k hk
  · obtain ⟨c4, d4, e4⟩ := h9.resolve_left hb9
    simp only [non, con0, con1, con00, List.mem_cons, List.not_mem_nil, or_false] at ha hb hc hd
    obtain rfl := hb.resolve_right hb9
    have : row4p 4 non a c d = true := by
      have hc : c = 0 ∨ c = 1 := by omega
      have hd : d = 0 ∨ d = 2 := by omega
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
      exacts [rDp4_0_0, rDp4_0_2, rDp4_1_0, rDp4_1_2, rDp5_0_0, rDp5_0_2, rDp5_1_0, rDp5_1_2, rDp6_0_0, rDp6_0_2, rDp6_1_0, rDp6_1_2, rDp7_0_0, rDp7_0_2, rDp7_1_0, rDp7_1_2, rDp8_0_0, rDp8_0_2, rDp8_1_0, rDp8_1_2, rDp13_0_0, rDp13_0_2, rDp13_1_0, rDp13_1_2, rDp14_0_0, rDp14_0_2, rDp14_1_0, rDp14_1_2]
    exact List.all_eq_true.1 (List.all_eq_true.1 this e (low e4)) k hk

/-! ### The rows -/

/-- **Row A**: three pairs and four full triples cannot all be in contact. -/
theorem no_A {g : Fin 4 → ℕ → V} (M : SignModel y 3 4 p g C) (c01 : C 0 1) (c02 : C 0 2) (c12 : C 1 2) : False := by
  obtain ⟨s0, hs0, s1, hs1, h01⟩ := M.pp_con 0 (by norm_num) 1 (by norm_num) (by norm_num) c01
  obtain ⟨s, hs, s2, hs2, h02⟩ := M.pp_con 0 (by norm_num) 2 (by norm_num) (by norm_num) c02
  obtain ⟨p', g', M', can, e0, es⟩ := M.normalize (by norm_num) (fun i => if i = 0 then s0 else if i = 1 then s1 else s2)
    (fun i => by split_ifs <;> assumption)
  have z0 : p' 0 0 = p 0 s0 := e0 0
  have z1 : p' 1 0 = p 1 s1 := e0 1
  have z2 : p' 2 0 = p 2 s2 := e0 2
  obtain ⟨a, ha, -, -, da⟩ := M'.pair_code (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b, hb, -, -, db⟩ := M'.pair_code (i := 0) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c, hc, cc, -, dc⟩ := M'.pair_code (i := 1) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  have a0 := code_con00 a ha (by rw [da 0 (by norm_num) 0 (by norm_num), z0, z1]; exact ds_zero.2 h01)
  obtain ⟨s', hs', e'⟩ := find es (i := 0) hs
  have b0 := code_con1 b hb s' hs' (by rw [db s' hs' 0 (by norm_num), e', z2]; exact ds_zero.2 h02)
  exact M'.refute_sound (Or.inl rfl) (M'.good3 ha hb hc da db dc) can (runA a0 b0 (cc c12))

/-- **Row B**: three pairs, the first two not in contact, and five full triples; all other contacts. -/
theorem no_B {g : Fin 5 → ℕ → V} (M : SignModel y 3 5 p g C) (c01 : ¬C 0 1) (c02 : C 0 2) (c12 : C 1 2) : False := by
  obtain ⟨s0, hs0, s2, hs2, h02⟩ := M.pp_con 0 (by norm_num) 2 (by norm_num) (by norm_num) c02
  obtain ⟨s1, hs1, t, ht, h12⟩ := M.pp_con 1 (by norm_num) 2 (by norm_num) (by norm_num) c12
  obtain ⟨p', g', M', can, e0, es⟩ := M.normalize (by norm_num) (fun i => if i = 0 then s0 else if i = 1 then s1 else s2)
    (fun i => by split_ifs <;> assumption)
  have z0 : p' 0 0 = p 0 s0 := e0 0
  have z1 : p' 1 0 = p 1 s1 := e0 1
  have z2 : p' 2 0 = p 2 s2 := e0 2
  obtain ⟨a, ha, -, ca, da⟩ := M'.pair_code (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b, hb, -, -, db⟩ := M'.pair_code (i := 0) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c, hc, -, -, dc⟩ := M'.pair_code (i := 1) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  have b0 := code_con00 b hb (by rw [db 0 (by norm_num) 0 (by norm_num), z0, z2]; exact ds_zero.2 h02)
  obtain ⟨t', ht', e'⟩ := find es (i := 2) ht
  have c0 := code_con0 c hc t' ht' (by rw [dc 0 (by norm_num) t' ht', e', z1]; exact ds_zero.2 h12)
  exact M'.refute_sound (Or.inl rfl) (M'.good3 ha hb hc da db dc) can (runB (ca c01) b0 c0)

/-- **Row E**: four pairs and two full triples cannot all be in contact. -/
theorem no_E {g : Fin 2 → ℕ → V} (M : SignModel y 4 2 p g C) (h : ∀ i < 4, ∀ j < 4, i ≠ j → C i j) : False := by
  obtain ⟨s0, hs0, s1, hs1, h01⟩ := M.pp_con 0 (by norm_num) 1 (by norm_num) (by norm_num) (h 0 (by norm_num) 1 (by norm_num) (by norm_num))
  obtain ⟨s, hs, s2, hs2, h02⟩ := M.pp_con 0 (by norm_num) 2 (by norm_num) (by norm_num) (h 0 (by norm_num) 2 (by norm_num) (by norm_num))
  obtain ⟨t, ht, s3, hs3, h03⟩ := M.pp_con 0 (by norm_num) 3 (by norm_num) (by norm_num) (h 0 (by norm_num) 3 (by norm_num) (by norm_num))
  obtain ⟨p', g', M', can, e0, es⟩ := M.normalize le_rfl (fun i => if i = 0 then s0 else if i = 1 then s1 else if i = 2 then s2 else s3)
    (fun i => by split_ifs <;> assumption)
  have z0 : p' 0 0 = p 0 s0 := e0 0
  have z1 : p' 1 0 = p 1 s1 := e0 1
  have z2 : p' 2 0 = p 2 s2 := e0 2
  have z3 : p' 3 0 = p 3 s3 := e0 3
  obtain ⟨a, ha, -, -, da⟩ := M'.pair_code (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b, hb, -, -, db⟩ := M'.pair_code (i := 0) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c, hc, -, -, dc⟩ := M'.pair_code (i := 0) (j := 3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨d, hd, cd, -, dd⟩ := M'.pair_code (i := 1) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e, he, ce, -, de⟩ := M'.pair_code (i := 1) (j := 3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨k, hk, ck, -, dk⟩ := M'.pair_code (i := 2) (j := 3) (by norm_num) (by norm_num) (by norm_num)
  have a0 := code_con00 a ha (by rw [da 0 (by norm_num) 0 (by norm_num), z0, z1]; exact ds_zero.2 h01)
  obtain ⟨s', hs', e'⟩ := find es (i := 0) hs
  have b0 := code_con1 b hb s' hs' (by rw [db s' hs' 0 (by norm_num), e', z2]; exact ds_zero.2 h02)
  obtain ⟨t', ht', e''⟩ := find es (i := 0) ht
  have c0 := code_con1 c hc t' ht' (by rw [dc t' ht' 0 (by norm_num), e'', z3]; exact ds_zero.2 h03)
  exact M'.refute_sound (Or.inr rfl) (M'.good4 ha hb hc hd he hk da db dc dd de dk) can (runE a0 b0 c0
    (cd (h 1 (by norm_num) 2 (by norm_num) (by norm_num))) (ce (h 1 (by norm_num) 3 (by norm_num) (by norm_num)))
    (ck (h 2 (by norm_num) 3 (by norm_num) (by norm_num))))

/-- The matrix between two pairs in contact has a minus opposite to its zero. -/
def Opp (y : V → E) (q r : ℕ → V) : Prop := ∃ s < 2, ∃ t < 2, ∃ s' < 2, ∃ t' < 2, s' ≠ s ∧ t' ≠ t ∧ ⟪y (q s), y (r t)⟫_ℝ = 0 ∧ ⟪y (q s'), y (r t')⟫_ℝ < 0

theorem code_opp : ∀ m < 15, ∀ s < 2, ∀ t < 2, dig m s t = 0 → (dig m (1 - s) (1 - t) = 2 ↔ ¬m < 4) := by decide +kernel
theorem code_zero : ∀ m ∈ con, ∃ s < 2, ∃ t < 2, dig m s t = 0 := by decide +kernel
theorem con00_con : ∀ m ∈ con00, m ∈ con := by decide
theorem code_nine : ∀ m ∈ con00, ¬m < 4 → m = 9 := by decide

/-- The common part of rows C and D, with the contacts between {0, 1} and {2, 3} of the first kind except perhaps the first. -/
theorem four_pairs' (M : SignModel y 4 f p g C) (c01 : ¬C 0 1) (c02 : C 0 2) (c03 : C 0 3) (c12 : C 1 2) (c13 : C 1 3)
    (hO : Opp y (p 0) (p 2) ∨ (¬Opp y (p 0) (p 3) ∧ ¬Opp y (p 1) (p 2) ∧ ¬Opp y (p 1) (p 3)))
    (h : ∀ a ∈ non, ∀ b ∈ con00, ∀ c ∈ con1, ∀ d ∈ con0, ∀ e ∈ con, ∀ k, (C 2 3 → k ∈ con) → (¬C 2 3 → k ∈ non) →
      (b = 9 ∨ (c < 4 ∧ d < 4 ∧ e < 4)) → refute 4 f (arr4 a b c d e k) = true) : False := by
  obtain ⟨s0, hs0, s2, hs2, h02⟩ := M.pp_con 0 (by norm_num) 2 (by norm_num) (by norm_num) c02
  obtain ⟨s1, hs1, t, ht, h12⟩ := M.pp_con 1 (by norm_num) 2 (by norm_num) (by norm_num) c12
  obtain ⟨s, hs, s3, hs3, h03⟩ := M.pp_con 0 (by norm_num) 3 (by norm_num) (by norm_num) c03
  obtain ⟨p', g', M', can, e0, es⟩ := M.normalize le_rfl (fun i => if i = 0 then s0 else if i = 1 then s1 else if i = 2 then s2 else s3)
    (fun i => by split_ifs <;> assumption)
  have z0 : p' 0 0 = p 0 s0 := e0 0
  have z1 : p' 1 0 = p 1 s1 := e0 1
  have z2 : p' 2 0 = p 2 s2 := e0 2
  have z3 : p' 3 0 = p 3 s3 := e0 3
  obtain ⟨a, ha, -, ca, da⟩ := M'.pair_code (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b, hb, -, -, db⟩ := M'.pair_code (i := 0) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c, hc, cc, -, dc⟩ := M'.pair_code (i := 0) (j := 3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨d, hd, cd, -, dd⟩ := M'.pair_code (i := 1) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e, he, ce, -, de⟩ := M'.pair_code (i := 1) (j := 3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨k, hk, ck, nk, dk⟩ := M'.pair_code (i := 2) (j := 3) (by norm_num) (by norm_num) (by norm_num)
  have b0 := code_con00 b hb (by rw [db 0 (by norm_num) 0 (by norm_num), z0, z2]; exact ds_zero.2 h02)
  obtain ⟨t', ht', e'⟩ := find es (i := 2) ht
  have d0 := code_con0 d hd t' ht' (by rw [dd 0 (by norm_num) t' ht', e', z1]; exact ds_zero.2 h12)
  obtain ⟨s', hs', e''⟩ := find es (i := 0) hs
  have c0 := code_con1 c hc s' hs' (by rw [dc s' hs' 0 (by norm_num), e'', z3]; exact ds_zero.2 h03)
  -- the kind of a contact does not depend on the numbers
  have opp : ∀ i < 4, ∀ j < 4, ∀ m, m < 15 → m ∈ con → (∀ s < 2, ∀ t < 2, dig m s t = ds y (p' i s) (p' j t)) → (Opp y (p i) (p j) ↔ ¬m < 4) := by
    intro i hi j hj m hm hmc dm
    constructor
    · rintro ⟨s, hs, t, ht, s', hs', t', ht', n1, n2, h1, h2⟩
      obtain ⟨u, hu, eu⟩ := find es (i := i) hs
      obtain ⟨w, hw, ew⟩ := find es (i := j) ht
      obtain ⟨u', hu', eu'⟩ := find es (i := i) hs'
      obtain ⟨w', hw', ew'⟩ := find es (i := j) ht'
      have d1 : dig m u w = 0 := by rw [dm u hu w hw, eu, ew]; exact ds_zero.2 h1
      have d2 : dig m u' w' = 2 := by rw [dm u' hu' w' hw', eu', ew']; exact sg_two.2 h2
      have nn : u' ≠ u ∧ w' ≠ w := 
        ⟨fun h => n1 (M.p_ne i hi s' hs' i hi s hs (by rw [← eu', ← eu, h])).2, fun h => n2 (M.p_ne j hj t' ht' j hj t ht (by rw [← ew', ← ew, h])).2⟩
      have := (code_opp m hm u hu w hw d1).1 (by rw [← other hu' hu nn.1, ← other hw' hw nn.2]; exact d2)
      exact this
    · intro hm4
      obtain ⟨s, hs, t, ht, h0⟩ : ∃ s < 2, ∃ t < 2, dig m s t = 0 := code_zero m hmc
      have h2 := (code_opp m hm s hs t ht h0).2 hm4
      obtain ⟨u, hu, eu, hu2⟩ := es i s hs
      obtain ⟨w, hw, ew, hw2⟩ := es j t ht
      obtain ⟨u', hu', eu', nu⟩ := hu2 (1 - s) (by omega) (by omega)
      obtain ⟨w', hw', ew', nw⟩ := hw2 (1 - t) (by omega) (by omega)
      rw [dm s hs t ht] at h0
      rw [dm _ (by omega) _ (by omega)] at h2
      exact ⟨u, hu, w, hw, u', hu', w', hw', nu, nw, by rw [eu, ew]; exact ds_zero.1 h0, by rw [eu', ew']; exact sg_two.1 h2⟩
  refine M'.refute_sound (Or.inr rfl) (M'.good4 ha hb hc hd he hk da db dc dd de dk) can (h a (ca c01) b b0 c c0 d d0 e (ce c13) k ck nk ?_)
  rcases hO with hO | ⟨o1, o2, o3⟩
  · exact Or.inl (code_nine b b0 ((opp 0 (by norm_num) 2 (by norm_num) b hb (con00_con b b0) db).1 hO))
  · rw [opp 0 (by norm_num) 3 (by norm_num) c hc (cc c03) dc, not_not] at o1
    rw [opp 1 (by norm_num) 2 (by norm_num) d hd (cd c12) dd, not_not] at o2
    rw [opp 1 (by norm_num) 3 (by norm_num) e he (ce c13) de, not_not] at o3
    exact Or.inr ⟨o1, o2, o3⟩

theorem SignModel.symm (M : SignModel y b f p g C) {i j : ℕ} (hi : i < b) (hj : j < b) (hij : i ≠ j) (h : C i j) : C j i := by
  by_contra hcon
  obtain ⟨s, hs, t, ht, h0⟩ := M.pp_con i hi j hj hij h
  exact M.pp_non j hj i hi hij.symm hcon t ht s hs (by rw [real_inner_comm]; exact h0)

def s01 (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else i
def s23 (i : ℕ) : ℕ := if i = 2 then 3 else if i = 3 then 2 else i
theorem s01_lt : ∀ i < 4, s01 i < 4 := by decide
theorem s23_lt : ∀ i < 4, s23 i < 4 := by decide
theorem s01_inj : ∀ i < 4, ∀ j < 4, s01 i = s01 j → i = j := by decide
theorem s23_inj : ∀ i < 4, ∀ j < 4, s23 i = s23 j → i = j := by decide

/-- The common part of rows C and D. -/
theorem four_pairs (M : SignModel y 4 f p g C) (c01 : ¬C 0 1) (c02 : C 0 2) (c03 : C 0 3) (c12 : C 1 2) (c13 : C 1 3)
    (h : ∀ a ∈ non, ∀ b ∈ con00, ∀ c ∈ con1, ∀ d ∈ con0, ∀ e ∈ con, ∀ k, (C 2 3 → k ∈ con) → (¬C 2 3 → k ∈ non) →
      (b = 9 ∨ (c < 4 ∧ d < 4 ∧ e < 4)) → refute 4 f (arr4 a b c d e k) = true) : False := by
  have c10 : ¬C 1 0 := fun h => c01 (M.symm (by norm_num) (by norm_num) (by norm_num) h)
  have h32 : C 3 2 ↔ C 2 3 := ⟨M.symm (by norm_num) (by norm_num) (by norm_num), M.symm (by norm_num) (by norm_num) (by norm_num)⟩
  by_cases o1 : Opp y (p 0) (p 2)
  · exact four_pairs' M c01 c02 c03 c12 c13 (Or.inl o1) h
  by_cases o2 : Opp y (p 0) (p 3)
  · refine four_pairs' (M.perm s23 s23_lt s23_inj) c01 c03 c02 c13 c12 (Or.inl o2) ?_
    change ∀ a ∈ non, ∀ b ∈ con00, ∀ c ∈ con1, ∀ d ∈ con0, ∀ e ∈ con, ∀ k, (C 3 2 → k ∈ con) → (¬C 3 2 → k ∈ non) → _
    rw [h32]; exact h
  by_cases o3 : Opp y (p 1) (p 2)
  · exact four_pairs' (M.perm s01 s01_lt s01_inj) c10 c12 c13 c02 c03 (Or.inl o3) h
  by_cases o4 : Opp y (p 1) (p 3)
  · refine four_pairs' ((M.perm s01 s01_lt s01_inj).perm s23 s23_lt s23_inj) c10 c13 c12 c03 c02 (Or.inl o4) ?_
    change ∀ a ∈ non, ∀ b ∈ con00, ∀ c ∈ con1, ∀ d ∈ con0, ∀ e ∈ con, ∀ k, (C 3 2 → k ∈ con) → (¬C 3 2 → k ∈ non) → _
    rw [h32]; exact h
  · exact four_pairs' M c01 c02 c03 c12 c13 (Or.inr ⟨o2, o3, o4⟩) h

/-- **Row C**: four pairs, the first two not in contact, and three full triples; all other contacts. -/
theorem no_C {g : Fin 3 → ℕ → V} (M : SignModel y 4 3 p g C) (c01 : ¬C 0 1) (c02 : C 0 2) (c03 : C 0 3) (c12 : C 1 2) (c13 : C 1 3)
    (c23 : C 2 3) : False :=
  four_pairs M c01 c02 c03 c12 c13 fun _ ha _ hb _ hc _ hd _ he _ hk _ h9 => runC ha hb hc hd he (hk c23) h9

/-- **Row D**: four pairs, 0 and 1 not in contact, 2 and 3 not in contact, and four full triples; all other contacts. -/
theorem no_D {g : Fin 4 → ℕ → V} (M : SignModel y 4 4 p g C) (c01 : ¬C 0 1) (c02 : C 0 2) (c03 : C 0 3) (c12 : C 1 2) (c13 : C 1 3)
    (c23 : ¬C 2 3) : False :=
  four_pairs M c01 c02 c03 c12 c13 fun _ ha _ hb _ hc _ hd _ he _ _ hk h9 => runD ha hb hc hd he (hk c23) h9

end EightMargin
