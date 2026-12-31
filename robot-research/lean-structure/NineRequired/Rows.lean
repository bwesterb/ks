import NineRequired.SignSound
import NineRequired.Runs.A
import NineRequired.Runs.B
import NineRequired.Runs.C4
import NineRequired.Runs.C5
import NineRequired.Runs.C6
import NineRequired.Runs.C7
import NineRequired.Runs.C8
import NineRequired.Runs.D4
import NineRequired.Runs.D5
import NineRequired.Runs.D6
import NineRequired.Runs.D7
import NineRequired.Runs.D8

/-!
# The four contact patterns of 027c are impossible

`no_A`, `no_B`, `no_C`, `no_D`: the rows of the table in 027c.
-/

open scoped InnerProductSpace
open TriangleRules

namespace NineRequired

theorem canon_perm : ∀ c : Fin 4 → Fin 3, ∃ σ : Equiv.Perm (Fin 3), ∀ i, (σ (c i)).val = 0 ∨ ∃ i' < i, (σ (c i)).val ≤ (σ (c i')).val + 1 := by
  decide +kernel

variable {V : Type} {y : V → E} {u : E} {b f : ℕ} {p : ℕ → ℕ → V} {g : Fin f → ℕ → V} {C : ℕ → ℕ → Prop}

namespace SignModel

theorem uniq_pg (M : SignModel y u b f p g C) {i : ℕ} (hi : i < b) (j : Fin f) {s t s' t' : ℕ} (hs : s < 2) (ht : t < 3) (hs' : s' < 2)
    (ht' : t' < 3) (h : ⟪y (p i s), y (g j t)⟫_ℝ = 0) (h' : ⟪y (p i s'), y (g j t')⟫_ℝ = 0) : s = s' ∧ t = t' := by
  by_cases h1 : s = s'
  · subst h1; exact ⟨rfl, M.uniq_g (M.pg_ne i hi s hs j) ht ht' h h'⟩
  · by_cases h2 : t = t'
    · subst h2; exact absurd (M.uniq_p hi (M.g_pos j t ht) hs hs' h h') h1
    · exfalso
      have hp : ⟪y (p i s'), y (p i s)⟫_ℝ = 0 := by
        have := M.p_orth i hi
        have : (s' = 0 ∧ s = 1) ∨ (s' = 1 ∧ s = 0) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · assumption
        · rw [real_inner_comm]; assumption
      exact M.no_ring (a := p i s) (c := g j t) (e := g j t') (d := p i s') (M.pg_ne i hi s hs j t' ht')
        (M.pg_ne i hi s' hs' j t ht).symm h (M.g_orth j t ht t' ht' h2) (by rw [real_inner_comm]; exact h') hp

/-- New numbers for the rays inside the contexts. -/
theorem relabel (M : SignModel y u b f p g C) (φ : ℕ → ℕ → ℕ) (π : Fin f → ℕ → ℕ) (h1 : ∀ i, ∀ s < 2, φ i s < 2)
    (h2 : ∀ i, ∀ s < 2, ∀ t < 2, φ i s = φ i t → s = t) (h3 : ∀ i, ∀ s < 2, ∃ s' < 2, φ i s' = s) (k1 : ∀ j, ∀ s < 3, π j s < 3)
    (k2 : ∀ j, ∀ s < 3, ∀ t < 3, π j s = π j t → s = t) (k3 : ∀ j, ∀ s < 3, ∃ s' < 3, π j s' = s) :
    SignModel y u b f (fun i s => p i (φ i s)) (fun j s => g j (π j s)) C where
  rays := M.rays
  unit := M.unit
  p_pos i hi s hs := M.p_pos i hi _ (h1 i s hs)
  g_pos j s hs := M.g_pos j _ (k1 j s hs)
  p_orth i hi := by
    have a0 := h1 i 0 (by norm_num); have a1 := h1 i 1 (by norm_num)
    have a2 : φ i 0 ≠ φ i 1 := fun h => by simpa using h2 i 0 (by norm_num) 1 (by norm_num) h
    have := M.p_orth i hi
    have : (φ i 0 = 0 ∧ φ i 1 = 1) ∨ (φ i 0 = 1 ∧ φ i 1 = 0) := by omega
    rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp only [e1, e2]
    · assumption
    · rw [real_inner_comm]; assumption
  p_span i hi := by
    have a0 := h1 i 0 (by norm_num); have a1 := h1 i 1 (by norm_num)
    have a2 : φ i 0 ≠ φ i 1 := fun h => by simpa using h2 i 0 (by norm_num) 1 (by norm_num) h
    have h := M.p_span i hi
    have : (φ i 0 = 0 ∧ φ i 1 = 1) ∨ (φ i 0 = 1 ∧ φ i 1 = 0) := by omega
    rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp only [e1, e2]
    · exact h
    · rw [add_comm]; exact h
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

/-- **Normal form**: a chosen ray of each pair becomes number 0; the rays of each full triple are numbered in the order of
first contact with the pairs. -/
theorem normalize (M : SignModel y u b f p g C) (hb : b ≤ 4) (z : ℕ → ℕ) (hz : ∀ i, z i < 2) :
    ∃ (p' : ℕ → ℕ → V) (g' : Fin f → ℕ → V), SignModel y u b f p' g' C ∧
      (∀ j, ∀ i < b, ∀ s < 2, ∀ t < 3, ⟪y (p' i s), y (g' j t)⟫_ℝ = 0 → t = 0 ∨
        ∃ i' < i, ∃ s' < 2, ∃ t' < 3, ⟪y (p' i' s'), y (g' j t')⟫_ℝ = 0 ∧ t ≤ t' + 1) ∧
      (∀ i, p' i 0 = p i (z i)) ∧ ∀ i, ∀ s < 2, ∃ s' < 2, p' i s' = p i s := by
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
  · -- the true column is `σ (c j i)`
    have col : ∀ j, ∀ i < b, ∃ s < 2, ⟪y (p i (φ i s)), y (g j (π j (σ j (c j i)).val))⟫_ℝ = 0 := by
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
    obtain ⟨s', hs', h⟩ := φs i s hs
    exact ⟨s', hs', by rw [h]⟩

theorem dig_swp : ∀ c < 9, ∀ s < 2, ∀ t < 2, swp c < 9 ∧ dig (swp c) t s = dig c s t := by decide

theorem good3 (M : SignModel y u 3 f p g C) {a b' c : ℕ} (ha : a < 9) (hb : b' < 9) (hc : c < 9)
    (h1 : ∀ s < 2, ∀ t < 2, dig a s t = ds y (p 0 s) (p 1 t)) (h2 : ∀ s < 2, ∀ t < 2, dig b' s t = ds y (p 0 s) (p 2 t))
    (h3 : ∀ s < 2, ∀ t < 2, dig c s t = ds y (p 1 s) (p 2 t)) : M.Good (arr3 a b' c) := by
  intro i hi j hj hij
  have sw : ∀ (c : ℕ), c < 9 → ∀ (q r : ℕ → V), (∀ s < 2, ∀ t < 2, dig c s t = ds y (q s) (r t)) →
      swp c < 9 ∧ ∀ s < 2, ∀ t < 2, dig (swp c) s t = ds y (r s) (q t) := fun c hc q r h =>
    ⟨(dig_swp c hc 0 (by norm_num) 0 (by norm_num)).1, fun s hs t ht => by rw [(dig_swp c hc t ht s hs).2, h t ht s hs, ds_comm]⟩
  interval_cases i <;> interval_cases j <;>
    first
    | exact absurd rfl hij
    | exact ⟨ha, h1⟩
    | exact ⟨hb, h2⟩
    | exact ⟨hc, h3⟩
    | exact sw a ha _ _ h1
    | exact sw b' hb _ _ h2
    | exact sw c hc _ _ h3

theorem good4 (M : SignModel y u 4 f p g C) {a b' c d e k : ℕ} (ha : a < 9) (hb : b' < 9) (hc : c < 9) (hd : d < 9) (he : e < 9)
    (hk : k < 9)
    (h1 : ∀ s < 2, ∀ t < 2, dig a s t = ds y (p 0 s) (p 1 t)) (h2 : ∀ s < 2, ∀ t < 2, dig b' s t = ds y (p 0 s) (p 2 t))
    (h3 : ∀ s < 2, ∀ t < 2, dig c s t = ds y (p 0 s) (p 3 t)) (h4 : ∀ s < 2, ∀ t < 2, dig d s t = ds y (p 1 s) (p 2 t))
    (h5 : ∀ s < 2, ∀ t < 2, dig e s t = ds y (p 1 s) (p 3 t)) (h6 : ∀ s < 2, ∀ t < 2, dig k s t = ds y (p 2 s) (p 3 t)) :
    M.Good (arr4 a b' c d e k) := by
  intro i hi j hj hij
  have sw : ∀ (c : ℕ), c < 9 → ∀ (q r : ℕ → V), (∀ s < 2, ∀ t < 2, dig c s t = ds y (q s) (r t)) →
      swp c < 9 ∧ ∀ s < 2, ∀ t < 2, dig (swp c) s t = ds y (r s) (q t) := fun c hc q r h =>
    ⟨(dig_swp c hc 0 (by norm_num) 0 (by norm_num)).1, fun s hs t ht => by rw [(dig_swp c hc t ht s hs).2, h t ht s hs, ds_comm]⟩
  interval_cases i <;> interval_cases j <;>
    first
    | exact absurd rfl hij
    | exact ⟨ha, h1⟩
    | exact ⟨hb, h2⟩
    | exact ⟨hc, h3⟩
    | exact ⟨hd, h4⟩
    | exact ⟨he, h5⟩
    | exact ⟨hk, h6⟩
    | exact sw a ha _ _ h1
    | exact sw b' hb _ _ h2
    | exact sw c hc _ _ h3
    | exact sw d hd _ _ h4
    | exact sw e he _ _ h5
    | exact sw k hk _ _ h6

theorem dig_zero : ∀ c < 9, ∀ s < 2, ∀ t < 2, dig c s t = 0 → c = s + 2 * t := by decide

end SignModel

open SignModel

theorem mem_con {c : ℕ} (h : c < 4) : c ∈ con := by unfold con; interval_cases c <;> simp
theorem mem_non {c : ℕ} (h : 4 ≤ c) (h' : c < 9) : c ∈ non := by unfold non; interval_cases c <;> simp
theorem mem_con0 {c t : ℕ} (ht : t < 2) (h : c = 0 + 2 * t) : c ∈ con0 := by unfold con0; interval_cases t <;> simp [h]
theorem mem_con1 {c s : ℕ} (hs : s < 2) (h : c = s + 2 * 0) : c ∈ con1 := by unfold con1; interval_cases s <;> simp [h]

theorem runA {b c : ℕ} (hb : b ∈ con1) (hc : c ∈ con) : refute 3 4 (arr3 0 b c) = true := by
  have := rowA_ok; unfold rowA at this
  exact List.all_eq_true.1 (List.all_eq_true.1 this b hb) c hc

theorem runB {a c : ℕ} (ha : a ∈ non) (hc : c ∈ con0) : refute 3 5 (arr3 a 0 c) = true := by
  have : rowB a = true := by
    simp only [non, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    exacts [rowB_ok4, rowB_ok5, rowB_ok6, rowB_ok7, rowB_ok8]
  exact List.all_eq_true.1 this c hc

theorem runC {a b d e k : ℕ} (ha : a ∈ non) (hb : b ∈ con1) (hd : d ∈ con0) (he : e ∈ con) (hk : k ∈ con) :
    refute 4 3 (arr4 a 0 b d e k) = true := by
  have : rowC a b d = true := by
    simp only [non, con0, con1, List.mem_cons, List.not_mem_nil, or_false] at ha hb hd
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hd with rfl | rfl
    exacts [rowC_ok400, rowC_ok402, rowC_ok410, rowC_ok412, rowC_ok500, rowC_ok502, rowC_ok510, rowC_ok512, rowC_ok600, rowC_ok602, rowC_ok610, rowC_ok612, rowC_ok700, rowC_ok702, rowC_ok710, rowC_ok712, rowC_ok800, rowC_ok802, rowC_ok810, rowC_ok812]
  exact List.all_eq_true.1 (List.all_eq_true.1 this e he) k hk

theorem runD {a b d e k : ℕ} (ha : a ∈ non) (hb : b ∈ con1) (hd : d ∈ con0) (he : e ∈ con) (hk : k ∈ non) :
    refute 4 4 (arr4 a 0 b d e k) = true := by
  have : rowD a k b d = true := by
    simp only [non, con0, con1, List.mem_cons, List.not_mem_nil, or_false] at ha hb hd hk
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl <;>
      rcases hd with rfl | rfl
    exacts [rowD_ok4400, rowD_ok4402, rowD_ok4410, rowD_ok4412, rowD_ok4500, rowD_ok4502, rowD_ok4510, rowD_ok4512, rowD_ok4600, rowD_ok4602,
      rowD_ok4610, rowD_ok4612, rowD_ok4700, rowD_ok4702, rowD_ok4710, rowD_ok4712, rowD_ok4800, rowD_ok4802, rowD_ok4810, rowD_ok4812,
      rowD_ok5400, rowD_ok5402, rowD_ok5410, rowD_ok5412, rowD_ok5500, rowD_ok5502, rowD_ok5510, rowD_ok5512, rowD_ok5600, rowD_ok5602,
      rowD_ok5610, rowD_ok5612, rowD_ok5700, rowD_ok5702, rowD_ok5710, rowD_ok5712, rowD_ok5800, rowD_ok5802, rowD_ok5810, rowD_ok5812,
      rowD_ok6400, rowD_ok6402, rowD_ok6410, rowD_ok6412, rowD_ok6500, rowD_ok6502, rowD_ok6510, rowD_ok6512, rowD_ok6600, rowD_ok6602,
      rowD_ok6610, rowD_ok6612, rowD_ok6700, rowD_ok6702, rowD_ok6710, rowD_ok6712, rowD_ok6800, rowD_ok6802, rowD_ok6810, rowD_ok6812,
      rowD_ok7400, rowD_ok7402, rowD_ok7410, rowD_ok7412, rowD_ok7500, rowD_ok7502, rowD_ok7510, rowD_ok7512, rowD_ok7600, rowD_ok7602,
      rowD_ok7610, rowD_ok7612, rowD_ok7700, rowD_ok7702, rowD_ok7710, rowD_ok7712, rowD_ok7800, rowD_ok7802, rowD_ok7810, rowD_ok7812,
      rowD_ok8400, rowD_ok8402, rowD_ok8410, rowD_ok8412, rowD_ok8500, rowD_ok8502, rowD_ok8510, rowD_ok8512, rowD_ok8600, rowD_ok8602,
      rowD_ok8610, rowD_ok8612, rowD_ok8700, rowD_ok8702, rowD_ok8710, rowD_ok8712, rowD_ok8800, rowD_ok8802, rowD_ok8810, rowD_ok8812]
  exact List.all_eq_true.1 this e he

/-- **Row A**: three pairs and four full triples cannot all be in contact. -/
theorem no_A {g : Fin 4 → ℕ → V} (M : SignModel y u 3 4 p g C) (c01 : C 0 1) (c02 : C 0 2) (c12 : C 1 2) : False := by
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
  have a0 : a = 0 := dig_zero a ha 0 (by norm_num) 0 (by norm_num) (by
    rw [da 0 (by norm_num) 0 (by norm_num), z0, z1]; exact ds_zero.2 h01)
  obtain ⟨s', hs', e'⟩ := es 0 s hs
  have b0 := dig_zero b hb s' hs' 0 (by norm_num) (by rw [db s' hs' 0 (by norm_num), e', z2]; exact ds_zero.2 h02)
  subst a0
  exact M'.refute_sound (M'.good3 ha hb hc da db dc) can (runA (mem_con1 hs' b0) (mem_con (cc c12)))

/-- **Row B**: three pairs, the first two not in contact, and five full triples; all other contacts. -/
theorem no_B {g : Fin 5 → ℕ → V} (M : SignModel y u 3 5 p g C) (c01 : ¬C 0 1) (c02 : C 0 2) (c12 : C 1 2) : False := by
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
  have b0 : b = 0 := dig_zero b hb 0 (by norm_num) 0 (by norm_num) (by
    rw [db 0 (by norm_num) 0 (by norm_num), z0, z2]; exact ds_zero.2 h02)
  obtain ⟨t', ht', e'⟩ := es 2 t ht
  have c0 := dig_zero c hc 0 (by norm_num) t' ht' (by rw [dc 0 (by norm_num) t' ht', e', z1]; exact ds_zero.2 h12)
  subst b0
  exact M'.refute_sound (M'.good3 ha hb hc da db dc) can (runB (mem_non (ca c01) ha) (mem_con0 ht' c0))

/-- The common part of rows C and D. -/
theorem four_pairs (M : SignModel y u 4 f p g C) (c01 : ¬C 0 1) (c02 : C 0 2) (c03 : C 0 3) (c12 : C 1 2) (c13 : C 1 3)
    (h : ∀ a ∈ non, ∀ b ∈ con1, ∀ d ∈ con0, ∀ e ∈ con, ∀ k < 9, (C 2 3 → k ∈ con) → (¬C 2 3 → k ∈ non) →
      refute 4 f (arr4 a 0 b d e k) = true) : False := by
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
  obtain ⟨c, hc, -, -, dc⟩ := M'.pair_code (i := 0) (j := 3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨d, hd, -, -, dd⟩ := M'.pair_code (i := 1) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e, he, ce, -, de⟩ := M'.pair_code (i := 1) (j := 3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨k, hk, ck, nk, dk⟩ := M'.pair_code (i := 2) (j := 3) (by norm_num) (by norm_num) (by norm_num)
  have b0 : b = 0 := dig_zero b hb 0 (by norm_num) 0 (by norm_num) (by
    rw [db 0 (by norm_num) 0 (by norm_num), z0, z2]; exact ds_zero.2 h02)
  obtain ⟨t', ht', e'⟩ := es 2 t ht
  have d0 := dig_zero d hd 0 (by norm_num) t' ht' (by rw [dd 0 (by norm_num) t' ht', e', z1]; exact ds_zero.2 h12)
  obtain ⟨s', hs', e''⟩ := es 0 s hs
  have c0 := dig_zero c hc s' hs' 0 (by norm_num) (by rw [dc s' hs' 0 (by norm_num), e'', z3]; exact ds_zero.2 h03)
  subst b0
  exact M'.refute_sound (M'.good4 ha hb hc hd he hk da db dc dd de dk) can (h a (mem_non (ca c01) ha) c (mem_con1 hs' c0) d
    (mem_con0 ht' d0) e (mem_con (ce c13)) k hk (fun h => mem_con (ck h)) (fun h => mem_non (nk h) hk))

/-- **Row C**: four pairs, the first two not in contact, and three full triples; all other contacts. -/
theorem no_C {g : Fin 3 → ℕ → V} (M : SignModel y u 4 3 p g C) (c01 : ¬C 0 1) (c02 : C 0 2) (c03 : C 0 3) (c12 : C 1 2) (c13 : C 1 3) (c23 : C 2 3) : False :=
  four_pairs M c01 c02 c03 c12 c13 fun _ ha _ hb _ hd _ he _ _ hk _ => runC ha hb hd he (hk c23)

/-- **Row D**: four pairs, 0 and 1 not in contact, 2 and 3 not in contact, and four full triples; all other contacts. -/
theorem no_D {g : Fin 4 → ℕ → V} (M : SignModel y u 4 4 p g C) (c01 : ¬C 0 1) (c02 : C 0 2) (c03 : C 0 3) (c12 : C 1 2) (c13 : C 1 3) (c23 : ¬C 2 3) : False :=
  four_pairs M c01 c02 c03 c12 c13 fun _ ha _ hb _ hd _ he _ _ _ hk => runD ha hb hd he (hk c23)

end NineRequired
