import TwelveEquality.Completion

/-!
# From a system with at most twelve interior rays to the standard form (math-model 047b, section 1)

As `TwelveInterior/Arrange.lean`, now with twelve rays and with the frame (a signed permutation of the given one).
New: `used_of`, "no isolated interior ray", from the theorem of math-model 047.
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior

namespace TwelveEquality

lemma SignedPerm.rfl {e : Fin 3 → E} : SignedPerm e e := ⟨1, fun _ => 1, by simp, by simp⟩

lemma SignedPerm.trans {e f g : Fin 3 → E} (h : SignedPerm e f) (h' : SignedPerm f g) : SignedPerm e g := by
  obtain ⟨σ, ε, h1, h2⟩ := h
  obtain ⟨τ, δ, h3, h4⟩ := h'
  refine ⟨τ.trans σ, fun i => δ i * ε (τ i), fun i => ?_, fun i => ?_⟩
  · rcases h3 i with a | a <;> rcases h1 (τ i) with b | b <;> simp [a, b]
  · rw [h4, h2, smul_smul]; simp

/-- Some signed permutation of `e₀` has `a, b, c, d` members of `R` in its octants. -/
def Moves (e₀ : Fin 3 → E) (R : Finset E) (a b c d : ℕ) : Prop :=
  ∃ e : Fin 3 → E, (Orthonormal ℝ e ∧ (∀ r, (∀ i, coords e₀ r i ≠ 0) ↔ ∀ i, coords e r i ≠ 0) ∧ SignedPerm e₀ e) ∧
    cnt R e 0 = a ∧ cnt R e 1 = b ∧ cnt R e 2 = c ∧ cnt R e 3 = d

lemma moves12 {e₀ : Fin 3 → E} {R : Finset E} {a b c d : ℕ} (h : Moves e₀ R a b c d) : Moves e₀ R a c b d := by
  obtain ⟨e, ⟨he, hk, hs⟩, rfl, rfl, rfl, rfl⟩ := h
  have key : ∀ r, (∀ i, coords e r i ≠ 0) ↔ ∀ i, coords (e ∘ Equiv.swap 0 1) r i ≠ 0 := by
    intro r; simp only [Fin.forall_fin_succ, coords, Function.comp]; simp; tauto
  refine ⟨e ∘ Equiv.swap 0 1, ⟨swap_axes he _, fun r => (hk r).trans (key r), hs.trans ⟨Equiv.swap 0 1, fun _ => 1, by simp, by simp⟩⟩, ?_, ?_, ?_, ?_⟩ <;>
  · refine (cnt_congr key fun r hr => ?_).symm
    rw [octV_eq hr, octV_eq ((key r).1 hr)]
    have h0 := hr 0; have h1 := hr 1; have h2 := hr 2
    have e0 : coords (e ∘ Equiv.swap 0 1) r 0 = coords e r 1 := by simp [coords]
    have e1 : coords (e ∘ Equiv.swap 0 1) r 1 = coords e r 0 := by simp [coords]
    have e2 : coords (e ∘ Equiv.swap 0 1) r 2 = coords e r 2 := by
      simp [coords, Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide) (show (2 : Fin 3) ≠ 1 by decide)]
    rw [e0, e1, e2]
    rcases lt_or_gt_of_ne h0 with a | a <;> rcases lt_or_gt_of_ne h1 with b | b <;>
      rcases lt_or_gt_of_ne h2 with c | c <;> simp [mul_pos_iff, a, b, c, not_lt_of_gt a, not_lt_of_gt b, not_lt_of_gt c]

lemma moves23 {e₀ : Fin 3 → E} {R : Finset E} {a b c d : ℕ} (h : Moves e₀ R a b c d) : Moves e₀ R a b d c := by
  obtain ⟨e, ⟨he, hk, hs⟩, rfl, rfl, rfl, rfl⟩ := h
  have key : ∀ r, (∀ i, coords e r i ≠ 0) ↔ ∀ i, coords (e ∘ Equiv.swap 1 2) r i ≠ 0 := by
    intro r
    have : ∀ p : Fin 3 → Prop, (∀ i, p i) ↔ ∀ i, p (Equiv.swap 1 2 i) := fun p =>
      ((Equiv.swap (1 : Fin 3) 2).forall_congr_left (p := fun i => p (Equiv.swap 1 2 i))).symm.trans
        Iff.rfl |>.symm.trans (by simp) |>.symm
    exact this fun i => coords e r i ≠ 0
  refine ⟨e ∘ Equiv.swap 1 2, ⟨swap_axes he _, fun r => (hk r).trans (key r), hs.trans ⟨Equiv.swap 1 2, fun _ => 1, by simp, by simp⟩⟩, ?_, ?_, ?_, ?_⟩ <;>
  · refine (cnt_congr key fun r hr => ?_).symm
    rw [octV_eq hr, octV_eq ((key r).1 hr)]
    have h0 := hr 0; have h1 := hr 1; have h2 := hr 2
    have e0 : coords (e ∘ Equiv.swap 1 2) r 0 = coords e r 0 := by
      simp [coords, Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide)]
    have e1 : coords (e ∘ Equiv.swap 1 2) r 1 = coords e r 2 := by simp [coords]
    have e2 : coords (e ∘ Equiv.swap 1 2) r 2 = coords e r 1 := by simp [coords]
    rw [e0, e1, e2]
    rcases lt_or_gt_of_ne h0 with a | a <;> rcases lt_or_gt_of_ne h1 with b | b <;>
      rcases lt_or_gt_of_ne h2 with c | c <;> simp [mul_pos_iff, a, b, c, not_lt_of_gt a, not_lt_of_gt b, not_lt_of_gt c]

lemma moves01 {e₀ : Fin 3 → E} {R : Finset E} {a b c d : ℕ} (h : Moves e₀ R a b c d) : Moves e₀ R b a c d := by
  suffices h : Moves e₀ R b a d c from moves23 h
  obtain ⟨e, ⟨he, hk, hs⟩, rfl, rfl, rfl, rfl⟩ := h
  let f : Fin 3 → E := ![-e 0, e 1, e 2]
  have f0 : ∀ r, coords f r 0 = -coords e r 0 := fun r => by simp [coords, f]
  have f1 : ∀ r, coords f r 1 = coords e r 1 := fun r => by simp [coords, f]
  have f2 : ∀ r, coords f r 2 = coords e r 2 := fun r => by simp [coords, f]
  have hf : Orthonormal ℝ f := by
    have o : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℝ = 0 := fun i j h => he.2 h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [f, he.1]
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [f, o]
  have key : ∀ r, (∀ i, coords e r i ≠ 0) ↔ ∀ i, coords f r i ≠ 0 := by
    intro r; simp only [Fin.forall_fin_succ]; simp [f0, f1, f2]
  refine ⟨f, ⟨hf, fun r => (hk r).trans (key r), hs.trans ⟨1, ![-1, 1, 1], fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [f]⟩⟩, ?_, ?_, ?_, ?_⟩ <;>
  · refine (cnt_congr key fun r hr => ?_).symm
    rw [octV_eq hr, octV_eq ((key r).1 hr), f0, f1, f2]
    have h0 := hr 0; have h1 := hr 1; have h2 := hr 2
    rcases lt_or_gt_of_ne h0 with a | a <;> rcases lt_or_gt_of_ne h1 with b | b <;>
      rcases lt_or_gt_of_ne h2 with c | c <;> simp [mul_pos_iff, mul_neg_iff, a, b, c, not_lt_of_gt a, not_lt_of_gt b, not_lt_of_gt c]

/-- By a change of the frame the numbers in the octants become increasing. -/
lemma exists_sorted {e₀ : Fin 3 → E} {R : Finset E} : ∀ a b c d : ℕ, Moves e₀ R a b c d →
    ∃ a b c d, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ Moves e₀ R a b c d := by
  suffices h : ∀ n a b c d : ℕ, 3 * a + 2 * b + c = n → Moves e₀ R a b c d →
      ∃ a b c d, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ Moves e₀ R a b c d from fun a b c d => h _ a b c d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c d hn h
    by_cases h1 : a ≤ b
    · by_cases h2 : b ≤ c
      · by_cases h3 : c ≤ d
        · exact ⟨a, b, c, d, h1, h2, h3, h⟩
        · exact ih _ (by omega) a b d c rfl (moves23 h)
      · exact ih _ (by omega) a c b d rfl (moves12 h)
    · exact ih _ (by omega) b a c d rfl (moves01 h)

/-! ### Every interior ray is used -/

/-- A base with an interior ray `u`: three interior rays, or a side edge and a plane ray. -/
lemma base_int {u v w : Vec} (hu : ∀ i, u i ≠ 0) (v0 : v ≠ 0) (w0 : w ≠ 0) (uv : dot u v = 0) (uw : dot u w = 0)
    (vw : dot v w = 0) : ((∀ i, v i ≠ 0) ∧ ∀ i, w i ≠ 0) ∨ (∃ i, Same i u v ∧ ∀ i, v i ≠ 0) ∨
      ∃ i, Same i u w ∧ ∀ i, w i ≠ 0 := by
  have vu : dot v u = 0 := by rw [dot_comm]; exact uv
  have wu : dot w u = 0 := by rw [dot_comm]; exact uw
  have wv : dot w v = 0 := by rw [dot_comm]; exact vw
  have u0 : u ≠ 0 := fun h => hu 0 (by simp [h])
  rcases classify v0 with hv | ⟨i, hv⟩ | ⟨b, hv⟩
  · rcases classify w0 with hw | ⟨i, hw⟩ | ⟨b, hw⟩
    · exact Or.inl ⟨hv, hw⟩
    · exact Or.inr (Or.inl ⟨i, same_of_dot hw wu wv, hv⟩)
    · exact absurd (hw.zero wu) (hu b)
  · rcases hv.of_dot vw w0 with hw | hw | hw
    · exact Or.inr (Or.inr ⟨i, same_of_dot hv vu vw, hw⟩)
    · obtain ⟨j, hj⟩ := exists_ne i
      exact absurd ((ax_of_two u0 hv hw vw vu wu).2 j hj) (hu j)
    · exact absurd (hw.zero wu) (hu i)
  · exact absurd (hv.zero vu) (hu b)

/-- **No isolated interior ray** (section 1): a ray `p k` in no base of the system could be left out, and eleven
interior rays are not enough (math-model 047). -/
lemma used_of {V : Type*} {x : V → E} {T : Finset (Finset V)} (hT : Realizes x T)
    (hK : VectorUncolourable x T) {e : Fin 3 → E} (he : Orthonormal ℝ e) {p : ℕ → ℝ × ℝ}
    (nz : ∀ k < 12, Nz (p k))
    (cover : ∀ v, (∀ i, coords e (x v) i ≠ 0) → ∃ k < 12, ∃ c : ℝ, c ≠ 0 ∧ coords e (x v) = c • vec (p k)) :
    ∀ k < 12, (∃ i < 12, ∃ j < 12, dot (vec (p k)) (vec (p i)) = 0 ∧ dot (vec (p k)) (vec (p j)) = 0 ∧
      dot (vec (p i)) (vec (p j)) = 0) ∨ ∃ i : Fin 3, ∃ j < 12, Side i (vec (p k)) (vec (p j)) := by
  classical
  intro k hk
  by_contra hn
  push Not at hn
  obtain ⟨n1, n2⟩ := hn
  let bad : V → Prop := fun v => ∃ c : ℝ, c ≠ 0 ∧ coords e (x v) = c • vec (p k)
  have key : ∀ t ∈ T, ∀ v ∈ t, ¬bad v := by
    rintro t ht u hu ⟨c, hc, h⟩
    obtain ⟨h3, h0, ho⟩ := hT t ht
    obtain ⟨v, w, vw, h4⟩ := Finset.card_eq_two.1 (show (t.erase u).card = 2 by rw [Finset.card_erase_of_mem hu, h3])
    have hv : v ∈ t.erase u := by rw [h4]; simp
    have hw : w ∈ t.erase u := by rw [h4]; simp
    obtain ⟨vu, hv⟩ := Finset.mem_erase.1 hv
    obtain ⟨wu, hw⟩ := Finset.mem_erase.1 hw
    have d1 := ho u hu v hv (Ne.symm vu)
    have d2 := ho u hu w hw (Ne.symm wu)
    have d3 := ho v hv w hw vw
    rw [inner_eq_dot he] at d1 d2 d3
    have ui : ∀ i, coords e (x u) i ≠ 0 := fun i => by rw [h]; exact mul_ne_zero hc (vec_ne (nz k hk) i)
    have side : ∀ z ∈ t, dot (coords e (x u)) (coords e (x z)) = 0 → ∀ i, Same i (coords e (x u)) (coords e (x z)) →
        (∀ i, coords e (x z) i ≠ 0) → False := by
      intro z _ d i hs hz
      obtain ⟨j, hj, a, ha, h'⟩ := cover z hz
      rw [h, h'] at d hs
      exact n2 i j hj ⟨dot_smul2 hc ha d, hs.smul hc ha⟩
    rcases base_int ui (coords_ne he (h0 v hv)) (coords_ne he (h0 w hw)) d1 d2 d3 with ⟨a, b⟩ | ⟨i, a, b⟩ | ⟨i, a, b⟩
    · obtain ⟨i, hi, a, ha, h1⟩ := cover v a
      obtain ⟨j, hj, b, hb, h2⟩ := cover w b
      rw [h, h1] at d1; rw [h, h2] at d2; rw [h1, h2] at d3
      exact n1 i hi j hj (dot_smul2 hc ha d1) (dot_smul2 hc hb d2) (dot_smul2 ha hb d3)
    · exact side v hv d1 i a b
    · exact side w hw d2 i a b
  let y : V → E := fun v => if bad v then e 0 else x v
  have yx : ∀ t ∈ T, ∀ v ∈ t, y v = x v := fun t ht v hv => ite_eq_right (key t ht v hv)
  have rT : Realizes y T := by
    intro t ht
    obtain ⟨h3, h0, ho⟩ := hT t ht
    exact ⟨h3, fun v hv => by rw [yx t ht v hv]; exact h0 v hv, fun v hv w hw h => by
      rw [yx t ht v hv, yx t ht w hw]; exact ho v hv w hw h⟩
  have kT : VectorUncolourable y T := by
    intro c hc
    obtain ⟨t, ht, h⟩ := hK {v | v ∈ c ∧ ¬bad v} (fun v hv w hw hvw => by
      have := hc v hv.1 w hw.1 hvw
      simp only [y] at this
      rwa [ite_eq_right hv.2, ite_eq_right hw.2] at this)
    exact ⟨t, ht, fun v hv hvc => h v hv ⟨hvc, key t ht v hv⟩⟩
  let g : ℕ → E := fun j => vec (p j) 0 • e 0 + vec (p j) 1 • e 1 + vec (p j) 2 • e 2
  have cg : ∀ j, coords e (g j) = vec (p j) := by
    have h0 : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℝ = 0 := fun i j h => he.2 h
    intro j; ext i
    simp only [coords, g, inner_add_right, inner_smul_right]
    fin_cases i <;> simp [he.1, h0]
  have := main_general rT kT he (((Finset.range 12).erase k).image g) (by
    intro v hv
    by_cases hb : bad v
    · have hv := hv 1
      simp only [y, ite_eq_left hb] at hv
      exact absurd (he.2 (by decide)) hv
    · have e1 : y v = x v := ite_eq_right hb
      obtain ⟨j, hj, c, hc, h⟩ := cover v (fun i => by have := hv i; rw [e1] at this; exact this)
      have hjk : j ≠ k := by rintro rfl; exact hb ⟨c, hc, h⟩
      refine ⟨g j, Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hjk, Finset.mem_range.2 hj⟩), c, ?_⟩
      rw [e1]
      refine eq_of_coords he ?_
      rw [h, ← cg j]; ext i; simp [coords, inner_smul_right])
  have h2 := Finset.card_image_le (s := (Finset.range 12).erase k) (f := g)
  rw [Finset.card_erase_of_mem (Finset.mem_range.2 hk), Finset.card_range] at h2
  omega

/-- **The reduction**: a system in which at most twelve rays are interior gives a `World`, in a signed
permutation `e` of the given frame. -/
theorem world_of {V : Type*} {x : V → E} {T : Finset (Finset V)} (hT : Realizes x T)
    (hK : VectorUncolourable x T) {e₀ : Fin 3 → E} (h₀ : Orthonormal ℝ e₀) (R : Finset E)
    (hR : ∀ v, (∀ i, coords e₀ (x v) i ≠ 0) → ∃ r ∈ R, ∃ c : ℝ, x v = c • r) (h11 : R.card ≤ 12) :
    ∃ n₀ n₁ n₂ n₃, n₀ ≤ n₁ ∧ n₁ ≤ n₂ ∧ n₂ ≤ n₃ ∧ n₀ + n₁ + n₂ + n₃ = 12 ∧
      ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ SignedPerm e₀ e ∧ ∃ p, World (octs n₀ n₁ n₂) p ∧
        ∀ v, (∀ i, coords e (x v) i ≠ 0) → ∃ k < 12, ∃ c : ℝ, c ≠ 0 ∧ coords e (x v) = c • vec (p k) := by
  classical
  obtain ⟨n₀, n₁, n₂, m, h01, h12, h23, e, ⟨he, hk, hs⟩, c0, c1, c2, c3⟩ :=
    exists_sorted _ _ _ _ ⟨e₀, ⟨h₀, fun _ => Iff.rfl, SignedPerm.rfl⟩, rfl, rfl, rfl, rfl⟩ (R := R)
  let F : ℕ → Finset E := fun q => R.filter fun r => (∀ i, coords e r i ≠ 0) ∧ octV (coords e r) = q
  have hF : ∀ q, (F q).card = cnt R e q := fun q => rfl
  have hsum : n₀ + n₁ + n₂ + m ≤ 12 := by
    have d : ∀ p q, p ≠ q → Disjoint (F p) (F q) := fun p q h => by
      rw [Finset.disjoint_left]; intro r h1 h2
      exact h ((Finset.mem_filter.1 h1).2.2.symm.trans (Finset.mem_filter.1 h2).2.2)
    have : (F 0 ∪ F 1 ∪ F 2 ∪ F 3).card ≤ R.card := Finset.card_le_card (by
      intro r hr; simp only [Finset.mem_union] at hr
      rcases hr with ((h | h) | h) | h <;> exact (Finset.mem_filter.1 h).1)
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint (d 0 1 (by decide)), hF, hF, hF, hF] at this
    · omega
    · rw [Finset.disjoint_union_left]; exact ⟨d _ _ (by decide), d _ _ (by decide)⟩
    · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨d _ _ (by decide), d _ _ (by decide)⟩, d _ _ (by decide)⟩
  let N : ℕ → Finset (ℝ × ℝ) := fun q => (F q).image fun r => norm2 (coords e r)
  have hN : ∀ q, ∀ p ∈ N q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ oct p = q := by
    intro q p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hr
    exact ⟨div_ne_zero (h1 1) (h1 0), div_ne_zero (h1 2) (h1 0), h2⟩
  have hc : ∀ q, (N q).card ≤ cnt R e q := fun q => Finset.card_image_le
  obtain ⟨L0, l0, u0, o0, i0, s0⟩ := exists_list 0 (by decide) (N 0) (hN 0) n₀ (c0 ▸ hc 0)
  obtain ⟨L1, l1, u1, o1, i1, s1⟩ := exists_list 1 (by decide) (N 1) (hN 1) n₁ (c1 ▸ hc 1)
  obtain ⟨L2, l2, u2, o2, i2, s2⟩ := exists_list 2 (by decide) (N 2) (hN 2) n₂ (c2 ▸ hc 2)
  obtain ⟨L3, l3, u3, o3, i3, s3⟩ := exists_list 3 (by decide) (N 3) (hN 3) (12 - n₀ - n₁ - n₂)
    ((c3 ▸ hc 3).trans (by omega))
  set L := L0 ++ (L1 ++ (L2 ++ L3)) with hL
  have len : L.length = 12 := by simp only [hL, List.length_append]; omega
  have nd : L.Nodup := by
    simp only [hL, List.nodup_append, List.mem_append]
    refine ⟨u0, ⟨u1, ⟨u2, u3, ?_⟩, ?_⟩, ?_⟩
    · rintro a ha b hb rfl; have := (o2 a ha).2.2; have := (o3 a hb).2.2; omega
    · rintro a ha b hb rfl
      have := (o1 a ha).2.2
      rcases hb with hb | hb
      · have := (o2 a hb).2.2; omega
      · have := (o3 a hb).2.2; omega
    · rintro a ha b hb rfl
      have := (o0 a ha).2.2
      rcases hb with hb | hb | hb
      · have := (o1 a hb).2.2; omega
      · have := (o2 a hb).2.2; omega
      · have := (o3 a hb).2.2; omega
  have im : ∀ {L : List (ℝ × ℝ)}, (L.Pairwise fun x y => val 1 x ≤ val 1 y) →
      L.Pairwise fun x y => oct x = oct y → val 1 x ≤ val 1 y := fun h =>
    h.imp fun {a b} h (_ : oct a = oct b) => h
  have pw : L.Pairwise fun x y => oct x = oct y → val 1 x ≤ val 1 y := by
    simp only [hL, List.pairwise_append, List.mem_append]
    refine ⟨im s0, ⟨im s1, ⟨im s2, im s3, ?_⟩, ?_⟩, ?_⟩
    · intro a ha b hb e; have := (o2 a ha).2.2; have := (o3 b hb).2.2; omega
    · intro a ha b hb e
      have := (o1 a ha).2.2
      rcases hb with hb | hb
      · have := (o2 b hb).2.2; omega
      · have := (o3 b hb).2.2; omega
    · intro a ha b hb e
      have := (o0 a ha).2.2
      rcases hb with hb | hb | hb
      · have := (o1 b hb).2.2; omega
      · have := (o2 b hb).2.2; omega
      · have := (o3 b hb).2.2; omega
  have all : ∀ k (hk : k < L.length), L[k].1 ≠ 0 ∧ L[k].2 ≠ 0 ∧ oct L[k] = octs n₀ n₁ n₂ k := by
    intro k hk
    simp only [hL, List.getElem_append, octs, l0, l1, l2]
    split_ifs <;> first
      | exact o0 _ (List.getElem_mem _)
      | exact o1 _ (List.getElem_mem _)
      | exact o2 _ (List.getElem_mem _)
      | exact o3 _ (List.getElem_mem _)
      | omega
  refine ⟨n₀, n₁, n₂, 12 - n₀ - n₁ - n₂, h01, h12, by omega, by omega, e, he, hs, fun k => L.getD k (1, 1), ?_⟩
  have gd : ∀ k (hk : k < 12), L.getD k (1, 1) = L[k]'(by omega) := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by omega)]
  have nz : ∀ k < 12, Nz (L.getD k (1, 1)) := fun k hk => by
    rw [gd k hk]; have := all k (by omega); exact ⟨this.1, this.2.1⟩
  have cover : ∀ v, (∀ i, coords e (x v) i ≠ 0) → ∃ k < 12, ∃ c : ℝ, c ≠ 0 ∧
      coords e (x v) = c • vec (L.getD k (1, 1)) := by
    intro v hv
    obtain ⟨r, hr, c, hc⟩ := hR v ((hk _).2 hv)
    have e1 : coords e (x v) = c • coords e r := by
      ext i; simp [hc, coords, inner_smul_right]
    have hr0 : ∀ i, coords e r i ≠ 0 := fun i h => hv i (by rw [e1]; simp [h])
    have hc0 : c ≠ 0 := fun h => hv 0 (by rw [e1]; simp [h])
    have mem : norm2 (coords e r) ∈ L := by
      have hq : octV (coords e r) < 4 := by unfold octV oct; split_ifs <;> decide
      have m1 : norm2 (coords e r) ∈ N (octV (coords e r)) :=
        Finset.mem_image.2 ⟨r, Finset.mem_filter.2 ⟨hr, hr0, rfl⟩, rfl⟩
      simp only [hL, List.mem_append]
      generalize octV (coords e r) = q at hq m1
      interval_cases q
      exacts [Or.inl (i0 _ m1), Or.inr (Or.inl (i1 _ m1)), Or.inr (Or.inr (Or.inl (i2 _ m1))),
        Or.inr (Or.inr (Or.inr (i3 _ m1)))]
    obtain ⟨k, hk, h⟩ := List.getElem_of_mem mem
    refine ⟨k, by omega, c * coords e r 0, mul_ne_zero hc0 (hr0 0), ?_⟩
    simp only [gd k (by omega), h]
    rw [e1, mul_smul, ← vec_norm2 hr0]
  refine ⟨⟨nz, fun k hk => ?_, fun j hj k hk h => ?_, fun j k hjk hk h => ?_, fun a S => ?_,
    used_of hT hK he nz cover⟩, cover⟩
  · rw [gd k hk]; exact (all k (by omega)).2.2
  · rw [gd j hj, gd k hk] at h
    exact (nd.getElem_inj_iff).1 h
  · simp only [gd k hk, gd j (by omega)]
    refine (List.pairwise_iff_getElem.1 pw) j k _ _ hjk ?_
    rw [(all j (by omega)).2.2, (all k (by omega)).2.2, h]
  · refine no_fit (X := fun k : Fin 12 => vec (L.getD k (1, 1))) hT hK he (fun r i => vec_ne (nz r r.2) i) (fun v hv => ?_) a S
    obtain ⟨k, hk, h⟩ := cover v hv
    exact ⟨⟨k, hk⟩, h⟩

end TwelveEquality
