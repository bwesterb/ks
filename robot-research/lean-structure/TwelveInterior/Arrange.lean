import TwelveInterior.Criterion

/-!
# From a system with at most eleven interior rays to the standard form
-/

open scoped InnerProductSpace
open TriangleRules

namespace TwelveInterior

/-- The interior ray `u` as a pair. -/
noncomputable def norm2 (u : Vec) : ℝ × ℝ := (u 1 / u 0, u 2 / u 0)

/-- The octant of an interior vector. -/
noncomputable def octV (u : Vec) : ℕ := oct (norm2 u)

open Classical in
/-- How many members of `R` are interior and in octant `q`. -/
noncomputable def cnt (R : Finset E) (e : Fin 3 → E) (q : ℕ) : ℕ :=
  (R.filter fun r => (∀ i, coords e r i ≠ 0) ∧ octV (coords e r) = q).card

/-- Some frame with the same interior rays as `e₀` has `a, b, c, d` members of `R` in its octants. -/
def Moves (e₀ : Fin 3 → E) (R : Finset E) (a b c d : ℕ) : Prop :=
  ∃ e : Fin 3 → E, (Orthonormal ℝ e ∧ ∀ r, (∀ i, coords e₀ r i ≠ 0) ↔ ∀ i, coords e r i ≠ 0) ∧ cnt R e 0 = a ∧ cnt R e 1 = b ∧ cnt R e 2 = c ∧ cnt R e 3 = d

lemma sgn_div {a b : ℝ} (hb : b ≠ 0) : 0 < a / b ↔ 0 < a * b := by
  rw [div_eq_mul_inv]
  have : a * b = a * b⁻¹ * b ^ 2 := by field_simp
  rw [this]; have := pow_pos (abs_pos.2 hb) 2; rw [sq_abs] at this
  exact (mul_pos_iff_of_pos_right this).symm

lemma octV_eq {u : Vec} (h : ∀ i, u i ≠ 0) : octV u =
    if 0 < u 1 * u 0 then (if 0 < u 2 * u 0 then 0 else 3) else (if 0 < u 2 * u 0 then 2 else 1) := by
  simp only [octV, oct, norm2, sgn_div (h 0)]

lemma cnt_congr {R : Finset E} {e e' : Fin 3 → E} {q q' : ℕ}
    (h1 : ∀ r, (∀ i, coords e r i ≠ 0) ↔ ∀ i, coords e' r i ≠ 0)
    (h2 : ∀ r, (∀ i, coords e r i ≠ 0) → (octV (coords e r) = q ↔ octV (coords e' r) = q')) :
    cnt R e q = cnt R e' q' := by
  classical
  unfold cnt; congr 1; ext r
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨a, b⟩; exact ⟨(h1 r).1 a, (h2 r a).1 b⟩
  · rintro ⟨a, b⟩; have a := (h1 r).2 a; exact ⟨a, (h2 r a).2 b⟩

lemma swap_axes {e : Fin 3 → E} (he : Orthonormal ℝ e) (σ : Equiv.Perm (Fin 3)) :
    Orthonormal ℝ (e ∘ σ) := he.comp _ σ.injective

lemma moves12 {e₀ : Fin 3 → E} {R : Finset E} {a b c d : ℕ} (h : Moves e₀ R a b c d) : Moves e₀ R a c b d := by
  obtain ⟨e, ⟨he, hk⟩, rfl, rfl, rfl, rfl⟩ := h
  have key : ∀ r, (∀ i, coords e r i ≠ 0) ↔ ∀ i, coords (e ∘ Equiv.swap 0 1) r i ≠ 0 := by
    intro r; simp only [Fin.forall_fin_succ, coords, Function.comp]; simp; tauto
  refine ⟨e ∘ Equiv.swap 0 1, ⟨swap_axes he _, fun r => (hk r).trans (key r)⟩, ?_, ?_, ?_, ?_⟩ <;>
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
  obtain ⟨e, ⟨he, hk⟩, rfl, rfl, rfl, rfl⟩ := h
  have key : ∀ r, (∀ i, coords e r i ≠ 0) ↔ ∀ i, coords (e ∘ Equiv.swap 1 2) r i ≠ 0 := by
    intro r
    have : ∀ p : Fin 3 → Prop, (∀ i, p i) ↔ ∀ i, p (Equiv.swap 1 2 i) := fun p =>
      ((Equiv.swap (1 : Fin 3) 2).forall_congr_left (p := fun i => p (Equiv.swap 1 2 i))).symm.trans
        Iff.rfl |>.symm.trans (by simp) |>.symm
    exact this fun i => coords e r i ≠ 0
  refine ⟨e ∘ Equiv.swap 1 2, ⟨swap_axes he _, fun r => (hk r).trans (key r)⟩, ?_, ?_, ?_, ?_⟩ <;>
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
  obtain ⟨e, ⟨he, hk⟩, rfl, rfl, rfl, rfl⟩ := h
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
  refine ⟨f, ⟨hf, fun r => (hk r).trans (key r)⟩, ?_, ?_, ?_, ?_⟩ <;>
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

/-! ### Filling up to eleven, and sorting -/

lemma infinite_oct (q : ℕ) (hq : q < 4) : {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ oct p = q}.Infinite := by
  have : ∃ s t : ℝ, s ≠ 0 ∧ t ≠ 0 ∧ ∀ r : ℝ, 0 < r → oct (s * r, t) = q := by
    interval_cases q
    · exact ⟨1, 1, by norm_num, by norm_num, fun r hr => by simp [oct, hr]⟩
    · exact ⟨-1, -1, by norm_num, by norm_num, fun r hr => by simp [oct, not_lt_of_gt hr, not_lt.2 (zero_le_one' ℝ)]⟩
    · exact ⟨-1, 1, by norm_num, by norm_num, fun r hr => by simp [oct, hr.le]⟩
    · exact ⟨1, -1, by norm_num, by norm_num, fun r hr => by simp [oct, hr]⟩
  obtain ⟨s, t, hs, ht, h⟩ := this
  refine ((Set.Ioi_infinite (0 : ℝ)).image (f := fun r => (s * r, t)) ?_).mono ?_
  · intro r _ r' _ h
    simpa [hs] using h
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨mul_ne_zero hs (ne_of_gt hr), ht, h r hr⟩

/-- A sorted list with `n` members of the octant `q` that contains a given set. -/
lemma exists_list (q : ℕ) (hq : q < 4) (N : Finset (ℝ × ℝ))
    (hN : ∀ p ∈ N, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ oct p = q) (n : ℕ) (hn : N.card ≤ n) :
    ∃ L : List (ℝ × ℝ), L.length = n ∧ L.Nodup ∧ (∀ p ∈ L, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ oct p = q) ∧
      (∀ p ∈ N, p ∈ L) ∧ L.Pairwise fun x y => val 1 x ≤ val 1 y := by
  classical
  obtain ⟨M, h1, h2, h3⟩ : ∃ M : Finset (ℝ × ℝ), N ⊆ M ∧
      (∀ p ∈ M, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ oct p = q) ∧ M.card = n := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨N, subset_rfl, hN, rfl⟩
    | succ n _ ih =>
      obtain ⟨M, h1, h2, h3⟩ := ih
      obtain ⟨a, ha, hM⟩ := (infinite_oct q hq).exists_notMem_finset M
      refine ⟨insert a M, h1.trans (Finset.subset_insert _ _), fun p hp => ?_, by
        rw [Finset.card_insert_of_notMem hM, h3]⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      exacts [ha, h2 p hp]
  let r : ℝ × ℝ → ℝ × ℝ → Prop := fun x y => val 1 x ≤ val 1 y
  have : Std.Total r := ⟨fun x y => le_total _ _⟩
  have : IsTrans _ r := ⟨fun x y z => le_trans⟩
  have p := List.perm_insertionSort r M.toList
  refine ⟨M.toList.insertionSort r, ?_, ?_, fun x hx => ?_, fun x hx => ?_,
    List.pairwise_insertionSort r _⟩
  · rw [p.length_eq, Finset.length_toList, h3]
  · exact p.nodup_iff.2 M.nodup_toList
  · exact h2 _ (by simpa using p.mem_iff.1 hx)
  · exact p.mem_iff.2 (by simpa using h1 hx)

lemma vec_norm2 {u : Vec} (h : ∀ i, u i ≠ 0) : u = u 0 • vec (norm2 u) := by
  have := h 0
  ext i; fin_cases i <;> simp [vec, norm2] <;> field_simp

/-- **The reduction**: a system in which at most eleven rays are interior gives a `World`. -/
theorem world_of {V : Type*} {x : V → E} {T : Finset (Finset V)} (hT : Realizes x T)
    (hK : VectorUncolourable x T) {e₀ : Fin 3 → E} (h₀ : Orthonormal ℝ e₀) (R : Finset E)
    (hR : ∀ v, (∀ i, coords e₀ (x v) i ≠ 0) → ∃ r ∈ R, ∃ c : ℝ, x v = c • r) (h11 : R.card ≤ 11) :
    ∃ n₀ n₁ n₂ n₃, n₀ ≤ n₁ ∧ n₁ ≤ n₂ ∧ n₂ ≤ n₃ ∧ n₀ + n₁ + n₂ + n₃ = 11 ∧
      ∃ p, World (octs n₀ n₁ n₂) p := by
  classical
  obtain ⟨n₀, n₁, n₂, m, h01, h12, h23, e, ⟨he, hk⟩, c0, c1, c2, c3⟩ :=
    exists_sorted _ _ _ _ ⟨e₀, ⟨h₀, fun _ => Iff.rfl⟩, rfl, rfl, rfl, rfl⟩ (R := R)
  let F : ℕ → Finset E := fun q => R.filter fun r => (∀ i, coords e r i ≠ 0) ∧ octV (coords e r) = q
  have hF : ∀ q, (F q).card = cnt R e q := fun q => rfl
  have hsum : n₀ + n₁ + n₂ + m ≤ 11 := by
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
  obtain ⟨L3, l3, u3, o3, i3, s3⟩ := exists_list 3 (by decide) (N 3) (hN 3) (11 - n₀ - n₁ - n₂)
    ((c3 ▸ hc 3).trans (by omega))
  set L := L0 ++ (L1 ++ (L2 ++ L3)) with hL
  have len : L.length = 11 := by simp only [hL, List.length_append]; omega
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
  refine ⟨n₀, n₁, n₂, 11 - n₀ - n₁ - n₂, h01, h12, by omega, by omega, fun k => L.getD k (1, 1), ?_⟩
  have gd : ∀ k (hk : k < 11), L.getD k (1, 1) = L[k]'(by omega) := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by omega)]
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun j hj k hk h => ?_, fun j k hjk hk h => ?_, fun a S => ?_⟩
  · rw [gd k hk]; have := all k (by omega); exact ⟨this.1, this.2.1⟩
  · rw [gd k hk]; exact (all k (by omega)).2.2
  · rw [gd j hj, gd k hk] at h
    exact (nd.getElem_inj_iff).1 h
  · simp only [gd k hk, gd j (by omega)]
    refine (List.pairwise_iff_getElem.1 pw) j k _ _ hjk ?_
    rw [(all j (by omega)).2.2, (all k (by omega)).2.2, h]
  · refine no_fit hT hK he (fun r i => ?_) (fun v hv => ?_) a S
    · have := all r (by omega)
      simp only [gd r.1 r.2]
      fin_cases i
      · simp [vec]
      · simpa [vec] using this.1
      · simpa [vec] using this.2.1
    · obtain ⟨r, hr, c, hc⟩ := hR v ((hk _).2 hv)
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
      refine ⟨⟨k, by omega⟩, c * coords e r 0, mul_ne_zero hc0 (hr0 0), ?_⟩
      simp only [gd k (by omega), h]
      rw [e1, mul_smul, ← vec_norm2 hr0]

end TwelveInterior
