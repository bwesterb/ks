import LocalAngles.Attach

/-! # Hidden signs: the pieces of 049c placed with all local values rational (049f, section 6) -/

open scoped Matrix
open CriticalFields

namespace LocalAngles

variable {W W₁ W₂ : Type}

/-- The piece `G` with pole `o` stands at the parent frame `q, b, q × b` with radicands `l`:
right angles inside exactly at `G`, the pole orthogonal to `q`, everything else off `q` and `A`;
local values rational, also across the new right angle; all coordinates in the field of the roots `√d`,
and these roots come back from the ratios of the coordinates and the parent frame. -/
structure Stands (G : SimpleGraph W) (o : W) (q b : R3) (A : Finset R3) (M : ℕ) (l : List ℕ) (x : W → R3) : Prop where
  cross : ∀ v w, v ≠ w → x v ⨯₃ x w ≠ 0
  orth : ∀ v w, v ≠ w → (x v ⬝ᵥ x w = 0 ↔ G.Adj v w)
  pole : ∃ t : ℕ, 0 < t ∧ x o = poleAt q b t
  avoid : ∀ v, ∀ a ∈ A, Avoid (x v) a
  avoid_q : ∀ v, v ≠ o → Avoid (x v) q
  loc : ∀ u v w, G.Adj u v → G.Adj u w → cs (x v) (x w) ∈ (⊥ : Subfield ℝ)
  loc_q : ∀ v, G.Adj o v → cs (x v) q ∈ (⊥ : Subfield ℝ)
  coprime : l.Pairwise Nat.Coprime
  radicand : ∀ d ∈ l, Nat.Coprime d M ∧ ¬IsSquare d
  coord : ∀ K : Subfield ℝ, In K q → In K b → (∀ d ∈ l, √(d : ℝ) ∈ K) → ∀ v, In K (x v)
  back : ∀ F : Subfield ℝ, In F q → In F b → (∀ v i j, x v i / x v j ∈ F) → ∀ d ∈ l, √(d : ℝ) ∈ F

/-- The piece can be placed at every frame, off every finite set of lines, with `m` radicands prime to
any given number. -/
def Hides (m : ℕ) (G : SimpleGraph W) (o : W) : Prop :=
  ∀ q b : R3, ON q b → ∀ A : Finset R3, (∀ a ∈ A, q ⨯₃ a ≠ 0) → ∀ M : ℕ, 0 < M →
    ∃ l x, l.length = m ∧ Stands G o q b A M l x

theorem leafR_pole : leafR 16 = ![1, 0, 0] := by
  ext i; simp only [leafR, leaf_pole]; fin_cases i <;> simp

theorem cs_leaf (v w : Fin 25) : cs (leafR v) (leafR w) ∈ (⊥ : Subfield ℝ) := by
  have d : ∀ v w, leafR v ⬝ᵥ leafR w ∈ (⊥ : Subfield ℝ) := fun v w => by
    rw [dotProduct]; exact sum_mem fun i _ => mul_mem (intCast_mem _ _) (intCast_mem _ _)
  exact div_mem (pow_mem (d v w) 2) (mul_mem (d v v) (d w w))

theorem leaf_first {v : Fin 25} (h : leafG.Adj 16 v) : leafR v 0 = 0 := by
  have := (leafR_orth h.ne).2 h
  rw [leafR_pole] at this
  simpa [dotProduct, Fin.sum_univ_three] using this

theorem leaf_hides : Hides 2 leafG 16 := by
  classical
  intro q b h A hA M hM
  obtain ⟨t, t0, tM, tA⟩ := exists_t h A hA hM
  set p := poleAt q b t with hp
  have hqp : ON q p := poleAt_on h t
  obtain ⟨s, s0, sM, sA⟩ := exists_s hqp ((Finset.univ.erase 16).image leafR) (insert q A) (by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
    rcases leaf_moves v (Finset.ne_of_mem_erase hv) with h | h
    · left; simpa [leafR] using h
    · right; simpa [leafR] using h) (by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hqp.symm.cross_ne
    · exact (tA a ha).2) (M := M * (1 + t ^ 2)) (by positivity)
  set v := armAt q p s with hv
  have hpv : ON p v := armAt_on hqp s
  have pole : pt p v (leafR 16) = p := by rw [leafR_pole]; simp [pt]
  have av : ∀ w, w ≠ 16 → ∀ a ∈ insert q A, Avoid (pt p v (leafR w)) a := fun w hw a ha =>
    sA _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩)) a ha
  refine ⟨[1 + t ^ 2, 1 + s ^ 2], fun w => pt p v (leafR w), rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v w h; rw [Ne, pt_cross hpv]; exact leafR_cross h
  · intro v w h; rw [pt_dot hpv]; exact leafR_orth h
  · exact ⟨t, t0, pole⟩
  · intro w a ha
    by_cases hw : w = 16
    · rw [hw, pole]; exact tA a ha
    · exact av w hw a (Finset.mem_insert_of_mem ha)
  · exact fun w hw => av w hw q (Finset.mem_insert_self _ _)
  · intro u v w _ _
    have := cs_leaf v w
    unfold cs at this ⊢
    rwa [pt_dot hpv, pt_dot hpv, pt_dot hpv]
  · intro w hw
    have e : pt p v (leafR w) = leafR w 1 • v + leafR w 2 • (p ⨯₃ v) := by
      rw [pt, leaf_first hw, zero_smul, zero_add]
    rw [e]; exact cs_arm hqp s (intCast_mem _ _) (intCast_mem _ _)
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq]
    exact ⟨(coprime_of_dvd ((dvd_mul_left _ _).trans sM)).symm, by simp⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨coprime_of_dvd tM, not_square t0⟩
    · exact ⟨coprime_of_dvd ((dvd_mul_right _ _).trans sM), not_square s0⟩
  · intro K hq hb hd w
    have pK := poleAt_in hq hb (hd (1 + t ^ 2) (by simp))
    exact pt_in pK (armAt_in hq pK (hd (1 + s ^ 2) (by simp))) fun i => intCast_mem K _
  · intro F hq hb hF
    have key : ∀ (k : Fin 25) (y : R3), pt p v (leafR k) = y → ∀ i j, y i / y j ∈ F :=
      fun k y e i j => by rw [← e]; exact hF k i j
    obtain ⟨a, c⟩ := frame_back hpv (key 16 _ (by simp [pt, leafR, leaf_pole]))
      (key 20 _ (by simp [pt, leafR, leaf])) (key 12 _ (by simp [pt, leafR, leaf, sub_eq_add_neg]))
      (key 17 _ (by simp [pt, leafR, leaf])) (key 15 _ (by simp [pt, leafR, leaf, sub_eq_add_neg]))
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact root_of_pole h hb a
    · have := c.dot hq
      rw [hv, armAt_q hqp] at this
      rw [← inv_inv √((1 + s ^ 2 : ℕ) : ℝ)]; exact inv_mem this

/-! ### Two pieces and a new base -/

theorem cs_eq_one {a : R3} (h : a ⬝ᵥ a = 1) : cs a a ∈ (⊥ : Subfield ℝ) := by
  unfold cs; rw [h]; simp

theorem join_hides [Fintype W₁] {G₁ : SimpleGraph W₁} {o₁ : W₁} {G₂ : SimpleGraph W₂} {o₂ : W₂} {m₁ m₂ : ℕ}
    (H₁ : Hides m₁ G₁ o₁) (H₂ : Hides m₂ G₂ o₂) :
    Hides (m₁ + m₂ + 2) (join G₁ o₁ G₂ o₂) (.inr (.inr 2)) := by
  classical
  intro q b h A hA M hM
  -- the new base `v, w, p`
  obtain ⟨t, t0, tM, tA⟩ := exists_t h A hA hM
  set p := poleAt q b t with hp
  have hqp : ON q p := poleAt_on h t
  obtain ⟨s, s0, sM, sA⟩ := exists_s hqp {![0, 1, 0], ![0, 0, 1]} (insert q A) (by simp) (by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hqp.symm.cross_ne
    · exact (tA a ha).2) (M := M * (1 + t ^ 2)) (by positivity)
  set v := armAt q p s with hv
  have pv : ON p v := armAt_on hqp s
  set w := p ⨯₃ v with hw
  have pw : ON p w := pv.right
  have vw : ON v w := pv.right'
  have vA : ∀ a ∈ insert q A, Avoid v a := fun a ha => by simpa [pt] using sA ![0, 1, 0] (by simp) a ha
  have wA : ∀ a ∈ insert q A, Avoid w a := fun a ha => by simpa [pt] using sA ![0, 0, 1] (by simp) a ha
  set M₁ := M * (1 + t ^ 2) * (1 + s ^ 2) with hM₁
  -- the first piece, at the frame `v, p`
  obtain ⟨l₁, x₁, n₁, P₁⟩ := H₁ v p pv.symm (insert q A ∪ {p, w}) (by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | rfl | rfl
    · exact (vA a (Finset.mem_insert.2 ha)).2
    · exact pv.symm.cross_ne
    · exact vw.cross_ne) M₁ (by positivity)
  have l₁pos : 0 < l₁.prod := List.prod_pos fun d hd => Nat.pos_of_ne_zero fun e => (P₁.radicand d hd).2 (by rw [e]; exact ⟨0, rfl⟩)
  -- the second piece, at the frame `w, p`
  obtain ⟨l₂, x₂, n₂, P₂⟩ := H₂ w p pw.symm (insert q A ∪ {p, v} ∪ Finset.univ.image x₁) (by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at ha
    rcases ha with (ha | rfl | rfl) | ⟨u, rfl⟩
    · exact (wA a (Finset.mem_insert.2 ha)).2
    · exact pw.symm.cross_ne
    · exact vw.symm.cross_ne
    · exact (P₁.avoid u w (by simp)).symm.2) (M₁ * l₁.prod) (by positivity)
  obtain ⟨t₁, t₁0, e₁⟩ := P₁.pole
  obtain ⟨t₂, t₂0, e₂⟩ := P₂.pole
  have ox₁ : ON v (x₁ o₁) := e₁ ▸ poleAt_on pv.symm t₁
  have ox₂ : ON w (x₂ o₂) := e₂ ▸ poleAt_on pw.symm t₂
  have c12 : ∀ u u', Avoid (x₂ u') (x₁ u) := fun u u' => P₂.avoid u' _ (by simp)
  set d : Fin 3 → R3 := ![v, w, p] with hd
  have c1 : ∀ u i, x₁ u ⨯₃ d i ≠ 0 ∧ (x₁ u ⬝ᵥ d i = 0 ↔ u = o₁ ∧ i = 0) := by
    intro u i
    have off : i ≠ 0 → Avoid (x₁ u) (d i) := fun hi => P₁.avoid u (d i) (by fin_cases i <;> simp_all [d])
    by_cases hi : i = 0
    · subst hi
      by_cases hu : u = o₁
      · subst hu; exact ⟨ox₁.symm.cross_ne, iff_of_true ox₁.vp ⟨rfl, rfl⟩⟩
      · have := P₁.avoid_q u hu
        exact ⟨this.2, iff_of_false this.1 fun e => hu e.1⟩
    · exact ⟨(off hi).2, iff_of_false (off hi).1 fun e => hi e.2⟩
  have c2 : ∀ u i, x₂ u ⨯₃ d i ≠ 0 ∧ (x₂ u ⬝ᵥ d i = 0 ↔ u = o₂ ∧ i = 1) := by
    intro u i
    have off : i ≠ 1 → Avoid (x₂ u) (d i) := fun hi => P₂.avoid u (d i) (by fin_cases i <;> simp_all [d])
    by_cases hi : i = 1
    · subst hi
      by_cases hu : u = o₂
      · subst hu; exact ⟨ox₂.symm.cross_ne, iff_of_true ox₂.vp ⟨rfl, rfl⟩⟩
      · have := P₂.avoid_q u hu
        exact ⟨this.2, iff_of_false this.1 fun e => hu e.1⟩
    · exact ⟨(off hi).2, iff_of_false (off hi).1 fun e => hi e.2⟩
  have dd : ∀ i j, i ≠ j → d i ⨯₃ d j ≠ 0 ∧ d i ⬝ᵥ d j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact ⟨vw.cross_ne, vw.pv⟩
      | exact ⟨vw.symm.cross_ne, vw.vp⟩
      | exact ⟨pv.cross_ne, pv.pv⟩
      | exact ⟨pv.symm.cross_ne, pv.vp⟩
      | exact ⟨pw.cross_ne, pw.pv⟩
      | exact ⟨pw.symm.cross_ne, pw.vp⟩
  have d1 : ∀ i, d i ⬝ᵥ d i = 1 := by
    intro i; fin_cases i
    · exact pv.vv
    · exact pw.vv
    · exact pv.pp
  have z0 : (0 : ℝ) ∈ (⊥ : Subfield ℝ) := zero_mem _
  have z1 : (1 : ℝ) ∈ (⊥ : Subfield ℝ) := one_mem _
  have dloc : ∀ i j, cs (d i) (d j) ∈ (⊥ : Subfield ℝ) := by
    intro i j
    by_cases hij : i = j
    · subst hij; exact cs_eq_one (d1 i)
    · unfold cs; rw [(dd i j hij).2]; simp
  -- the base and the poles of the two pieces
  have vp : v ⨯₃ p = -w := (cross_anticomm p v).symm
  have wp : w ⨯₃ p = v := pv.cross_p
  have b1 : ∀ i, i ≠ 0 → cs (d i) (x₁ o₁) ∈ (⊥ : Subfield ℝ) := by
    intro i hi
    rw [e₁]
    fin_cases i
    · exact absurd rfl hi
    · have := cs_pole pv.symm t₁ (β := 0) (γ := -1) z0 (neg_mem z1)
      rw [vp] at this; simpa [d] using this
    · have := cs_pole pv.symm t₁ (β := 1) (γ := 0) z1 z0
      simpa [d] using this
  have b2 : ∀ i, i ≠ 1 → cs (d i) (x₂ o₂) ∈ (⊥ : Subfield ℝ) := by
    intro i hi
    rw [e₂]
    fin_cases i
    · have := cs_pole pw.symm t₂ (β := 0) (γ := 1) z0 z1
      rw [wp] at this; simpa [d] using this
    · exact absurd rfl hi
    · have := cs_pole pw.symm t₂ (β := 1) (γ := 0) z1 z0
      simpa [d] using this
  refine ⟨(1 + t ^ 2) :: (1 + s ^ 2) :: (l₁ ++ l₂), Sum.elim x₁ (Sum.elim x₂ d), by simp [n₁, n₂],
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro (v | v | v) (w | w | w) h
    · exact P₁.cross v w fun e => h (e ▸ rfl)
    · exact (c12 v w).symm.2
    · exact (c1 v w).1
    · exact (c12 w v).2
    · exact P₂.cross v w fun e => h (e ▸ rfl)
    · exact (c2 v w).1
    · exact cross_ne_comm (c1 w v).1
    · exact cross_ne_comm (c2 w v).1
    · exact (dd v w fun e => h (e ▸ rfl)).1
  · rintro (v | v | v) (w | w | w) h
    · exact P₁.orth v w fun e => h (e ▸ rfl)
    · exact iff_of_false (c12 v w).symm.1 id
    · exact (c1 v w).2
    · exact iff_of_false (c12 w v).1 id
    · exact P₂.orth v w fun e => h (e ▸ rfl)
    · exact (c2 v w).2
    · show d v ⬝ᵥ x₁ w = 0 ↔ _
      rw [dotProduct_comm]; exact (c1 w v).2
    · show d v ⬝ᵥ x₂ w = 0 ↔ _
      rw [dotProduct_comm]; exact (c2 w v).2
    · have h' : v ≠ w := fun e => h (e ▸ rfl)
      exact iff_of_true (dd v w h').2 h'
  · exact ⟨t, t0, rfl⟩
  · rintro (u | u | u) a ha
    · exact P₁.avoid u a (by simp [ha])
    · exact P₂.avoid u a (by simp [ha])
    · fin_cases u
      · exact vA a (Finset.mem_insert_of_mem ha)
      · exact wA a (Finset.mem_insert_of_mem ha)
      · exact tA a ha
  · rintro (u | u | u) hu
    · exact P₁.avoid u q (by simp)
    · exact P₂.avoid u q (by simp)
    · fin_cases u
      · exact vA q (Finset.mem_insert_self _ _)
      · exact wA q (Finset.mem_insert_self _ _)
      · exact absurd rfl hu
  · -- the local values
    rintro (u | u | u) (y | y | y) (z | z | z) h1 h2
    · exact P₁.loc u y z h1 h2
    · exact h2.elim
    · obtain ⟨rfl, rfl⟩ := h2; exact P₁.loc_q y h1
    · exact h1.elim
    · exact h1.elim
    · exact h1.elim
    · obtain ⟨rfl, rfl⟩ := h1
      show cs (d 0) (x₁ z) ∈ _
      rw [cs_comm]; exact P₁.loc_q z h2
    · exact h2.elim
    · exact dloc y z
    · exact h1.elim
    · exact h1.elim
    · exact h1.elim
    · exact h2.elim
    · exact P₂.loc u y z h1 h2
    · obtain ⟨rfl, rfl⟩ := h2; exact P₂.loc_q y h1
    · exact h2.elim
    · obtain ⟨rfl, rfl⟩ := h1
      show cs (d 1) (x₂ z) ∈ _
      rw [cs_comm]; exact P₂.loc_q z h2
    · exact dloc y z
    · obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, -⟩ := h2; exact cs_eq_one ox₁.vv
    · exact absurd (h1.2.symm.trans h2.2) (by decide)
    · obtain ⟨rfl, rfl⟩ := h1
      show cs (x₁ y) (d z) ∈ _
      rw [cs_comm]; exact b1 z (Ne.symm h2)
    · exact absurd (h2.2.symm.trans h1.2) (by decide)
    · obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, -⟩ := h2; exact cs_eq_one ox₂.vv
    · obtain ⟨rfl, rfl⟩ := h1
      show cs (x₂ y) (d z) ∈ _
      rw [cs_comm]; exact b2 z (Ne.symm h2)
    · obtain ⟨rfl, rfl⟩ := h2; exact b1 y (Ne.symm h1)
    · obtain ⟨rfl, rfl⟩ := h2; exact b2 y (Ne.symm h1)
    · exact dloc y z
  · rintro (u | u | u) hu
    · exact absurd hu.2 (by decide)
    · exact absurd hu.2 (by decide)
    · fin_cases u
      · have := cs_arm hqp s (B := 1) (C := 0) z1 z0
        simpa [d] using this
      · have := cs_arm hqp s (B := 0) (C := 1) z0 z1
        simpa [d] using this
      · exact absurd rfl hu
  · -- pairwise coprime
    have a1 : ∀ e ∈ l₁, Nat.Coprime e (1 + t ^ 2) ∧ Nat.Coprime e (1 + s ^ 2) := fun e he => by
      have := (P₁.radicand e he).1
      exact ⟨this.coprime_dvd_right ⟨M * (1 + s ^ 2), by rw [hM₁]; ring⟩, this.coprime_dvd_right (dvd_mul_left _ _)⟩
    have a2 : ∀ e ∈ l₂, Nat.Coprime e M₁ ∧ Nat.Coprime e l₁.prod := fun e he => by
      have := (P₂.radicand e he).1
      exact ⟨this.coprime_dvd_right (dvd_mul_right _ _), this.coprime_dvd_right (dvd_mul_left _ _)⟩
    have a3 : ∀ e ∈ l₂, Nat.Coprime e (1 + t ^ 2) ∧ Nat.Coprime e (1 + s ^ 2) := fun e he => by
      have := (a2 e he).1
      exact ⟨this.coprime_dvd_right ⟨M * (1 + s ^ 2), by rw [hM₁]; ring⟩, this.coprime_dvd_right (dvd_mul_left _ _)⟩
    rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_append]
    refine ⟨fun e he => ?_, fun e he => ?_, P₁.coprime, P₂.coprime, fun e he f hf => ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact (coprime_of_dvd ((dvd_mul_left _ _).trans sM)).symm
      · rcases List.mem_append.1 he with he | he
        · exact (a1 e he).1.symm
        · exact (a3 e he).1.symm
    · rcases List.mem_append.1 he with he | he
      · exact (a1 e he).2.symm
      · exact (a3 e he).2.symm
    · exact ((a2 f hf).2.coprime_dvd_right (List.dvd_prod he)).symm
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨coprime_of_dvd tM, not_square t0⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨coprime_of_dvd ((dvd_mul_right _ _).trans sM), not_square s0⟩
    have hdvd : M ∣ M₁ := ⟨(1 + t ^ 2) * (1 + s ^ 2), by rw [hM₁]; ring⟩
    rcases List.mem_append.1 he with he | he
    · exact ⟨(P₁.radicand e he).1.coprime_dvd_right hdvd, (P₁.radicand e he).2⟩
    · exact ⟨(P₂.radicand e he).1.coprime_dvd_right (hdvd.trans (dvd_mul_right _ _)), (P₂.radicand e he).2⟩
  · intro K hq hb hK
    have pK : In K p := poleAt_in hq hb (hK _ (by simp))
    have vK : In K v := armAt_in hq pK (hK _ (by simp))
    have wK : In K w := pK.cross vK
    rintro (u | u | u)
    · exact P₁.coord K vK pK (fun e he => hK e (by simp [he])) u
    · exact P₂.coord K wK pK (fun e he => hK e (by simp [he])) u
    · fin_cases u
      · exact vK
      · exact wK
      · exact pK
  · intro F hq hb hF
    -- `r = q × p`, then `√D`, `p`
    have rF : In F (q ⨯₃ p) := arm_back hqp s0 hq (hF (.inr (.inr 0)))
    have DF := root_of_cross h hq hb rF
    have pF : In F p := poleAt_in hq hb DF
    -- `w` from the pole of the first child, then `√E`, `v`
    have wF : In F (v ⨯₃ p) := pole_back pv.symm t₁0 pF fun i j => by
      rw [← e₁]; exact hF (.inl o₁) i j
    have wF' : In F w := by
      have : w = (-1 : ℝ) • (v ⨯₃ p) := by rw [vp]; simp
      rw [this]; exact wF.smul (neg_mem (one_mem _))
    have EF : √((1 + s ^ 2 : ℕ) : ℝ) ∈ F := by
      have := wF'.dot hq
      rw [hw, hv, third_q hqp] at this
      have h1 : (s : ℝ) ≠ 0 := by positivity
      have := div_mem this (natCast_mem F s)
      rw [mul_div_assoc, div_self h1, mul_one] at this
      rw [← inv_inv √((1 + s ^ 2 : ℕ) : ℝ)]; exact inv_mem this
    have vF : In F v := armAt_in hq pF EF
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact DF
    rcases List.mem_cons.1 he with rfl | he
    · exact EF
    rcases List.mem_append.1 he with he | he
    · exact P₁.back F vF pF (fun u => hF (.inl u)) e he
    · exact P₂.back F wF' pF (fun u => hF (.inr (.inl u))) e he

/-! ### The whole system -/

/-- A piece with `m` radicands, its pole orthogonal to the pole of the rational anchor. -/
theorem close_hides {m : ℕ} {G : SimpleGraph W} {o : W} (H : Hides m G o) :
    ∃ (l : List ℕ) (z : W ⊕ Fin 25 → R3), l.length = m ∧ l.Pairwise Nat.Coprime ∧ (∀ d ∈ l, ¬IsSquare d) ∧
      (∀ v w, v ≠ w → z v ⨯₃ z w ≠ 0) ∧
      (∀ v w, v ≠ w → (z v ⬝ᵥ z w = 0 ↔ (close G o leafG 16).Adj v w)) ∧
      (∀ u v w, (close G o leafG 16).Adj u v → (close G o leafG 16).Adj u w → cs (z v) (z w) ∈ (⊥ : Subfield ℝ)) ∧
      (∀ v, z (.inr v) = leafR v) ∧
      (∀ K : Subfield ℝ, (∀ d ∈ l, √(d : ℝ) ∈ K) → ∀ v, In K (z v)) ∧
      ∀ F : Subfield ℝ, (∀ v i j, z v i / z v j ∈ F) → ∀ d ∈ l, √(d : ℝ) ∈ F := by
  classical
  have h12 : ON (![1, 0, 0] : R3) ![0, 1, 0] :=
    ⟨by simp [dotProduct, Fin.sum_univ_three], by simp [dotProduct, Fin.sum_univ_three],
      by simp [dotProduct, Fin.sum_univ_three]⟩
  have in1 : ∀ F : Subfield ℝ, In F ![1, 0, 0] := fun F i => by
    fin_cases i
    · exact F.one_mem
    · exact F.zero_mem
    · exact F.zero_mem
  have in2 : ∀ F : Subfield ℝ, In F ![0, 1, 0] := fun F i => by
    fin_cases i
    · exact F.zero_mem
    · exact F.one_mem
    · exact F.zero_mem
  obtain ⟨l, x, hl, P⟩ := H _ _ h12 ((Finset.univ.erase 16).image leafR) (by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    rw [← leafR_pole]; exact leafR_cross (Finset.ne_of_mem_erase hv).symm) 1 one_pos
  obtain ⟨t, t0, et⟩ := P.pole
  have ox : ON ![1, 0, 0] (x o) := et ▸ poleAt_on h12 t
  have c : ∀ v w, x v ⨯₃ leafR w ≠ 0 ∧ (x v ⬝ᵥ leafR w = 0 ↔ v = o ∧ w = 16) := by
    intro v w
    by_cases hw : w = 16
    · subst hw
      rw [leafR_pole]
      by_cases hv : v = o
      · subst hv; exact ⟨ox.symm.cross_ne, iff_of_true ox.vp ⟨rfl, rfl⟩⟩
      · have := P.avoid_q v hv
        exact ⟨this.2, iff_of_false this.1 fun h => hv h.1⟩
    · have := P.avoid v (leafR w) (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩))
      exact ⟨this.2, iff_of_false this.1 fun h => hw h.2⟩
  -- a neighbour of the pole of the anchor, and the pole of the piece
  have nb : ∀ w, leafG.Adj 16 w → cs (leafR w) (x o) ∈ (⊥ : Subfield ℝ) := by
    intro w hw
    have e : leafR w = leafR w 1 • ![0, 1, 0] + leafR w 2 • ((![1, 0, 0] : R3) ⨯₃ ![0, 1, 0]) := by
      ext i; fin_cases i
      · simpa [cross_apply] using leaf_first hw
      · simp [cross_apply]
      · simp [cross_apply]
    rw [e, et]; exact cs_pole h12 t (intCast_mem _ _) (intCast_mem _ _)
  refine ⟨l, Sum.elim x leafR, hl, P.coprime, fun d hd => (P.radicand d hd).2, ?_, ?_, ?_, fun v => rfl, ?_, ?_⟩
  · rintro (v | v) (w | w) h
    · exact P.cross v w fun e => h (e ▸ rfl)
    · exact (c v w).1
    · exact cross_ne_comm (c w v).1
    · exact leafR_cross fun e => h (e ▸ rfl)
  · rintro (v | v) (w | w) h
    · exact P.orth v w fun e => h (e ▸ rfl)
    · exact (c v w).2
    · show leafR v ⬝ᵥ x w = 0 ↔ _
      rw [dotProduct_comm]; exact (c w v).2
    · exact leafR_orth fun e => h (e ▸ rfl)
  · rintro (u | u) (y | y) (z | z) h1 h2
    · exact P.loc u y z h1 h2
    · obtain ⟨rfl, rfl⟩ := h2
      show cs (x y) (leafR 16) ∈ _
      rw [leafR_pole]; exact P.loc_q y h1
    · obtain ⟨rfl, rfl⟩ := h1
      show cs (leafR 16) (x z) ∈ _
      rw [leafR_pole, cs_comm]; exact P.loc_q z h2
    · exact cs_leaf y z
    · obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, -⟩ := h2; exact cs_eq_one ox.vv
    · obtain ⟨rfl, rfl⟩ := h1
      show cs (x y) (leafR z) ∈ _
      rw [cs_comm]; exact nb z h2
    · obtain ⟨rfl, rfl⟩ := h2; exact nb y h1
    · exact cs_leaf y z
  · intro K hK
    rintro (v | v)
    · exact P.coord K (in1 K) (in2 K) hK v
    · exact fun i => intCast_mem K _
  · intro F hF
    exact P.back F (in1 F) (in2 F) fun v => hF (.inl v)

end LocalAngles
