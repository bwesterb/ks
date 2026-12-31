import SevenFrames.Contact
import SevenFrames.Solve

/-!
# From seven bases to a world

The rays of a base are put in a given order, scaled to unit vectors, and given signs such that the determinant is 1 and the
first entries of the columns 0 and 1 of the matrix for the bases 0 and `j` are positive.
-/

open scoped InnerProductSpace
open TriangleRules BowTies Matrix

namespace SevenFrames

abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- A rotation matrix; its rows are the unit vectors of a base. -/
structure Frame (M : M3) : Prop where
  orth : M * Mᵀ = 1
  det : M.det = 1

def f3 (a : ℕ) : Fin 3 := Fin.ofNat 3 a
def f7 (i : ℕ) : Fin 7 := Fin.ofNat 7 i

/-- The inner products of the rows. -/
noncomputable def gram (M : ℕ → M3) (x y : ℕ) : ℝ := (M (bs x) * (M (bs y))ᵀ) (f3 (st x)) (f3 (st y))

lemma gram_ry (M : ℕ → M3) {i j a b : ℕ} (ha : a < 3) (hb : b < 3) :
    gram M (ry i a) (ry j b) = (M i * (M j)ᵀ) (f3 a) (f3 b) := by
  unfold gram; rw [bs_ry ha, bs_ry hb, st_ry ha, st_ry hb]

lemma gram_symm (M : ℕ → M3) (x y : ℕ) : gram M x y = gram M y x := by
  unfold gram
  rw [← Matrix.transpose_apply (M (bs y) * (M (bs x))ᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]

lemma f3_inj {a b : ℕ} (ha : a < 3) (hb : b < 3) : f3 a = f3 b ↔ a = b := by
  interval_cases a <;> interval_cases b <;> decide

lemma gram_one {M : ℕ → M3} (h : ∀ i, Frame (M i)) (i a b : ℕ) (ha : a < 3) (hb : b < 3) :
    gram M (ry i a) (ry i b) = if a = b then 1 else 0 := by
  rw [gram_ry M ha hb, (h i).orth, Matrix.one_apply]; simp only [f3_inj ha hb]

lemma gram_par {M : ℕ → M3} (h : ∀ i, Frame (M i)) (x y j : ℕ) :
    gram M x (ry j 0) * gram M (ry j 0) y + gram M x (ry j 1) * gram M (ry j 1) y +
      gram M x (ry j 2) * gram M (ry j 2) y = gram M x y := by
  have h1 : (M j)ᵀ * M j = 1 := mul_eq_one_comm.1 (h j).orth
  have h2 : (M (bs x) * (M j)ᵀ) * (M j * (M (bs y))ᵀ) = M (bs x) * (M (bs y))ᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M j)ᵀ, h1, Matrix.one_mul]
  have h3 := congrFun (congrFun h2 (f3 (st x))) (f3 (st y))
  rw [Matrix.mul_apply, Fin.sum_univ_three] at h3
  unfold gram
  simp only [bs_ry (show 0 < 3 by norm_num), bs_ry (show 1 < 3 by norm_num), bs_ry (show 2 < 3 by norm_num),
    st_ry (show 0 < 3 by norm_num), st_ry (show 1 < 3 by norm_num), st_ry (show 2 < 3 by norm_num)]
  exact h3

lemma gram_cof {M : ℕ → M3} (h : ∀ i, Frame (M i)) (x y : ℕ) :
    gram M x y = gram M (rot x) (rot y) * gram M (rot (rot x)) (rot (rot y)) -
      gram M (rot x) (rot (rot y)) * gram M (rot (rot x)) (rot y) := by
  have hR : ∀ i j, (M i * (M j)ᵀ)ᵀ = (M i * (M j)ᵀ).adjugate := by
    intro i j
    have h1 : (M j)ᵀ * M j = 1 := mul_eq_one_comm.1 (h j).orth
    have h2 : (M i * (M j)ᵀ) * (M i * (M j)ᵀ)ᵀ = 1 := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (M j)ᵀ, h1, Matrix.one_mul,
        (h i).orth]
    have h3 : (M i * (M j)ᵀ).det = 1 := by rw [Matrix.det_mul, Matrix.det_transpose, (h i).det, (h j).det, one_mul]
    calc (M i * (M j)ᵀ)ᵀ = ((M i * (M j)ᵀ).adjugate * (M i * (M j)ᵀ)) * (M i * (M j)ᵀ)ᵀ := by
          rw [Matrix.adjugate_mul, h3, one_smul, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  have h4 := congrFun (congrFun (hR (bs x) (bs y)) (f3 (st y))) (f3 (st x))
  rw [Matrix.transpose_apply, Matrix.adjugate_fin_three] at h4
  unfold gram
  simp only [bs_rot]
  have e : ∀ z, st (rot z) = (st z + 1) % 3 := fun z => st_ry (Nat.mod_lt _ (by norm_num))
  simp only [e]
  rw [h4]
  have hx := st_lt x
  have hy := st_lt y
  generalize st x = a at *
  generalize st y = b at *
  generalize M (bs x) * (M (bs y))ᵀ = R
  have e0 : f3 0 = 0 := rfl
  have e1 : f3 1 = 1 := rfl
  have e2 : f3 2 = 2 := rfl
  interval_cases a <;> interval_cases b <;> norm_num [e0, e1, e2] <;> ring

/-- The scalar product in coordinates. -/
def dt (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

lemma mul_tr (M M' : M3) (a b : Fin 3) : (M * M'ᵀ) a b = dt (M a) (M' b) := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]; rfl

/-- The unit vectors of a base, in the order `τ`, with prescribed signs for the first two. -/
theorem frame_exists {B : Fin 3 → E} (hB : IsBase B) (τ : Equiv.Perm (Fin 3)) (S : (Fin 3 → ℝ) → Prop)
    (hS : ∀ b : Fin 3, b ≠ 2 → ∀ c : ℝ, c ≠ 0 → S (fun k => c * B (τ b) k) ∨ S (fun k => -c * B (τ b) k)) :
    ∃ M : M3, Frame M ∧ (∀ a, ∃ c : ℝ, c ≠ 0 ∧ ∀ k, M a k = c * B (τ a) k) ∧ ∀ b : Fin 3, b ≠ 2 → S (M b) := by
  have hn : ∀ a, ‖B (τ a)‖ ≠ 0 := fun a => norm_ne_zero_iff.2 (hB.ne_zero _)
  -- choose the constants
  have h1 : ∀ a : Fin 3, ∃ c : ℝ, c ^ 2 * ‖B (τ a)‖ ^ 2 = 1 ∧ (a ≠ 2 → S (fun k => c * B (τ a) k)) := by
    intro a
    have e : (‖B (τ a)‖⁻¹) ^ 2 * ‖B (τ a)‖ ^ 2 = 1 := by have := hn a; field_simp
    by_cases ha : a = 2
    · exact ⟨_, e, fun h => absurd ha h⟩
    · rcases hS a ha _ (inv_ne_zero (hn a)) with h | h
      · exact ⟨_, e, fun _ => h⟩
      · exact ⟨-‖B (τ a)‖⁻¹, by rw [neg_sq]; exact e, fun _ => h⟩
  choose c hc hcS using h1
  have key : ∀ d : Fin 3 → ℝ, (∀ a, d a ^ 2 * ‖B (τ a)‖ ^ 2 = 1) →
      (Matrix.of fun a k => d a * B (τ a) k : M3) * (Matrix.of fun a k => d a * B (τ a) k : M3)ᵀ = 1 := by
    intro d hd
    ext a b
    rw [mul_tr, Matrix.one_apply]
    have : dt ((Matrix.of fun a k => d a * B (τ a) k : M3) a) ((Matrix.of fun a k => d a * B (τ a) k : M3) b) =
        d a * d b * ⟪B (τ a), B (τ b)⟫_ℝ := by
      rw [inner_coord]; simp only [dt, Matrix.of_apply]; ring
    rw [this]
    by_cases hab : a = b
    · subst hab; rw [real_inner_self_eq_norm_sq, ite_eq_left rfl, ← hd a]; ring
    · rw [hB.orth _ _ (fun h => hab (τ.injective h)), ite_eq_right hab, mul_zero]
  have hne : ∀ d : Fin 3 → ℝ, (∀ a, d a ^ 2 * ‖B (τ a)‖ ^ 2 = 1) → ∀ a, d a ≠ 0 := by
    intro d hd a h; have := hd a; rw [h] at this; simp at this
  have hdet : (Matrix.of fun a k => c a * B (τ a) k : M3).det = 1 ∨ (Matrix.of fun a k => c a * B (τ a) k : M3).det = -1 := by
    have := congrArg Matrix.det (key c hc)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    exact mul_self_eq_one_iff.1 this
  rcases hdet with h | h
  · exact ⟨_, ⟨key c hc, h⟩, fun a => ⟨c a, hne c hc a, fun k => rfl⟩, fun b hb => hcS b hb⟩
  · let d : Fin 3 → ℝ := fun a => if a = 2 then -c a else c a
    have hd : ∀ a, d a ^ 2 * ‖B (τ a)‖ ^ 2 = 1 := by
      intro a; simp only [d]; split
      · rw [neg_sq]; exact hc a
      · exact hc a
    refine ⟨Matrix.of fun a k => d a * B (τ a) k, ⟨key d hd, ?_⟩, fun a => ⟨d a, hne d hd a, fun k => rfl⟩, fun b hb => ?_⟩
    · rw [Matrix.det_fin_three] at h ⊢
      simp only [Matrix.of_apply, d] at h ⊢
      norm_num at h ⊢
      linarith
    · have : (Matrix.of fun a k => d a * B (τ a) k : M3) b = fun k => c b * B (τ b) k := by
        funext k; simp only [Matrix.of_apply, d, ite_eq_right hb]
      rw [this]; exact hcS b hb

/-! ### Slots -/

/-- `q i j` is the slot in base `i` of the contact with base `j`, for disjoint bases. -/
def IsSlots (B : Fin 7 → Fin 3 → E) (q : Fin 7 → Fin 7 → Fin 3) : Prop :=
  ∀ i j, Apart (B i) (B j) → ∀ a b, ⟪B i a, B j b⟫_ℝ = 0 ↔ q i j = a ∧ q j i = b

theorem slots_exist {B : Fin 7 → Fin 3 → E} (hB : ∀ i, IsBase (B i))
    (hc : ∀ i j, Apart (B i) (B j) → InContact (B i) (B j)) : ∃ q, IsSlots B q := by
  classical
  have h : ∀ i j, ∃ a, Apart (B i) (B j) → ∃ b, ⟪B i a, B j b⟫_ℝ = 0 := by
    intro i j
    by_cases h : Apart (B i) (B j)
    · obtain ⟨a, b, h1⟩ := hc i j h; exact ⟨a, fun _ => ⟨b, h1⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose q hq using h
  refine ⟨q, fun i j hij a b => ?_⟩
  obtain ⟨b', h1⟩ := hq i j hij
  obtain ⟨a', h2⟩ := hq j i (hij.symm (hB j))
  have h3 := contact_unique (hB i) (hB j) hij h1 (sym0 h2)
  rw [h3.2] at h1
  constructor
  · intro h; exact contact_unique (hB i) (hB j) hij h1 h
  · rintro ⟨rfl, rfl⟩; exact h1

/-- The slots after a change of the order of the bases and of the rays. -/
def slots (q : Fin 7 → Fin 7 → Fin 3) (σ : Equiv.Perm (Fin 7)) (τ : Fin 7 → Equiv.Perm (Fin 3)) (i j : ℕ) : ℕ :=
  ((τ (f7 i)).symm (q (σ (f7 i)) (σ (f7 j)))).val

lemma f3_val (a : Fin 3) : f3 a.val = a := by revert a; decide
lemma f3_eq {a : ℕ} (h : a < 3) (b : Fin 3) : b.val = a ↔ b = f3 a := by
  rw [Fin.ext_iff]; show _ ↔ b.val = a % 3; rw [Nat.mod_eq_of_lt h]

lemma slots_eq {q : Fin 7 → Fin 7 → Fin 3} {σ : Equiv.Perm (Fin 7)} {τ : Fin 7 → Equiv.Perm (Fin 3)} {i j a : ℕ} (ha : a < 3) :
    slots q σ τ i j = a ↔ q (σ (f7 i)) (σ (f7 j)) = τ (f7 i) (f3 a) := by
  unfold slots; rw [f3_eq ha, Equiv.symm_apply_eq]

lemma slots_congr {q : Fin 7 → Fin 7 → Fin 3} {σ : Equiv.Perm (Fin 7)} {τ : Fin 7 → Equiv.Perm (Fin 3)} {i j k : ℕ} :
    slots q σ τ i j = slots q σ τ i k ↔ q (σ (f7 i)) (σ (f7 j)) = q (σ (f7 i)) (σ (f7 k)) := by
  unfold slots; rw [← Fin.ext_iff, (τ (f7 i)).symm.injective.eq_iff]

/-- **The world of seven bases.**  What is left as a hypothesis is only about the table of slots. -/
theorem build (P : Pat) {B : Fin 7 → Fin 3 → E} (hB : ∀ i, IsBase (B i)) (hm : NoMixedTriple B)
    {q : Fin 7 → Fin 7 → Fin 3} (hq : IsSlots B q) (σ : Equiv.Perm (Fin 7)) (τ : Fin 7 → Equiv.Perm (Fin 3))
    (hd : ∀ i j, P.dj i j = true → Apart (B (σ (f7 i))) (B (σ (f7 j))))
    (hs : P.sh = true → OnRay (B (σ 5) (τ 5 0)) (B (σ 6) (τ 6 0)) ∧ ¬SameBase (B (σ 5)) (B (σ 6)))
    (use0 : ∀ i, i < 7 → (P.sh = true → i < 5) → slots q σ τ i (if i = 0 then 1 else 0) = 0)
    (use : ∀ i j, i < 7 → j < 7 → i ≠ j → (P.sh = true → i < 5) → slots q σ τ i j = 2 → ∃ h < j, h ≠ i ∧ slots q σ τ i h = 1)
    (facts : ∀ f ∈ P.facts, (slots q σ τ f.2.1 f.2.2.1 = f.2.2.2 ↔ f.1 = true))
    (load : ∀ i a, ∀ L : List ℕ, i < 7 → L.Nodup → (∀ j ∈ L, j < 7 ∧ j ≠ i) → P.ml < L.length → ∃ j ∈ L, slots q σ τ i j ≠ a)
    (exc : ∀ t ∈ XC P, ¬∀ i j, P.dj i j = true → slots q σ τ i j = tab t i j) :
    ∃ G, World P (XC P) G (slots q σ τ) := by
  obtain ⟨M0, hM0, hc0, -⟩ := frame_exists (hB (σ 0)) (τ 0) (fun _ => True) (fun _ _ _ _ => Or.inl trivial)
  let S : (Fin 3 → ℝ) → Prop := fun v => 0 < dt (M0 0) v ∨ (dt (M0 0) v = 0 ∧ 0 < dt (M0 1) v)
  have hS1 : ∀ v, S v → S (fun k => -v k) → False := by
    intro v h1 h2
    have e : ∀ u, dt u (fun k => -v k) = -dt u v := fun u => by simp only [dt]; ring
    simp only [S, e] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith [h1, h2]
  have hdj0 : ∀ j : Fin 7, j ≠ 0 → P.dj 0 j.val = true := by
    intro j hj
    have : j.val ≠ 0 := fun h => hj (Fin.ext h)
    rw [dj_iff, ← Bool.not_eq_true, sp_iff]; have := j.isLt; omega
  have hf : ∀ j : Fin 7, f7 j.val = j := by decide
  have hM : ∀ j : Fin 7, ∃ M : M3, Frame M ∧ (∀ a, ∃ c : ℝ, c ≠ 0 ∧ ∀ k, M a k = c * B (σ j) (τ j a) k) ∧
      (j ≠ 0 → ∀ b : Fin 3, b ≠ 2 → S (M b)) ∧ (j = 0 → M = M0) := by
    intro j
    by_cases hj : j = 0
    · subst hj; exact ⟨M0, hM0, hc0, fun h => absurd rfl h, fun _ => rfl⟩
    · obtain ⟨M, h1, h2, h3⟩ := frame_exists (hB (σ j)) (τ j) S (by
        intro b _ c hc
        have hap := hd 0 j.val (hdj0 j hj)
        rw [hf j] at hap
        have hap : Apart (B (σ 0)) (B (σ j)) := hap
        have e : ∀ u, dt u (fun k => -c * B (σ j) (τ j b) k) = -dt u (fun k => c * B (σ j) (τ j b) k) := fun u => by
          simp only [dt]; ring
        simp only [S, e]
        by_contra hn
        rw [not_or, not_or, not_or, not_and, not_and] at hn
        have h0 : dt (M0 0) (fun k => c * B (σ j) (τ j b) k) = 0 := by linarith [hn.1.1, hn.2.1]
        have h1 : dt (M0 1) (fun k => c * B (σ j) (τ j b) k) = 0 := by
          have h2 := hn.1.2 h0
          have h3 := hn.2.2 (by rw [h0, neg_zero])
          linarith
        have h2 : ∀ a, dt (M0 a) (fun k => c * B (σ j) (τ j b) k) = 0 → ⟪B (σ j) (τ j b), B (σ 0) (τ 0 a)⟫_ℝ = 0 := by
          intro a ha
          obtain ⟨d, hd0, hdk⟩ := hc0 a
          have : d * c * ⟪B (σ j) (τ j b), B (σ 0) (τ 0 a)⟫_ℝ = 0 := by
            rw [← ha, inner_coord]; simp only [dt, hdk]; ring
          exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hd0 hc)
        obtain ⟨e, -, -, he⟩ := third_ray (hB (σ 0)) (fun h => by simpa using (τ 0).injective h) (h2 0 h0) (h2 1 h1)
        exact hap.symm (hB _) _ _ he)
      exact ⟨M, h1, h2, fun _ => h3, fun h => absurd h hj⟩
  choose M' hF hrow hsgn hM0' using hM
  let M : ℕ → M3 := fun i => M' (f7 i)
  have hMF : ∀ i, Frame (M i) := fun i => hF _
  -- right angles
  have hperp : ∀ i j a b, (M i * (M j)ᵀ) a b = 0 ↔
      ⟪B (σ (f7 i)) (τ (f7 i) a), B (σ (f7 j)) (τ (f7 j) b)⟫_ℝ = 0 := by
    intro i j a b
    obtain ⟨c, hc, hck⟩ := hrow (f7 i) a
    obtain ⟨d, hd', hdk⟩ := hrow (f7 j) b
    have : (M i * (M j)ᵀ) a b = c * d * ⟪B (σ (f7 i)) (τ (f7 i) a), B (σ (f7 j)) (τ (f7 j) b)⟫_ℝ := by
      rw [mul_tr, inner_coord]; simp only [dt, M, hck, hdk]; ring
    rw [this, mul_eq_zero]
    exact ⟨fun h => h.resolve_left (mul_ne_zero hc hd'), Or.inr⟩
  have hap : ∀ {i j}, P.dj i j = true → Apart (B (σ (f7 i))) (B (σ (f7 j))) := fun h => hd _ _ h
  have hcon : ∀ {i j}, P.dj i j = true →
      ⟪B (σ (f7 i)) (q (σ (f7 i)) (σ (f7 j))), B (σ (f7 j)) (q (σ (f7 j)) (σ (f7 i)))⟫_ℝ = 0 := fun h =>
    (hq _ _ (hap h) _ _).2 ⟨rfl, rfl⟩
  have hshared : P.sh = true → M' 5 0 = M' 6 0 := by
    intro h
    obtain ⟨⟨r, hr⟩, -⟩ := hs h
    obtain ⟨c, hc, hck⟩ := hrow 5 0
    obtain ⟨d, hd', hdk⟩ := hrow 6 0
    have e : ∀ k, M' 5 0 k = (c * r / d) * M' 6 0 k := by
      intro k; rw [hck, hdk, hr, PiLp.smul_apply, smul_eq_mul]; field_simp
    have u : ∀ j : Fin 7, dt (M' j 0) (M' j 0) = 1 := by
      intro j; rw [← mul_tr, (hF j).orth]; rfl
    have h1 : (c * r / d) ^ 2 = 1 := by
      have h5 := u 5; have h6 := u 6
      simp only [dt, e] at h5 h6
      linear_combination h5 - (c * r / d) ^ 2 * h6
    have s5 := hsgn 5 (by decide) 0 (by decide)
    have s6 := hsgn 6 (by decide) 0 (by decide)
    rcases (show c * r / d = 1 ∨ c * r / d = -1 by have := h1; rw [sq] at this; exact mul_self_eq_one_iff.1 this) with h2 | h2
    · funext k; rw [e, h2, one_mul]
    · exfalso
      refine hS1 _ s6 ?_
      have : M' 5 0 = fun k => -M' 6 0 k := by funext k; rw [e, h2]; ring
      rwa [← this]
  refine ⟨gram M, ?_⟩
  constructor
  · exact gram_symm M
  · exact fun i a b _ ha hb => gram_one hMF i a b ha hb
  · exact fun x y j _ _ _ => gram_par hMF x y j
  · exact fun x y _ _ _ => gram_cof hMF x y
  · exact fun i j => Fin.isLt _
  · intro i j a b hij ha hb
    rw [gram_ry M ha hb, hperp, hq _ _ (hap hij), slots_eq ha, slots_eq hb]
  · intro i j k hij hik hjk
    rw [slots_congr, slots_congr]
    rintro ⟨h1, h2⟩
    have a1 := hcon hij
    have a2 := hcon hik
    have a3 := hcon hjk
    rw [← h1] at a2
    rw [← h2] at a3
    have h3 := no_two_repetitions (hB _) (hB _) (hB _) (hap hik) (hap hjk) a1 a2 a3
    rw [← h3] at a3
    exact hm _ _ _ (hap hij) (hap hik) (hap hjk) _ _ _ ⟨a1, a2, a3⟩
  · intro i j k l hij hjk hkl hli hik hjl
    simp only [slots_congr]
    rintro ⟨h1, h2, h3, h4⟩
    have a1 := hcon hij
    have a2 := hcon hjk
    have a3 := hcon hkl
    have a4 := hcon hli
    rw [← h2] at a2
    rw [← h3] at a3
    rw [← h1, ← h4] at a4
    exact no_square (hB _) (hB _) (hB _) (hB _) (hap hik) (hap hjl) a1 a2 a3 a4
  · intro h
    have e := hshared h
    have e5 : ∀ a b, (M 5 * (M 6)ᵀ) a b = dt (M' 5 a) (M' 6 b) := fun a b => mul_tr _ _ a b
    have o : ∀ j a b, dt (M' j a) (M' j b) = (1 : M3) a b := fun j a b => by rw [← mul_tr, (hF j).orth]
    have g : ∀ a b, a < 3 → b < 3 → gram M (ry 5 a) (ry 6 b) = dt (M' 5 (f3 a)) (M' 6 (f3 b)) := fun a b ha hb => by
      rw [gram_ry M ha hb, e5]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [show 15 = ry 5 0 from rfl, show 18 = ry 6 0 from rfl, g 0 0 (by norm_num) (by norm_num)]
      show dt (M' 5 0) (M' 6 0) = 1
      rw [e, o]; rfl
    · rw [show 15 = ry 5 0 from rfl, show 19 = ry 6 1 from rfl, g 0 1 (by norm_num) (by norm_num)]
      show dt (M' 5 0) (M' 6 1) = 0
      rw [e, o]; rfl
    · rw [show 15 = ry 5 0 from rfl, show 20 = ry 6 2 from rfl, g 0 2 (by norm_num) (by norm_num)]
      show dt (M' 5 0) (M' 6 2) = 0
      rw [e, o]; rfl
    · rw [show 16 = ry 5 1 from rfl, show 18 = ry 6 0 from rfl, g 1 0 (by norm_num) (by norm_num)]
      show dt (M' 5 1) (M' 6 0) = 0
      rw [← e, o]; rfl
    · rw [show 17 = ry 5 2 from rfl, show 18 = ry 6 0 from rfl, g 2 0 (by norm_num) (by norm_num)]
      show dt (M' 5 2) (M' 6 0) = 0
      rw [← e, o]; rfl
  · intro h
    obtain ⟨h1, h2⟩ := hs h
    have g : ∀ a b, a < 3 → b < 3 → a ≠ 0 → b ≠ 0 → gram M (ry 5 a) (ry 6 b) ≠ 0 := by
      intro a b ha hb ha0 hb0
      rw [gram_ry M ha hb, Ne, hperp]
      refine mates_not_orth (hB _) (hB _) h2 h1 ?_ ?_
      · intro h; have := (τ 5).injective h; rw [show (0 : Fin 3) = f3 0 from rfl, f3_inj ha (by norm_num)] at this; exact ha0 this
      · intro h; have := (τ 6).injective h; rw [show (0 : Fin 3) = f3 0 from rfl, f3_inj hb (by norm_num)] at this; exact hb0 this
    exact ⟨g 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num), g 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      g 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num), g 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact use0
  · exact use
  · exact facts
  · exact load
  · intro j b hj hj7 hb
    have h0 : M 0 = M0 := hM0' 0 rfl
    have hj0 : f7 j ≠ 0 := by
      intro h; have := congrArg Fin.val h; change j % 7 = 0 at this; omega
    have h1 := hsgn (f7 j) hj0 (f3 b) (by interval_cases b <;> decide)
    have g : ∀ a, a < 3 → gram M a (ry j b) = dt (M0 (f3 a)) (M' (f7 j) (f3 b)) := by
      intro a ha
      have : a = ry 0 a := by rw [ry_eq]; omega
      conv_lhs => rw [this]
      rw [gram_ry M ha (by omega), mul_tr, h0]
    rw [g 0 (by norm_num), g 1 (by norm_num)]
    exact h1
  · exact exc

end SevenFrames
