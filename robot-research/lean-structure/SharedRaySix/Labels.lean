import SharedRaySix.Forms

/-! Normal coordinates for two bases sharing a ray, signed labels, and the bound four. -/

open scoped InnerProductSpace
open TriangleRules SevenAndThree

namespace SharedRaySix

variable {V : Type} {x : V → E} {U : E ≃ₗᵢ[ℝ] E} {h : ℝ}

/-- Coordinates given by three orthonormal rows. -/
theorem of_rows (r : Fin 3 → E) (hr : Orthonormal ℝ r) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ v c, U v c = ⟪r c, v⟫_ℝ := by
  let B : OrthonormalBasis (Fin 3) ℝ E := OrthonormalBasis.mk hr (by
    rw [hr.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)])
  have hB : ∀ c, B c = r c := fun c => by simp [B]
  exact ⟨B.repr, fun v c => by rw [B.repr_apply_apply, hB]⟩

def ax : Fin 2 → ℝ := ![1, 0]
def ay : Fin 2 → ℝ := ![0, 1]
def bx (h : ℝ) : Fin 2 → ℝ := ![1, -h]
def by' (h : ℝ) : Fin 2 → ℝ := ![h, 1]

/-- Normal coordinates: the mates `a 0`, `a 1` on the first two axes, `X` on the third, and the mates `b 0`,
`b 1` on the lines of `(1, h)` and `(-h, 1)` with `h > 0`. -/
structure Norm (x : V → E) (U : E ≃ₗᵢ[ℝ] E) (h : ℝ) (a b : Fin 2 → V) (X : V) : Prop where
  pos : 0 < h
  la : ∀ α, Line x U (a α) (ax α) (ay α) 0
  lb : ∀ β, Line x U (b β) (bx h β) (by' h β) 0
  lX : Line x U X 0 0 1

/-- `m` lists the two mates of `X` in `A`. -/
def Mates (A : Fin 3 → V) (m : Fin 2 → V) : Prop := m 0 = A 0 ∧ m 1 = A 1 ∨ m 0 = A 1 ∧ m 1 = A 0

theorem self_line (v : V) : Line x U v (U (x v) 0) (U (x v) 1) (U (x v) 2) :=
  ⟨1, one_ne_zero, by simp, by simp, by simp⟩

theorem exists_norm {A B : Fin 3 → V} (hS : SharedPair x A B) :
    ∃ (U : E ≃ₗᵢ[ℝ] E) (h : ℝ) (b : Fin 2 → V), Norm x U h ![A 0, A 1] b (A 2) ∧ Mates B b := by
  have hx := hS.rays
  have hr : Orthonormal ℝ fun c => ‖x (A c)‖⁻¹ • x (A c) := by
    refine ⟨fun c => norm_smul_inv_norm (𝕜 := ℝ) (hx.1 _), fun c d hcd => ?_⟩
    simp only [inner_smul_left, inner_smul_right, hS.baseA c d hcd, mul_zero]
  obtain ⟨U, hU⟩ := of_rows _ hr
  have hU' : ∀ v c, U v c = ‖x (A c)‖⁻¹ * ⟪x (A c), v⟫_ℝ := fun v c => by
    rw [hU]; simp [inner_smul_left]
  have off : ∀ c d, d ≠ c → U (x (A c)) d = 0 := fun c d h => by rw [hU', hS.baseA d c h, mul_zero]
  have on : ∀ c, U (x (A c)) c ≠ 0 := fun c => by
    rw [hU']
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hx.1 _))) (inner_self_ne_zero.2 (hx.1 _))
  have l0 : Line x U (A 0) 1 0 0 := ⟨_, on 0, by simp, by simp [off 0 1], by simp [off 0 2]⟩
  have l1 : Line x U (A 1) 0 1 0 := ⟨_, on 1, by simp [off 1 0], by simp, by simp [off 1 2]⟩
  have l2 : Line x U (A 2) 0 0 1 := ⟨_, on 2, by simp [off 2 0], by simp [off 2 1], by simp⟩
  have z0 : U (x (B 0)) 2 = 0 := by
    have := ((self_line (B 0)).orth l2).1 (by rw [hS.common]; exact hS.baseB 0 2 (by decide)); linarith
  have z1 : U (x (B 1)) 2 = 0 := by
    have := ((self_line (B 1)).orth l2).1 (by rw [hS.common]; exact hS.baseB 1 2 (by decide)); linarith
  have o := ((self_line (U := U) (B 0)).orth (self_line (B 1))).1 (hS.baseB 0 1 (by decide))
  have n0 := ne_zero3 (U := U) hx (B 0)
  have n1 := ne_zero3 (U := U) hx (B 1)
  have s0 := self_line (x := x) (U := U) (B 0)
  have s1 := self_line (x := x) (U := U) (B 1)
  rw [z0] at o n0 s0
  rw [z1] at o n1 s1
  generalize U (x (B 0)) 0 = p at *
  generalize U (x (B 0)) 1 = q at *
  generalize U (x (B 1)) 0 = p' at *
  generalize U (x (B 1)) 1 = q' at *
  have hp : p ≠ 0 := by
    intro h0
    have hq : q ≠ 0 := fun h => n0 ⟨h0, h, rfl⟩
    have hq' : q' = 0 := by
      have : q * q' = 0 := by rw [h0] at o; linarith
      exact (mul_eq_zero.1 this).resolve_left hq
    have hp' : p' ≠ 0 := fun h => n1 ⟨h, hq', rfl⟩
    have e1 := Line.eq hx (s0.scale (p' := 0) (q' := 1) (r' := 0) q hq (by rw [h0]; ring) (by ring) (by ring)) l1
    have e0 := Line.eq hx (s1.scale (p' := 1) (q' := 0) (r' := 0) p' hp' (by ring) (by rw [hq']; ring) (by ring)) l0
    refine hS.different fun a => ?_
    fin_cases a
    · exact ⟨1, e0.symm⟩
    · exact ⟨0, e1.symm⟩
    · exact ⟨2, hS.common⟩
  have hq : q ≠ 0 := by
    intro h0
    have hp' : p' = 0 := by
      have : p * p' = 0 := by rw [h0] at o; linarith
      exact (mul_eq_zero.1 this).resolve_left hp
    have hq' : q' ≠ 0 := fun h => n1 ⟨hp', h, rfl⟩
    have e0 := Line.eq hx (s0.scale (p' := 1) (q' := 0) (r' := 0) p hp (by ring) (by rw [h0]; ring) (by ring)) l0
    have e1 := Line.eq hx (s1.scale (p' := 0) (q' := 1) (r' := 0) q' hq' (by rw [hp']; ring) (by ring) (by ring)) l1
    refine hS.different fun a => ?_
    fin_cases a
    · exact ⟨0, e0.symm⟩
    · exact ⟨1, e1.symm⟩
    · exact ⟨2, hS.common⟩
  have hq' : q' ≠ 0 := by
    intro h0
    have : p * p' = 0 := by rw [h0] at o; linarith
    exact n1 ⟨(mul_eq_zero.1 this).resolve_left hp, h0, rfl⟩
  have la : ∀ α, Line x U ((![A 0, A 1] : Fin 2 → V) α) (ax α) (ay α) 0 := by
    intro α; fin_cases α
    · exact l0
    · exact l1
  rcases lt_or_gt_of_ne (div_ne_zero hq hp) with hneg | hpos
  · have hp' : p' ≠ 0 := by
      intro h0
      have : q * q' = 0 := by rw [h0] at o; linarith
      exact hq' ((mul_eq_zero.1 this).resolve_left hq)
    refine ⟨U, -(p / q), ![B 1, B 0], ⟨?_, la, fun β => ?_, l2⟩, Or.inr ⟨rfl, rfl⟩⟩
    · have : p / q = (q / p)⁻¹ := (inv_div q p).symm
      rw [this, neg_pos]; exact inv_lt_zero.2 hneg
    · fin_cases β
      · refine s1.scale p' hp' (by simp [bx]) ?_ (by ring)
        show q' = p' * -(p / q)
        field_simp; linarith
      · refine s0.scale q hq ?_ ?_ (by ring)
        · show p = q * -(-(p / q))
          field_simp
        · show q = q * 1
          ring
  · refine ⟨U, q / p, ![B 0, B 1], ⟨hpos, la, fun β => ?_, l2⟩, Or.inl ⟨rfl, rfl⟩⟩
    fin_cases β
    · refine s0.scale p hp (by simp [bx]) ?_ (by ring)
      show q = p * (q / p)
      field_simp
    · refine s1.scale q' hq' ?_ ?_ (by ring)
      · show p' = q' * -(q / p)
        field_simp; linarith
      · show q' = q' * 1
        ring

theorem d_ne (hh : 0 < h) (α β : Fin 2) : ax α * bx h β + ay α * by' h β ≠ 0 := by
  fin_cases α <;> fin_cases β <;> simp [ax, ay, bx, by', hh.ne']

theorem e_ne (hh : 0 < h) (α β : Fin 2) : ax α * by' h β - ay α * bx h β ≠ 0 := by
  fin_cases α <;> fin_cases β <;> simp [ax, ay, bx, by', hh.ne']

theorem b_rel (β β' : Fin 2) : bx h β' = bx h β ∧ by' h β' = by' h β ∨
    ∃ l : ℝ, l ^ 2 = 1 ∧ bx h β' = -l * by' h β ∧ by' h β' = l * bx h β := by
  fin_cases β <;> fin_cases β'
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨1, by norm_num, by simp [bx, by'], by simp [bx, by']⟩
  · exact Or.inr ⟨-1, by norm_num, by simp [bx, by'], by simp [bx, by']⟩
  · exact Or.inl ⟨rfl, rfl⟩

theorem a_rel (α α' : Fin 2) : ax α' = ax α ∧ ay α' = ay α ∨
    ∃ l : ℝ, l ^ 2 = 1 ∧ ax α' = -l * ay α ∧ ay α' = l * ax α := by
  fin_cases α <;> fin_cases α'
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨1, by norm_num, by simp [ax, ay], by simp [ax, ay]⟩
  · exact Or.inr ⟨-1, by norm_num, by simp [ax, ay], by simp [ax, ay]⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- A base that avoids `X`, apart from it. -/
structure Avoids (x : V → E) (X : V) (D : Fin 3 → V) : Prop where
  base : IsBase x D
  ne : ∀ i, D i ≠ X
  av : ∀ i, ⟪x (D i), x X⟫_ℝ ≠ 0

/-- The form with the labels `α`, `β`. -/
abbrev LForm (x : V → E) (U : E ≃ₗᵢ[ℝ] E) (h : ℝ) (D : Fin 3 → V) (α β : Fin 2) (t s : ℝ) : Prop :=
  Form x U D (ax α) (ay α) (bx h β) (by' h β) t s

theorem Norm.form {a b : Fin 2 → V} {X : V} (N : Norm x U h a b X) (hx : RealRays x) {D : Fin 3 → V}
    (hD : Avoids x X D) {α β : Fin 2} (h1 : ∃ i, ⟪x (a α), x (D i)⟫_ℝ = 0)
    (h2 : ∃ j, ⟪x (b β), x (D j)⟫_ℝ = 0) : ∃ t s, LForm x U h D α β t s := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact exists_form hx hD.base (N.la α) (N.lb β) N.lX (e_ne N.pos α β) hD.ne hD.av hi hj

/-- Two bases in contact have different signed labels on the A side. -/
theorem label_A (hx : RealRays x) (hh : 0 < h) {D D' : Fin 3 → V} {α β β' : Fin 2} {t s t' s' : ℝ}
    (f : LForm x U h D α β t s) (f' : LForm x U h D' α β' t' s') (hm : Meet x D D') (hap : Apart D D') :
    t * t' < 0 :=
  no_same_label hx f f' hm hap (d_ne hh α β) (e_ne hh α β) (b_rel β β')

/-- And on the B side. -/
theorem label_B (hx : RealRays x) (hh : 0 < h) {D D' : Fin 3 → V} {α α' β : Fin 2} {t s t' s' : ℝ}
    (f : LForm x U h D α β t s) (f' : LForm x U h D' α' β t' s') (hm : Meet x D D') (hap : Apart D D') :
    s * s' < 0 :=
  no_same_label hx f.swap f'.swap hm hap (by have := d_ne hh α β; intro h0; exact this (by linarith))
    (by have := e_ne hh α β; intro h0; exact this (by linarith)) (a_rel α α')

/-- Each base that avoids `X` has its targets among the mates. -/
theorem targets {A : Fin 3 → V} {a : Fin 2 → V} (ha : Mates A a) {D : Fin 3 → V}
    (hD : Avoids x (A 2) D) (h : Meet x A D) : ∃ α i, ⟪x (a α), x (D i)⟫_ℝ = 0 := by
  obtain ⟨c, i, hc⟩ := h
  have h2 : c ≠ 2 := by rintro rfl; exact hD.av i (by rw [real_inner_comm]; exact hc)
  have : c = 0 ∨ c = 1 := by omega
  rcases ha with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases this with rfl | rfl
  · exact ⟨0, i, by rw [h0]; exact hc⟩
  · exact ⟨1, i, by rw [h1]; exact hc⟩
  · exact ⟨1, i, by rw [h1]; exact hc⟩
  · exact ⟨0, i, by rw [h0]; exact hc⟩

theorem Further.avoids {A B : Fin 3 → V} {n : ℕ} {C : Fin n → Fin 3 → V} (hC : Further x A B C) {i : Fin n}
    (h : ¬UsesX x A (C i)) : Avoids x (A 2) (C i) :=
  ⟨hC.base i, fun a h' => hC.apartA i 2 a h'.symm, fun a h' => h ⟨a, h'⟩⟩

/-- **At most four.** -/
theorem at_most_four : AtMostFour := by
  intro V x A B hS n C hC
  obtain ⟨U, h, b, N, hb⟩ := exists_norm hS
  have hf : ∀ i, ∃ (l : Fin 2) (β : Fin 2) (t s : ℝ), ¬UsesX x A (C i) → LForm x U h (C i) l β t s := by
    intro i
    by_cases hi : UsesX x A (C i)
    · exact ⟨0, 0, 0, 0, fun h => absurd hi h⟩
    · have av := hC.avoids hi
      obtain ⟨α, k, h1⟩ := targets (a := ![A 0, A 1]) (Or.inl ⟨rfl, rfl⟩) av (hC.meetA i)
      obtain ⟨β, k', h2⟩ := targets hb (hS.common ▸ av) (hC.meetB i)
      obtain ⟨t, s, f⟩ := N.form hS.rays av ⟨k, h1⟩ ⟨k', h2⟩
      exact ⟨α, β, t, s, fun _ => f⟩
  choose l β t s f using hf
  classical
  have hinj : Set.InjOn (fun i => (l i, decide (0 < t i))) {i | ¬UsesX x A (C i)} := by
    intro i hi j hj hij
    by_contra hne
    have h1 : l i = l j := congrArg Prod.fst hij
    have h2 : (0 < t i ↔ 0 < t j) := decide_eq_decide.1 (congrArg Prod.snd hij)
    have fi := f i hi
    rw [h1] at fi
    have h3 := label_A hS.rays N.pos fi (f j hj) (hC.meet i j hne) (hC.apart i j hne)
    rcases mul_neg_iff.1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact absurd (h2.1 h4) (by linarith)
    · exact absurd (h2.2 h5) (by linarith)
  have := Set.ncard_le_ncard_of_injOn (t := Set.univ) _ (fun i _ => Set.mem_univ _) hinj
  refine this.trans (le_of_eq ?_)
  rw [Set.ncard_univ]; simp

end SharedRaySix
