import FiveLabels.Residue
import FiveLabels.Statement

/-! # From real rays with rational squared cosines to whole-number rays with labels -/

open scoped InnerProductSpace
open TriangleRules CosineField FiveClasses

namespace FiveLabels

variable {V : Type}

/-! ### Critical systems -/

/-- In a critical system every ray lies in a base and has a neighbour in a second frame. -/
theorem RayCritical.tight {x : V → E} (hx : RayCritical x) : Tight fun v w => ⟪x v, x w⟫_ℝ = 0 := by
  obtain ⟨s, T⟩ := exists_part hx.1
  have all : ∀ v, v ∈ s := by
    intro v
    by_contra hv
    refine hx.2 v ⟨fun w => hx.1.ne_zero _, fun a b h r => hx.1.not_parallel _ _ (fun e => h (Subtype.ext e)) r, fun c hc => ?_⟩
    have ne : ∀ a : s, (a : V) ≠ v := fun a e => hv (e ▸ a.2)
    obtain ⟨a, b, d, ab, ad, bd, ha, hb, hd⟩ := T.nocol {a | (⟨a, ne a⟩ : {w // w ≠ v}) ∈ c} (fun a ha b hb h => by
      have : a ≠ b := by rintro rfl; exact hx.1.ne_zero _ (inner_self_eq_zero.1 h)
      exact hc _ ha _ hb (fun e => this (Subtype.ext (by simpa using e))) h)
    have nn : ∀ a b : s, ⟪x a, x b⟫_ℝ = 0 → (⟨a, ne a⟩ : {w // w ≠ v}) ≠ ⟨b, ne b⟩ := fun a b h e => by
      have : (a : V) = b := by simpa using e
      rw [this] at h; exact hx.1.ne_zero _ (inner_self_eq_zero.1 h)
    exact ⟨_, _, _, nn a b ab, nn a d ad, nn b d bd, ab, ad, bd, ha, hb, hd⟩
  refine ⟨fun c hc => ?_, fun v => ?_, fun v => ?_⟩
  · obtain ⟨a, b, d, h⟩ := T.nocol {a | (a : V) ∈ c} (fun a ha b hb => hc a ha b hb)
    exact ⟨a, b, d, h⟩
  · obtain ⟨y, z, h⟩ := T.base ⟨v, all v⟩
    exact ⟨y, z, h⟩
  · obtain ⟨y, z, h1, h2, h3, h4⟩ := T.turn ⟨v, all v⟩
    exact ⟨y, z, h1, h2, fun e => h3 (Subtype.ext e), h4⟩

/-- A critical system is finite. -/
theorem RayCritical.finite {x : V → E} (hx : RayCritical x) : Finite V := by
  classical
  obtain ⟨T, hT, hc⟩ := exists_finite hx.1
  refine Set.finite_univ_iff.1 ((T.biUnion fun b => Finset.univ.image b).finite_toSet.subset fun v _ => ?_)
  by_contra hv
  have hv : ∀ b ∈ T, ∀ i, b i ≠ v := fun b hb i e => hv (by
    rw [Finset.mem_coe, Finset.mem_biUnion]; exact ⟨b, hb, e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  refine hx.2 v ⟨fun w => hx.1.ne_zero _, fun a b h r => hx.1.not_parallel _ _ (fun e => h (Subtype.ext e)) r, fun c h => ?_⟩
  obtain ⟨b, hb, hi⟩ := hc (Subtype.val '' c) (by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ k; exact h v hv w hw (fun e => k (congrArg _ e)))
  have o := (hT b hb).orth
  have nn : ∀ i j, i ≠ j → (⟨b i, hv b hb i⟩ : {w // w ≠ v}) ≠ ⟨b j, hv b hb j⟩ := fun i j ij e => by
    have e : b i = b j := congrArg Subtype.val e
    have := o i j ij
    simp only [Function.comp, e] at this
    exact hx.1.ne_zero _ (inner_self_eq_zero.1 this)
  exact ⟨⟨b 0, hv b hb 0⟩, ⟨b 1, hv b hb 1⟩, ⟨b 2, hv b hb 2⟩, nn 0 1 (by decide), nn 0 2 (by decide), nn 1 2 (by decide),
    o 0 1 (by decide), o 0 2 (by decide), o 1 2 (by decide), fun h => hi 0 ⟨_, h, rfl⟩, fun h => hi 1 ⟨_, h, rfl⟩,
    fun h => hi 2 ⟨_, h, rfl⟩⟩

/-! ### Whole-number coordinates -/

/-- **Rays with rational squared cosines and no colouring have whole-number coordinates in the ordinary metric.** -/
theorem exists_wholeCoordinates {x : V → E} (hx : IsKS x) (hr : RationalSquaredCosines x) : ∃ z, WholeCoordinates x z := by
  obtain ⟨p, q, X, k, M⟩ := exists_model hx hr
  obtain ⟨φ, hφ⟩ := (M.ordinary hx).ordinary M.hp M.hq
  have ne : ∀ v, φ (X v) ≠ 0 := by
    intro v e
    have := hφ (X v) (X v)
    rw [e] at this
    exact (M.Q_pos v).ne' (by rw [← this]; simp [B])
  choose r z hr hz e using fun v => exists_primitive (ne v)
  refine ⟨z, hz, fun v => r v * k v, fun v => mul_ne_zero (by exact_mod_cast hr v) (M.hk v), fun v w => ?_⟩
  have h : (dot (z v) (z w) : ℚ) = r v * r w * B p q (X v) (X w) := by rw [← B_rv, e, e, B_smul, B_smul', hφ]; ring
  have h' : ((dot (z v) (z w) : ℤ) : ℝ) = r v * r w * ((B p q (X v) (X w) : ℚ) : ℝ) := by exact_mod_cast h
  rw [intRay_inner, h', M.eq]; ring

/-- Coordinates give a model with the ordinary metric. -/
theorem WholeCoordinates.model {x : V → E} {z : V → Fin 3 → ℤ} (hz : WholeCoordinates x z) : ∃ k, Model x 1 1 (fun v => rv (z v)) k := by
  obtain ⟨h, k, k0, e⟩ := hz
  exact ⟨k, one_pos, one_pos, fun v => rv_ne (h v), k0, fun v w => by rw [← e, B_rv, intRay_inner]; push_cast; rfl⟩

/-- The class of the squared length of a ray. -/
noncomputable def L (z : V → Fin 3 → ℤ) (v : V) : G := lab 1 1 (rv (z v))

section
variable {x : V → E} (hx : RayCritical x) {z : V → Fin 3 → ℤ} (hz : WholeCoordinates x z)
include hz

theorem orth_iff (v w : V) : B 1 1 (rv (z v)) (rv (z w)) = 0 ↔ ⟪x v, x w⟫_ℝ = 0 := by
  obtain ⟨k, M⟩ := hz.model; exact M.orth v w

include hx

theorem tightR : Tight fun v w => B 1 1 (rv (z v)) (rv (z w)) = 0 := by
  simpa only [orth_iff hz] using hx.tight

theorem uniqR (v p q n : V) (a : B 1 1 (rv (z v)) (rv (z p)) = 0) (b : B 1 1 (rv (z v)) (rv (z q)) = 0)
    (c : B 1 1 (rv (z p)) (rv (z q)) = 0) (d : B 1 1 (rv (z v)) (rv (z n)) = 0) (e : B 1 1 (rv (z p)) (rv (z n)) = 0) : n = q := by
  rw [orth_iff hz] at a b c d e
  exact uniq hx.1 a b c d e

theorem hasLabel_iff (v : V) (s : ℕ) : HasLabel x v s ↔ Squarefree s ∧ cls s = L z v := by
  obtain ⟨k, M⟩ := hz.model
  constructor
  · rintro ⟨hs, y, w, ht, hc⟩
    exact ⟨hs, (M.inClass hx.1 ht (by exact_mod_cast hs.ne_zero)).1 (by exact_mod_cast hc)⟩
  · rintro ⟨hs, hc⟩
    obtain ⟨y, w, vy, vw, yw, h⟩ := hx.tight.turn v
    have ht : IsTurn x v y w := ⟨vy, vw, yw, h⟩
    exact ⟨hs, y, w, ht, by exact_mod_cast (M.inClass hx.1 ht (by exact_mod_cast hs.ne_zero)).2 hc⟩

/-- Every turn at `v` has the class of the label of `v`. -/
theorem turn_label {v y w : V} (ht : IsTurn x v y w) {s : ℕ} (hs : Squarefree s) :
    InClass s (Real.tan (turnAngle x y w) ^ 2) ↔ HasLabel x v s := by
  obtain ⟨k, M⟩ := hz.model
  rw [hasLabel_iff hx hz]
  exact ⟨fun h => ⟨hs, (M.inClass hx.1 ht (by exact_mod_cast hs.ne_zero)).1 (by exact_mod_cast h)⟩,
    fun h => by exact_mod_cast (M.inClass hx.1 ht (by exact_mod_cast hs.ne_zero)).2 h.2⟩

theorem exists_label (v : V) : ∃ s, HasLabel x v s := by
  obtain ⟨k, M⟩ := hz.model
  obtain ⟨y, w, vy, vw, yw, h⟩ := hx.tight.turn v
  have ht : IsTurn x v y w := ⟨vy, vw, yw, h⟩
  obtain ⟨s, h1, h2, -⟩ := M.exists_class hx.1 ht
  exact ⟨s, h1, y, w, ht, by exact_mod_cast h2⟩

theorem label_unique {v : V} {s t : ℕ} (h : HasLabel x v s) (h' : HasLabel x v t) : s = t := by
  rw [hasLabel_iff hx hz] at h h'
  exact sqf_inj h.1 h'.1 (h.2.trans h'.2.symm)

omit hx hz in
theorem mem_turnClasses {x : V → E} {s : ℕ} : s ∈ turnClasses x ↔ ∃ v, HasLabel x v s :=
  ⟨fun ⟨h, v, y, z, a, b⟩ => ⟨v, h, y, z, a, b⟩, fun ⟨v, h, y, z, a, b⟩ => ⟨h, v, y, z, a, b⟩⟩

/-- The classes of the rays are the classes of the labels. -/
theorem image_labels : (fun s : ℕ => cls s) '' turnClasses x = Set.range (L z) := by
  ext g
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨v, hv⟩ := mem_turnClasses.1 hs
    exact ⟨v, ((hasLabel_iff hx hz v s).1 hv).2.symm⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨s, hs⟩ := exists_label hx hz v
    exact ⟨s, mem_turnClasses.2 ⟨v, hs⟩, ((hasLabel_iff hx hz v s).1 hs).2⟩

theorem encard_labels : (turnClasses x).encard = (Set.range (L z)).encard := by
  rw [← image_labels hx hz, Set.InjOn.encard_image]
  intro s hs t ht h
  exact sqf_inj hs.1 ht.1 h

omit hx in
/-- Squared length and label have the same residue modulo 8. -/
theorem norm_label {v : V} {s : ℕ} (hs : Squarefree s) (h : cls s = L z v) : normSq (z v) % 8 = s % 8 := by
  have n := norm8 (hz.1 v)
  have s4 : (s : ℤ) % 4 ≠ 0 := by
    intro k
    have : 2 * 2 ∣ s := by omega
    exact absurd (Nat.isUnit_iff.1 (hs 2 this)) (by decide)
  refine (res8 (n := (s : ℤ)) (m := normSq (z v)) s4 (by omega) ?_).symm
  rw [← lab_rv]; exact_mod_cast h

end

end FiveLabels
