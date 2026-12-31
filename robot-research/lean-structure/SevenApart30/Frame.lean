import SevenApart30.Statement
import EssentialBases.Main
import QuadrantSwitches.Main

/-!
# A frame of a system without a colouring: the family of the remaining bases is blocked, and the bounds of 051l hold

`x` rays, `L` a list of bases without a colouring, `e` any orthonormal frame (present or not); `b` lists the remaining bases.
Used for 056e, 056f and 056g.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult
open TwelveInterior hiding pos

namespace SevenApart30

/-! ### Vectors -/

lemma Pl.ne {i j : Fin 3} {u : Vec} (h : Pl i u) (hj : j ≠ i) : u j ≠ 0 := h.2 j hj

lemma Pl.unique {i j : Fin 3} {u : Vec} (h : Pl i u) (h' : Pl j u) : i = j := by
  by_contra hij; exact h'.2 i hij h.1

/-- Rays of two different planes are not orthogonal. -/
lemma Pl.cross {i j : Fin 3} (hij : i ≠ j) {u v : Vec} (hu : Pl i u) (hv : Pl j v) : dot u v ≠ 0 := by
  obtain ⟨k, h1, h2, hd⟩ : ∃ k, k ≠ i ∧ k ≠ j ∧ dot u v = u i * v i + u j * v j + u k * v k := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact ⟨0, by decide, by decide, by simp [dot] <;> ring⟩
      | exact ⟨1, by decide, by decide, by simp [dot] <;> ring⟩
      | exact ⟨2, by decide, by decide, by simp [dot] <;> ring⟩
  rw [hd, hu.1, hv.1, zero_mul, mul_zero, zero_add, zero_add]
  exact mul_ne_zero (hu.2 k h1) (hv.2 k h2)

lemma Pl.nonzero {i : Fin 3} {u : Vec} (h : Pl i u) : u ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact fun e => h.2 j hj (by rw [e]; rfl)

lemma Pl.self {i : Fin 3} {u : Vec} (h : Pl i u) : dot u u ≠ 0 := EssentialBases.dot_self_ne (Pl.nonzero h)

/-- Parallel projections of a plane: two rays of one plane at right angles to a third one are on one line. -/
lemma Pl.par {i : Fin 3} {u v w : Vec} (hu : Pl i u) (hv : Pl i v) (hw : Pl i w) (h1 : dot u v = 0) (h2 : dot u w = 0) :
    ∃ s : ℝ, w = s • v := by
  obtain ⟨j, k, hj, hk, hjk, hl, hd⟩ := three i
  have s := same_of_dot hu h1 h2 j k hj hk
  refine ⟨w j / v j, ?_⟩
  have hvj := hv.2 j hj
  ext l
  rcases hl l with rfl | rfl | rfl
  · simp [hv.1, hw.1]
  · simp [hvj]
  · simp only [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination s

section
variable {V : Type} {x : V → E} {L : Finset (Finset V)} {e : Fin 3 → E}

/-- Coordinates of a ray. -/
noncomputable abbrev at_ (x : V → E) (e : Fin 3 → E) (v : V) : Vec := coords e (x v)

lemma orth_iff (he : Orthonormal ℝ e) {v w : V} : ⟪x v, x w⟫_ℝ = 0 ↔ dot (at_ x e v) (at_ x e w) = 0 := by
  rw [inner_eq_dot he]

lemma par_iff (he : Orthonormal ℝ e) {v w : E} {s : ℝ} : coords e v = s • coords e w ↔ v = s • w := by
  constructor
  · intro h
    rw [← sub_eq_zero]
    by_contra h0
    refine coords_ne he h0 ?_
    ext i
    have := congrFun h i
    simp only [coords, inner_sub_right, inner_smul_right, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    rw [this, sub_self]
  · rintro rfl; exact coords_smul s w

lemma par_eq (hx : Cutting.IsRays x) (he : Orthonormal ℝ e) {v w : V} {s : ℝ} (h : at_ x e w = s • at_ x e v) : w = v := by
  by_contra hne
  exact hx.not_parallel v w (Ne.symm hne) s ((par_iff he).1 h)

lemma at_inj (hx : Cutting.IsRays x) (he : Orthonormal ℝ e) : Function.Injective (at_ x e) := fun v w h =>
  par_eq hx he (s := 1) (by rw [one_smul]; exact h)

/-- The rays of the system in the plane `i`, on no axis. -/
noncomputable def planeRays [Fintype V] (x : V → E) (e : Fin 3 → E) (i : Fin 3) : Finset Vec :=
  (Finset.univ.filter fun v => Pl i (at_ x e v)).image (at_ x e)

lemma mem_planeRays [Fintype V] {i : Fin 3} {h : Vec} : h ∈ planeRays x e i ↔ ∃ v, Pl i (at_ x e v) ∧ at_ x e v = h := by
  simp [planeRays]

/-- `b` lists the remaining bases, each once, with their three rays. -/
structure Listing {κ : Type*} (x : V → E) (L : Finset (Finset V)) (e : Fin 3 → E) (b : κ → Fin 3 → V) : Prop where
  inj : ∀ k, Function.Injective (b k)
  mem : ∀ k, Finset.univ.image (b k) ∈ residual x L e
  all : ∀ t ∈ residual x L e, ∃ k, Finset.univ.image (b k) = t
  one : ∀ k l, Finset.univ.image (b k) = Finset.univ.image (b l) → k = l

/-- The coordinates of the listed bases. -/
noncomputable def fam {κ : Type*} (x : V → E) (e : Fin 3 → E) (b : κ → Fin 3 → V) : κ → Fin 3 → Vec := fun k j => at_ x e (b k j)

theorem exists_listing (hT : Realizes x L) {n : ℕ} (hn : (residual x L e).card = n) : ∃ b : Fin n → Fin 3 → V, Listing x L e b := by
  let s := ((residual x L e).equivFinOfCardEq hn).symm
  choose p hp hm hall using fun k : Fin n => exists_enum (hT _ (mem_residual.1 (s k).2).1).1
  have im : ∀ k, Finset.univ.image (p k) = (s k).1 := fun k => by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨j, rfl⟩; exact hm k j, fun h => (hall k v h).imp fun _ => Eq.symm⟩
  refine ⟨p, hp, fun k => by rw [im]; exact (s k).2, fun t ht => ⟨s.symm ⟨t, ht⟩, by rw [im]; simp⟩, fun k l h => ?_⟩
  rw [im, im] at h
  exact s.injective (Subtype.ext h)

namespace Listing
variable {κ : Type*} {b : κ → Fin 3 → V} (B : Listing x L e b)
include B

lemma reorder {κ' : Type*} (s : κ' ≃ κ) : Listing x L e (b ∘ s) where
  inj k := B.inj _
  mem k := B.mem _
  all t ht := by obtain ⟨k, hk⟩ := B.all t ht; exact ⟨s.symm k, by simpa using hk⟩
  one k l h := s.injective (B.one _ _ h)

lemma base (k : κ) : Finset.univ.image (b k) ∈ L := (mem_residual.1 (B.mem k)).1

lemma mem_base (k : κ) (j : Fin 3) : b k j ∈ Finset.univ.image (b k) := Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma has_kind (hT : Realizes x L) (he : Orthonormal ℝ e) (k : κ) : ∃ w, HasKind (fam x e b k) w :=
  residual_kind hT he (B.mem k) (B.inj k) (B.mem_base k)

lemma orth (hT : Realizes x L) (he : Orthonormal ℝ e) (k : κ) {i j : Fin 3} (hij : i ≠ j) : dot (fam x e b k i) (fam x e b k j) = 0 :=
  (orth_iff he).1 ((hT _ (B.base k)).2.2 _ (B.mem_base k i) _ (B.mem_base k j) ((B.inj k).ne hij))

lemma no_axis (hT : Realizes x L) (he : Orthonormal ℝ e) (k : κ) (j i : Fin 3) : ¬Ax i (fam x e b k j) := fun h =>
  (mem_residual.1 (B.mem k)).2 _ (B.mem_base k j) i (onLine_of_ax he h)

lemma ray_cases (hx : Cutting.IsRays x) (hT : Realizes x L) (he : Orthonormal ℝ e) (k : κ) (j : Fin 3) :
    Interior (fam x e b k j) ∨ ∃ i, Pl i (fam x e b k j) := by
  rcases classify (coords_ne he (hx.ne_zero (b k j))) with h | h | ⟨i, h⟩
  exacts [Or.inl h, Or.inr h, absurd h (B.no_axis hT he k j i)]

end Listing

/-- **The set of plane rays belongs to the family.** -/
theorem planes_of [Fintype V] (hx : Cutting.IsRays x) (he : Orthonormal ℝ e) {κ : Type*} (b : κ → Fin 3 → V) :
    Planes (fam x e b) (planeRays x e) where
  plane i h hh := by obtain ⟨v, hv, rfl⟩ := mem_planeRays.1 hh; exact hv
  present k j i h := mem_planeRays.2 ⟨_, h, rfl⟩
  lines i h hh h' hh' s e' := by
    obtain ⟨v, -, rfl⟩ := mem_planeRays.1 hh
    obtain ⟨w, -, rfl⟩ := mem_planeRays.1 hh'
    rw [par_eq hx he e']
  rays k j l j' s h := by
    have : b l j' = b k j := par_eq hx he h
    simp only [fam, this]

/-! ### No choice -/

/-- **A choice would give a colouring** (056 section 2 and 056e section 4, with the plane rays that are present). -/
theorem blocked_of [Fintype V] (hx : Cutting.IsRays x) (hT : Realizes x L) (hK : VectorUncolourable x L) (he : Orthonormal ℝ e)
    {κ : Type*} {b : κ → Fin 3 → V} (B : Listing x L e b) : Blocked (fam x e b) (planeRays x e) := by
  rintro ⟨a, f, h1, h2, h3⟩
  let y := at_ x e
  have y0 : ∀ v, y v ≠ 0 := fun v => coords_ne he (hx.ne_zero v)
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  -- free: orthogonal to no chosen ray
  let F : V → Prop := fun v => ∀ k, dot (y v) (y (b k (f k))) ≠ 0
  let S : V → Prop := fun v => ∃ i, i ≠ a ∧ Pl i (y v) ∧ F v ∧ ∃ v', Pl i (y v') ∧ dot (y v) (y v') = 0 ∧ (F v' → v < v')
  let c : Set V := {v | Ax a (y v) ∨ (∃ k, v = b k (f k)) ∨ S v}
  have ax : ∀ {v w}, Ax a (y v) → w ∈ c → v ≠ w → dot (y v) (y w) ≠ 0 := by
    rintro v w hv (hw | ⟨k, rfl⟩ | ⟨i, hi, hw, -⟩) hvw h0
    · exact hw.1 (hv.zero h0)
    · exact h1 k (hv.zero h0)
    · exact hw.2 a (Ne.symm hi) (hv.zero h0)
  have indep : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0 := by
    intro v hv w hw hvw h0
    have h0 := (orth_iff he).1 h0
    have h0' : dot (y w) (y v) = 0 := by rw [dot_comm]; exact h0
    rcases hv with hv | hv
    · exact ax hv hw hvw h0
    rcases hw with hw' | hw'
    · exact ax hw' (Or.inr hv) (Ne.symm hvw) h0'
    rcases hv with ⟨k, rfl⟩ | ⟨i, hi, pv, Fv, v', pv', o, lt⟩
    · rcases hw' with ⟨l, rfl⟩ | ⟨i, hi, pw, Fw, -⟩
      · exact h2 k l h0
      · exact Fw k h0'
    · rcases hw' with ⟨l, rfl⟩ | ⟨j, hj, pw, Fw, w', pw', o', lt'⟩
      · exact Fv l h0
      · by_cases hij : i = j
        · subst hij
          obtain ⟨s, hs⟩ := Pl.par pv pw pv' h0 o
          obtain rfl : v' = w := par_eq hx he hs
          obtain ⟨s, hs⟩ := Pl.par pw pv pw' h0' o'
          obtain rfl : w' = v := par_eq hx he hs
          exact lt_asymm (lt Fw) (lt' Fv)
        · exact Pl.cross hij pv pw h0
  obtain ⟨t, ht, miss⟩ := hK c indep
  obtain ⟨t3, -, tor⟩ := hT t ht
  by_cases hr : t ∈ residual x L e
  · obtain ⟨k, rfl⟩ := B.all t hr
    exact miss _ (B.mem_base k (f k)) (Or.inr (Or.inl ⟨k, rfl⟩))
  rw [mem_residual] at hr
  push Not at hr
  obtain ⟨u, hu, i, hi⟩ := hr ht
  have axu : Ax i (y u) := ax_of_onLine he (hx.ne_zero u) hi
  by_cases hia : i = a
  · subst hia; exact miss u hu (Or.inl axu)
  obtain ⟨v, w, hvw, e1⟩ : ∃ v w, v ≠ w ∧ t.erase u = {v, w} :=
    Finset.card_eq_two.1 (by rw [Finset.card_erase_of_mem hu, t3])
  have hv : v ≠ u ∧ v ∈ t := Finset.mem_erase.1 (by rw [e1]; simp)
  have hw : w ≠ u ∧ w ∈ t := Finset.mem_erase.1 (by rw [e1]; simp)
  have o : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → dot (y p) (y q) = 0 := fun p hp q hq hpq => (orth_iff he).1 (tor p hp q hq hpq)
  have z1 : y v i = 0 := axu.zero (o u hu v hv.2 hv.1.symm)
  have z2 : y w i = 0 := axu.zero (o u hu w hw.2 hw.1.symm)
  have vw := o v hv.2 w hw.2 hvw
  have axis : ∀ {p q}, p ∈ t → q ∈ t → y p i = 0 → y q i = 0 → dot (y p) (y q) = 0 → ∀ j, Ax j (y p) → False := by
    intro p q hp hq zp zq o j hj
    by_cases hja : j = a
    · subst hja; exact miss p hp (Or.inl hj)
    · refine miss q hq (Or.inl ?_)
      have qj := hj.zero o
      have hij : i ≠ j := by rintro rfl; exact hj.1 zp
      have h4 : ∀ l, l ≠ a → y q l = 0 := fun l hl => by
        have : l = i ∨ l = j := by omega
        rcases this with rfl | rfl <;> assumption
      exact ⟨fun h => y0 q (_root_.funext fun l => by by_cases hl : l = a; exacts [hl ▸ h, h4 l hl]), h4⟩
  have pl : ∀ {p q}, p ∈ t → q ∈ t → y p i = 0 → y q i = 0 → dot (y p) (y q) = 0 → Pl i (y p) := by
    intro p q hp hq zp zq o
    rcases classify (y0 p) with h | ⟨j, h⟩ | ⟨j, h⟩
    · exact absurd zp (h i)
    · obtain rfl : i = j := by by_contra hij; exact h.2 i hij zp
      exact h
    · exact (axis hp hq zp zq o j h).elim
  have pv := pl hv.2 hw.2 z1 z2 vw
  have wv : dot (y w) (y v) = 0 := by rw [dot_comm]; exact vw
  have pw := pl hw.2 hv.2 z2 z1 wv
  have key := h3 i hia (y v) (mem_planeRays.2 ⟨v, pv, rfl⟩) (y w) (mem_planeRays.2 ⟨w, pw, rfl⟩) vw
  have nv : ¬S v := fun h => miss v hv.2 (Or.inr (Or.inr h))
  have nw : ¬S w := fun h => miss w hw.2 (Or.inr (Or.inr h))
  have key : F v ∨ F w := key
  by_cases fv : F v
  · by_cases fw : F w
    · rcases lt_or_gt_of_ne hvw with h | h
      · exact nv ⟨i, hia, pv, fv, w, pw, vw, fun _ => h⟩
      · exact nw ⟨i, hia, pw, fw, v, pv, wv, fun _ => h⟩
    · exact nv ⟨i, hia, pv, fv, w, pw, vw, fun h => absurd h fw⟩
  · exact nw ⟨i, hia, pw, key.resolve_left fv, v, pv, wv, fun h => absurd h fv⟩

end
end SevenApart30
