import FiveMoreRays.Search
import FiveMoreRays.Tables
import Mathlib.NumberTheory.Zsqrtd.ToReal

/-! # From exact coordinates in `ℤ[√q]` to the start of the search -/

open scoped InnerProductSpace
open TriangleRules BowTies ThreeOnAPlane

namespace FiveMoreRays.Machine

/-! ### The frame -/

/-- Exact data of a starting system with coordinates in `ℤ[√q]`. -/
structure Data where
  q : ℤ
  co : List (Fin 3 → ℤ√q)
  ax : Fin 3 → ℤ√q
  rt : ℕ

namespace Data
variable (d : Data)

def c (i : ℕ) : Fin 3 → ℤ√d.q := d.co.getD i 0
/-- The form. -/
def dt (v w : Fin 3 → ℤ√d.q) : ℤ√d.q := d.ax 0 * v 0 * w 0 + d.ax 1 * v 1 * w 1 + d.ax 2 * v 2 * w 2
/-- The table of right angles. -/
def adj (i j : ℕ) : Bool := decide (d.dt (d.c i) (d.c j) = 0)
/-- The common perpendicular. -/
def cross (v w : Fin 3 → ℤ√d.q) : Fin 3 → ℤ√d.q := ![d.ax 1 * v 1 * (d.ax 2 * w 2) - d.ax 2 * v 2 * (d.ax 1 * w 1),
      d.ax 2 * v 2 * (d.ax 0 * w 0) - d.ax 0 * v 0 * (d.ax 2 * w 2), d.ax 0 * v 0 * (d.ax 1 * w 1) - d.ax 1 * v 1 * (d.ax 0 * w 0)]
/-- The residue of `x`, as a whole number, is `a` modulo the prime. -/
def res (a : ℕ) (x : ℤ√d.q) : Bool := decide (((M61 : ℤ) ∣ (a : ℤ) - (x.re + x.im * d.rt)))

end Data

/-- The finite facts that connect the numbers of the program with the exact coordinates. -/
structure DataOK (S : Sy) (d : Data) : Prop where
  q0 : 0 ≤ d.q
  root : (M61 : ℤ) ∣ (d.rt : ℤ) * d.rt - d.q
  a : d.res S.a (d.ax 0) = true
  b : d.res S.b (d.ax 1) = true
  c : d.res S.c (d.ax 2) = true
  x : ∀ i < S.n, d.res (get S.X i) (d.ax 0 * d.c i 0) = true
  y : ∀ i < S.n, d.res (get S.Y i) (d.ax 1 * d.c i 1) = true
  z : ∀ i < S.n, d.res (get S.Z i) (d.ax 2 * d.c i 2) = true
  X26 : S.X = pack 128 26 (get S.X)
  Y26 : S.Y = pack 128 26 (get S.Y)
  Z26 : S.Z = pack 128 26 (get S.Z)

/-- The residue map. -/
noncomputable def rho {S : Sy} {d : Data} (h : DataOK S d) : ℤ√d.q →+* ZMod M61 :=
  Zsqrtd.lift ⟨(d.rt : ZMod M61), by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h.root
    push_cast at this
    exact sub_eq_zero.1 this⟩

lemma rho_eq {S : Sy} {d : Data} (h : DataOK S d) {a : ℕ} {x : ℤ√d.q} (hx : d.res a x = true) : (a : ZMod M61) = rho h x := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (of_decide_eq_true hx)
  push_cast at this
  rw [sub_eq_zero.1 this]
  simp [rho, Zsqrtd.lift]

/-- The vector with coordinates `u` for axes of the squared lengths `s`. -/
noncomputable def axes (s : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] E where
  toFun u := !₂[u 0 * √(s 0), u 1 * √(s 1), u 2 * √(s 2)]
  map_add' u v := by ext k; fin_cases k <;> simp [add_mul]
  map_smul' c u := by ext k; fin_cases k <;> simp [mul_assoc]

lemma axes_inner {s : Fin 3 → ℝ} (hs : ∀ k, 0 < s k) (u v : Fin 3 → ℝ) : ⟪axes s u, axes s v⟫_ℝ = ∑ k, s k * u k * v k := by
  have e : ⟪axes s u, axes s v⟫_ℝ = (√(s 0) * √(s 0)) * u 0 * v 0 + (√(s 1) * √(s 1)) * u 1 * v 1 + (√(s 2) * √(s 2)) * u 2 * v 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [axes, dotProduct, Fin.sum_univ_three]; ring
  rw [e, Real.mul_self_sqrt (hs 0).le, Real.mul_self_sqrt (hs 1).le, Real.mul_self_sqrt (hs 2).le, Fin.sum_univ_three]

lemma axes_surj {s : Fin 3 → ℝ} (hs : ∀ k, 0 < s k) : Function.Surjective (axes s) := by
  intro v
  refine ⟨fun k => v k / √(s k), ?_⟩
  have : ∀ k, √(s k) ≠ 0 := fun k => (Real.sqrt_pos.2 (hs k)).ne'
  ext k; fin_cases k <;> simp [axes, this]

/-- The frame of a copy of the vectors `X`. -/
noncomputable def geo {S : Sy} {d : Data} (h : DataOK S d) (hn : S.n ≤ 26) {Y : Type} {y : Y → E} (hy : IsRays y) {l : ℕ → Y} {X : ℕ → E}
    (hq : ∀ n : ℤ, d.q ≠ n * n) (hax : ∀ k, 0 < Zsqrtd.toReal h.q0 (d.ax k))
    (hX : ∀ i < S.n, ∃ c : ℝ, c ≠ 0 ∧ X i = c • axes (fun k => Zsqrtd.toReal h.q0 (d.ax k)) fun k => Zsqrtd.toReal h.q0 (d.c i k))
    (hl : HasCopy y S.n X l) : Geo S y l where
  R := ℤ√d.q
  inst := inferInstance
  φ := Zsqrtd.toReal h.q0
  ρ := rho h
  D := d.ax
  A := (Classical.choose hl.2).toLinearEquiv.toLinearMap ∘ₗ axes fun k => Zsqrtd.toReal h.q0 (d.ax k)
  hy := hy
  inj := Zsqrtd.toReal_injective h.q0 hq
  D0 k hk := by have := hax k; rw [hk, map_zero] at this; exact lt_irrefl _ this
  surj := (Classical.choose hl.2).surjective.comp (axes_surj hax)
  inner u v := by
    change ⟪(Classical.choose hl.2) _, (Classical.choose hl.2) _⟫_ℝ = _
    rw [LinearIsometryEquiv.inner_map_map]; exact axes_inner hax u v
  Sa := rho_eq h h.a
  Sb := rho_eq h h.b
  Sc := rho_eq h h.c
  co := d.c
  rep i hi := by
    obtain ⟨r, hr, e⟩ := Classical.choose_spec hl.2 i hi
    obtain ⟨c, hc, e'⟩ := hX i hi
    refine ⟨r * c, mul_ne_zero hr hc, ?_⟩
    rw [e, e', map_smul, smul_smul]; rfl
  cX i hi := rho_eq h (h.x i hi)
  cY i hi := rho_eq h (h.y i hi)
  cZ i hi := rho_eq h (h.z i hi)
  X26 := h.X26
  Y26 := h.Y26
  Z26 := h.Z26
  n26 := hn

/-! ### The start -/

/-- The finite facts about the start of the search. -/
structure StartOK (S : Sy) (d : Data) (T : St) (op fp : List (ℕ × ℕ)) (sm : List (ℕ × ℕ × ℕ × ℕ)) : Prop where
  k : T.k = S.n
  ps : T.ps = []
  qs : T.qs = []
  tr : ∀ t, t < 32 * S.n → T.tr.testBit t = true → t % 32 < S.n ∧ d.adj (t / 32) (t % 32) = true
  trlt : T.tr < 2 ^ (32 * S.n)
  g : T.g < 2 ^ S.nc
  opn : ∀ i < S.n, ∀ j < i, d.adj i j = true → (∃ k < S.n, d.adj i k = true ∧ d.adj j k = true) ∨ (j, i) ∈ op
  fst : ∀ i < S.n, ∀ j < i, (∃ k < S.n, d.adj i k = true ∧ d.adj j k = true) ∨ (j, i) ∈ fp ∨
    ∃ s ∈ sm, s.1 = j ∧ s.2.1 = i ∧ s.2.2 ∈ fp ∧ d.dt (d.cross (d.c j) (d.c i)) (d.c s.2.2.1) = 0 ∧
      d.dt (d.cross (d.c j) (d.c i)) (d.c s.2.2.2) = 0
  fplt : ∀ e ∈ fp, e.1 < e.2 ∧ e.2 < S.n

variable {S : Sy} {d : Data} {T0 : St} {op fp : List (ℕ × ℕ)} {sm : List (ℕ × ℕ × ℕ × ℕ)}

/-- **Every ray can be 0 with at most five more rays**, if the finite checks succeed. -/
theorem stays_of_checks (h : DataOK S d) (hs : SyOK S d.adj) (h0 : StartOK S d T0 op fp sm) (hq : ∀ n : ℤ, d.q ≠ n * n)
    (hax : ∀ k, 0 < Zsqrtd.toReal h.q0 (d.ax k)) {X : ℕ → E}
    (hX : ∀ i < S.n, ∃ c : ℝ, c ≠ 0 ∧ X i = c • axes (fun k => Zsqrtd.toReal h.q0 (d.ax k)) fun k => Zsqrtd.toReal h.q0 (d.c i k))
    (h2 : ∀ (Y : Type) (y : Y → E) (l : ℕ → Y), IsRays y → HasCopy y S.n X l →
      (∀ i < S.n, ∀ j < S.n, Orth y (l i) (l j) ↔ d.adj i j = true) → TwoPairs y (TS l S.n))
    (hf : search S (op.map fun e => en S [] e.1 e.2) 3 T0 (fp.map fun e => en S [] e.1 e.2) = true) : StaysFree 5 S.n X := by
  intro Y _ y l hy hl hcard u
  have hn : S.n ≤ 26 := hs.n21.trans (by norm_num)
  let H := geo h hn hy hq hax hX hl
  have ha : ∀ i < S.n, ∀ j < S.n, Orth y (l i) (l j) ↔ d.adj i j = true := by
    intro i hi j hj
    rw [Geo.orth_iff (H.rep i hi) (H.rep j hj), Data.adj, decide_eq_true_eq]; rfl
  have linj : ∀ i < S.n, ∀ j < S.n, l i = l j → i = j := fun i hi j hj e => hl.1 hi hj e
  have hb : ∀ i < S.n, l i = l i := fun _ _ => rfl
  have ps0 : PsOK S H l 0 [] := rfl
  have E : ∀ {i j : ℕ} {r : Y}, i < S.n → j < S.n → i ≠ j → Orth y r (l i) → Orth y r (l j) → EnOK H l S.n (en S [] i j) r :=
    fun hi hj hij o1 o2 => en_spec (m := 0) hb ps0 hi hj (fun e => hij (linj _ hi _ hj e)) o1 o2
  have common : ∀ {i j : ℕ} {r : Y}, i < S.n → j < S.n → i ≠ j → (∀ i < S.n, l i ≠ r) → Orth y r (l i) → Orth y r (l j) →
      ¬∃ k < S.n, d.adj i k = true ∧ d.adj j k = true := by
    rintro i j r hi hj hij hr o1 o2 ⟨k, hk, k1, k2⟩
    exact hr k hk (FiveMoreRays.perp_eq hy (fun e => hij (linj _ hi _ hj e)) (osy ((ha i hi k hk).2 k1)) (osy ((ha j hj k hk).2 k2)) o1 o2)
  have I : Inv H l T0 0 := by
    refine ⟨h0.k, by norm_num, hb, linj, by rw [h0.ps]; exact ps0, fun i hi hi' => by omega, ?_, fun i hi _ _ _ _ hi' => by omega, ?_⟩
    · intro i j hj ht
      have hlt : 32 * i + j < 32 * S.n := by
        by_contra hh
        rw [Nat.testBit_lt_two_pow (h0.trlt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at ht
        exact absurd ht (by simp)
      obtain ⟨t1, t2⟩ := h0.tr _ hlt ht
      rw [show (32 * i + j) % 32 = j by omega] at t1 t2
      rw [show (32 * i + j) / 32 = i by omega] at t2
      exact ⟨by omega, by omega, (ha i (by omega) j t1).2 t2⟩
    · intro w hw
      have hlt : w < S.nc := by
        by_contra hh
        rw [Nat.testBit_lt_two_pow (h0.g.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hw
        exact absurd hw (by simp)
      refine ⟨by omega, ?_, ?_⟩
      · intro i hi j hj v1 v2 o
        rw [vl_S hi, Nat.mod_eq_of_lt hlt] at v1
        rw [vl_S hj, Nat.mod_eq_of_lt hlt] at v2
        have := hs.ind w hlt i hi j hj ((ha i hi j hj).1 o)
        rw [v1, v2] at this; exact absurd this (by decide)
      · intro i hi j hj t ht o1 o2 o3
        rw [vl_S hi, vl_S hj, vl_S ht, Nat.mod_eq_of_lt hlt]
        have := hs.met i hi j hj ((ha i hi j hj).1 o1) t ht ((ha i hi t ht).1 o2) ((ha j hj t ht).1 o3) w hlt
        rwa [Bool.or_eq_true, Bool.or_eq_true, or_assoc] at this
  have hc : Comp H l S.n (app T0.qs (op.map fun e => en S [] e.1 e.2)) := by
    rw [h0.qs]
    have key : ∀ r, (∀ i < S.n, l i ≠ r) → ∀ a < S.n, ∀ b < a, Orth y r (l a) → Orth y r (l b) → Orth y (l a) (l b) →
        ∃ e ∈ op.map fun e => en S [] e.1 e.2, EnOK H l S.n e r := by
      intro r hr a haa b hba o1 o2 o3
      rcases h0.opn a haa b hba ((ha a haa b (by omega)).1 o3) with hh | hh
      · exact absurd hh (common haa (by omega) (by omega) hr o1 o2)
      · exact ⟨_, List.mem_map.2 ⟨_, hh, rfl⟩, E (by omega) haa (by omega) o2 o1⟩
    intro r hr a haa b hbb o1 o2 o3
    rcases lt_trichotomy a b with hh | hh | hh
    · exact key r hr b hbb a hh o2 o1 (osy o3)
    · subst hh; exact absurd rfl (one' hy o3)
    · exact key r hr a haa b hh o1 o2 o3
  have hN : Covers H l S.n Set.univ (fp.map fun e => en S [] e.1 e.2) := by
    have key : ∀ r, (∀ i < S.n, l i ≠ r) → ∀ a < S.n, ∀ b < a, Orth y r (l a) → Orth y r (l b) →
        ∃ e ∈ fp.map fun e => en S [] e.1 e.2, EnOK H l S.n e r := by
      intro r hr a haa b hba o1 o2
      rcases h0.fst a haa b hba with hh | hh | ⟨⟨s1, s2, s3⟩, -, h1, h2, h3, h4, h5⟩
      · exact absurd hh (common haa (by omega) (by omega) hr o1 o2)
      · exact ⟨_, List.mem_map.2 ⟨_, hh, rfl⟩, E (by omega) haa (by omega) o2 o1⟩
      · simp only at h1 h2 h3 h4 h5
        subst h1 h2
        obtain ⟨t1, t2⟩ := h0.fplt _ h3
        have t3 : s3.1 < S.n := by omega
        have hr' := Geo.rep_cross (H.rep s1 (by omega)) (H.rep s2 haa) (fun e => by have := linj _ (by omega) _ haa e; omega) o2 o1
        have p1 : Orth y r (l s3.1) := (Geo.orth_iff hr' (H.rep s3.1 t3)).2 h4
        have p2 : Orth y r (l s3.2) := (Geo.orth_iff hr' (H.rep s3.2 t2)).2 h5
        exact ⟨_, List.mem_map.2 ⟨_, h3, rfl⟩, E t3 t2 (by omega) p1 p2⟩
    rintro r ⟨-, hr⟩ ⟨_, ⟨a, haa, rfl⟩, _, ⟨b, hbb, rfl⟩, ab, o1, o2⟩
    have hr' : ∀ i < S.n, l i ≠ r := fun i hi e => hr ⟨i, hi, e⟩
    rcases lt_trichotomy a b with hh | hh | hh
    · exact key r hr' b hbb a hh o2 o1
    · subst hh; exact absurd rfl ab
    · exact key r hr' a haa b hh o1 o2
  have hn5 : ((Set.univ : Set Y) \ TS l S.n).ncard ≤ 5 := by
    have e : TS l S.n = l '' Set.Iio S.n := by ext x; exact ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, e⟩, fun ⟨i, hi, e⟩ => ⟨i, hi, e⟩⟩
    have c1 : (TS l S.n).ncard = S.n := by rw [e, Set.InjOn.ncard_image hl.1, Set.ncard_eq_toFinset_card']; simp
    rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), c1, Set.ncard_univ, Nat.card_eq_fintype_card]; omega
  exact free_of_search hs ha (h2 Y y l hy hl ha) I hc hN hf hn5 u (Set.mem_univ _)

end FiveMoreRays.Machine
