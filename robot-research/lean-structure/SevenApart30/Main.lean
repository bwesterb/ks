import SevenApart30.Star
import SevenApart30.Counts

/-!
# Eleven bases on at least 29 rays: every base has a private ray (math-model 056f and 056g)

Hypotheses that are not proved in Lean: the two searches `StarSearch30`, `StarSearch29`.  057-type hypotheses (024d, 027c, 036)
are theorems of the libraries `FiveUntouched`, `NineRequired`, `TenRequired`.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual
open TwelveInterior hiding pos

namespace SevenApart30

/-! ### The three cases of 056g, section 1 -/

section Cases
variable {c : Fin 7 → Fin 3 → Vec} {N : Fin 3 → Finset Vec}

/-- The sign of a side base is determined by its plane ray. -/
lemma side_sign {t : Fin 3 → Vec} {i j k : Fin 3} {b : Bool} (h : HasKind t (.inr (i, b))) (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k)
    {l : Fin 3} (hl : Pl i (t l)) : (b = true → t l j * t l k < 0) ∧ (b = false → 0 < t l j * t l k) := by
  obtain ⟨q, hq⟩ : ∃ q, pos q i = b := by clear h hj hk hjk hl; revert i b; decide
  obtain ⟨m, h1⟩ := h.2.2 q hq
  have hm : l ≠ m := by rintro rfl; exact h1.ne i hl.1
  have o := h.1 _ _ hm
  have s := oct_sign h1 hj hk hjk
  rw [hq] at s
  have d : t l j * t m j + t l k * t m k = 0 := by
    obtain ⟨j', k', a1, a2, a3, a4, hd⟩ := three i
    have o : dot (t l) (t m) = 0 := o
    rw [hd, hl.1, zero_mul, zero_add] at o
    rcases a4 j with rfl | rfl | rfl <;> rcases a4 k with rfl | rfl | rfl <;> first
      | exact absurd rfl hj
      | exact absurd rfl hk
      | exact absurd rfl hjk
      | exact o
      | (rw [add_comm]; exact o)
  have kk : 0 < t m k * t m k := mul_self_pos.2 (h1.ne k)
  have jj : 0 < t l j * t l j := mul_self_pos.2 (hl.2 j hj)
  have key : (t l j * t l k) * (t m k * t m k) = -((t l j * t l j) * (t m j * t m k)) := by linear_combination t l j * t m k * d
  constructor
  · intro hb
    have := mul_pos jj (s.1 hb)
    by_contra hn
    have := mul_nonneg (not_lt.1 hn) kk.le
    linarith
  · intro hb
    have := mul_neg_of_pos_of_neg jj (s.2 hb)
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) kk.le
    linarith

/-- **The three cases for the extra shared ray `u`** (056g, section 1).
Interior: `u` is an interior ray of exactly two of the seven bases, and these are not side bases with the same label.
Two sides: `u` is the plane ray of two side bases with the same word; this is possible only in form 3 (`n = 2`), for the two words `23`.
Wing: `u` is the plane ray of a side base with label `i` and has a perpendicular partner in the plane `i`. -/
theorem three_cases {n : Fin 7} (hw : ∀ a, HasKind (c a) (kind (forms n a))) (S : Star c N) {u : Vec} (hu : Twice c N u) :
    (Interior u ∧ ∃ k l, k ≠ l ∧ (∃ j, c k j = u) ∧ (∃ j, c l j = u) ∧ (∀ m, (∃ j, c m j = u) → m = k ∨ m = l) ∧
      ∀ i b b', kind (forms n k) = .inr (i, b) → kind (forms n l) ≠ .inr (i, b')) ∨
    (n = 2 ∧ Pl 0 u ∧ (∃ j, c 3 j = u) ∧ ∃ j, c 6 j = u) ∨
    ∃ i k b, Pl i u ∧ kind (forms n k) = .inr (i, b) ∧ (∃ j, c k j = u) ∧ ∃ h ∈ N i, dot u h = 0 := by
  rcases hu with ⟨k, l, hkl, ⟨j, hj⟩, j', hj'⟩ | ⟨⟨k, j, hj⟩, i, hi, h, hh, o⟩
  · -- the ray is interior or a plane ray
    have pi : Interior u ∨ ∃ i, Pl i u := by
      have := hw k
      rcases hk : kind (forms n k) with m | ⟨i, b⟩
      · rw [hk] at this; exact Or.inl (hj ▸ interior_of_kind this j)
      · rw [hk] at this
        rcases rays_of_side this j with a | ⟨q, -, a⟩
        exacts [Or.inr ⟨i, hj ▸ a⟩, Or.inl (hj ▸ interior_of_oct a)]
    rcases pi with hI | ⟨i, hi⟩
    · left
      refine ⟨hI, k, l, hkl, ⟨j, hj⟩, ⟨j', hj'⟩, fun m ⟨j'', hm⟩ => ?_, fun i b b' h1 h2 => ?_⟩
      · by_contra hc
        push Not at hc
        exact S.not_thrice k l m j j' j'' hkl hc.1.symm hc.2.symm (hj.trans hj'.symm) (hj.trans hm.symm)
      · have a1 := hw k; rw [h1] at a1
        have a2 := hw l; rw [h2] at a2
        obtain ⟨r, hr⟩ := plane_of_kind a1
        obtain ⟨r', hr'⟩ := plane_of_kind a2
        have rj : r ≠ j := by rintro rfl; exact hI i (hj ▸ hr.1)
        have rj' : r' ≠ j' := by rintro rfl; exact hI i (hj' ▸ hr'.1)
        have o1 := a1.1 _ _ rj; have o2 := a2.1 _ _ rj'
        rw [hj, dot_comm] at o1; rw [hj', dot_comm] at o2
        obtain ⟨p, q, hp, hq, -, hl, hd⟩ := three i
        rw [hd] at o1 o2
        have r1 := hr.2 p hp
        have up := hI p; have uq := hI q
        have e1 : c l r' = (c l r' p / c k r p) • c k r := by
          ext s
          rcases hl s with rfl | rfl | rfl
          · simp [hr.1, hr'.1]
          · simp [r1]
          · simp only [Pi.smul_apply, smul_eq_mul]
            rw [hr.1] at o1; rw [hr'.1] at o2
            field_simp
            exact mul_left_cancel₀ uq (by linear_combination c k r p * o2 - c l r' p * o1)
        have e2 := S.planes.rays k r l r' _ e1
        have tw : Twice c N (c k r) := Or.inl ⟨k, l, hkl, ⟨r, rfl⟩, r', e2⟩
        have := S.once _ _ tw (Or.inl ⟨k, l, hkl, ⟨j, hj⟩, j', hj'⟩)
        exact hI i (this ▸ hr.1)
    · right; left
      obtain ⟨b, hb⟩ := kind_of_plane (hw k) (j := j) (hj ▸ hi)
      obtain ⟨b', hb'⟩ := kind_of_plane (hw l) (j := j') (hj' ▸ hi)
      have bb : b = b' := by
        obtain ⟨p, q, hp, hq, hpq, -, -⟩ := three i
        have a1 := hw k; rw [hb] at a1
        have a2 := hw l; rw [hb'] at a2
        have s1 := side_sign a1 hp hq hpq (l := j) (hj ▸ hi)
        have s2 := side_sign a2 hp hq hpq (l := j') (hj' ▸ hi)
        rw [hj] at s1; rw [hj'] at s2
        cases b <;> cases b' <;> first
          | rfl
          | (exfalso; have := s1.1 rfl; have := s2.2 rfl; linarith)
          | (exfalso; have := s1.2 rfl; have := s2.1 rfl; linarith)
      subst bb
      have key : ∀ (n k l : Fin 7) (i : Fin 3) (b : Bool), k ≠ l → kind (forms n k) = .inr (i, b) → kind (forms n l) = .inr (i, b) →
          n = 2 ∧ i = 0 ∧ (k = 3 ∧ l = 6 ∨ k = 6 ∧ l = 3) := by decide +kernel
      obtain ⟨h1, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := key n k l i b hkl hb hb'
      exacts [⟨h1, hi, ⟨j, hj⟩, j', hj'⟩, ⟨h1, hi, ⟨j', hj'⟩, j, hj⟩]
  · right; right
    have pu := S.planes.plane i u hi
    obtain ⟨b, hb⟩ := kind_of_plane (hw k) (j := j) (hj ▸ pu)
    exact ⟨i, k, b, pu, hb, ⟨j, hj⟩, h, hh, o⟩

end Cases

/-! ### Every base has a private ray -/

section Private
variable {V : Type} [Fintype V] {x : V → E}

/-- **056f and 056g**: eleven bases, all counted, that cover at least 29 rays, without a colouring: every base has a ray that is in
no other base. -/
theorem private_ray (S₁ : StarSearch30) (S₂ : StarSearch29) (h : Eleven x) {t : Finset V} (ht : t ∈ allBases x) :
    ∃ v ∈ t, times (allBases x) v = 1 := by
  by_contra hno
  push Not at hno
  have two : ∀ v ∈ t, times (allBases x) v = 2 := fun v hv => by
    have := hno v hv; have := h.one_le v; have := h.le_two v; omega
  obtain ⟨p, hp, hm, hall, he, hl, -⟩ := EssentialBases.as_frame h.rays h.real ht
  have C : Centre x t (unit fun i => x (p i)) p := ⟨ht, he, hp, hm, hall, hl, fun i => two _ (hm i)⟩
  have sc := h.shared_card
  have sub : t ⊆ Finset.univ.filter fun v => times (allBases x) v = 2 := fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, two v hv⟩
  have c3 := (h.real t ht).1
  have h30 : Fintype.card V ≤ 30 := by have := Finset.card_le_card sub; omega
  obtain ⟨e, p, b, n, C, B, hw⟩ := C.form h h30
  have St := C.star h B
  have h29 := h.size
  rcases (by omega : Fintype.card V = 30 ∨ Fintype.card V = 29) with hc | hc
  · obtain ⟨u, hu⟩ := S₁ n _ _ hw St
    obtain ⟨v, -, vt, hv⟩ := C.of_twice h B hu
    have := Finset.card_le_card (Finset.insert_subset_iff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩, sub⟩)
    rw [Finset.card_insert_of_notMem vt] at this; omega
  · obtain ⟨v, hv, vt⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := t) (t := Finset.univ.filter fun v => times (allBases x) v = 2) (by omega)
    exact S₂ n _ _ hw St ⟨_, C.twice_of h B vt (Finset.mem_filter.1 hv).2⟩

/-- **After the deletion of any base at least eight bases are left.** -/
theorem eight_left (S₁ : StarSearch30) (S₂ : StarSearch29) (h : Eleven x) {t : Finset V} (ht : t ∈ allBases x) :
    8 ≤ (EssentialBases.away (allBases x) t).card := by
  obtain ⟨v, hv, h1⟩ := private_ray S₁ S₂ h ht
  obtain ⟨p, hp, hm, hall, he, hl, hr⟩ := EssentialBases.as_frame h.rays h.real ht
  have rc := residual_card h.real h.rays he
  have mt : ∀ i, SixResidual.mult x (allBases x) (unit (fun i => x (p i)) i) = times (allBases x) (p i) := fun i => by
    rw [unit_mult (p := fun i => x (p i)) fun i => h.rays.ne_zero _, mult_eq h.rays]
  rw [if_pos ⟨t, ht, fun i => ⟨p i, hm i, hl i⟩⟩, Fin.sum_univ_three, mt, mt, mt, h.eleven] at rc
  rw [hr]
  have a0 := h.le_two (p 0); have a1 := h.le_two (p 1); have a2 := h.le_two (p 2)
  obtain ⟨i, rfl⟩ := hall v hv
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h1 <;> omega

/-! ### The graph of the shared rays -/

/-- The graph on the shared rays: two of them are joined if they are together in a base. -/
def sharedGraph (x : V → E) : SimpleGraph {v : V // times (allBases x) v = 2} where
  Adj v w := v ≠ w ∧ ∃ t ∈ allBases x, v.1 ∈ t ∧ w.1 ∈ t
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma shared_orth (h : Eleven x) {v w : {v : V // times (allBases x) v = 2}} (hvw : (sharedGraph x).Adj v w) : ⟪x v, x w⟫_ℝ = 0 := by
  obtain ⟨h1, t, ht, hv, hw⟩ := hvw
  exact (h.real t ht).2.2 _ hv _ hw fun e => h1 (Subtype.ext e)

/-- **The graph of the shared rays is a disjoint union of paths**: at most four vertices, every vertex has at most two
neighbours, no cycle. -/
theorem shared_paths (S₁ : StarSearch30) (S₂ : StarSearch29) (h : Eleven x) :
    Fintype.card {v : V // times (allBases x) v = 2} + Fintype.card V = 33 ∧
    (∀ v, ((sharedGraph x).neighborFinset v).card ≤ 2) ∧ (sharedGraph x).IsAcyclic := by
  have c4 : Fintype.card {v : V // times (allBases x) v = 2} + Fintype.card V = 33 := by
    rw [Fintype.card_subtype]; exact h.shared_card
  refine ⟨c4, fun v => ?_, fun v c hc => ?_⟩
  · -- every base through `v` has at most one other shared ray
    let F : Finset V → Finset {v : V // times (allBases x) v = 2} := fun t => Finset.univ.filter fun w => w ≠ v ∧ w.1 ∈ t
    have F1 : ∀ t ∈ (allBases x).filter fun t => v.1 ∈ t, (F t).card ≤ 1 := fun t ht => by
      obtain ⟨ht, hv⟩ := Finset.mem_filter.1 ht
      obtain ⟨u, hu, hu1⟩ := private_ray S₁ S₂ h ht
      have : ((F t).map (Function.Embedding.subtype _)) ⊆ (t.erase v.1).erase u := fun w' hw' => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hw'
        obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hw
        refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_erase.2 ⟨fun e => h1 (Subtype.ext e), h2⟩⟩
        have := w.2; change w.1 = u at e; rw [e, hu1] at this; omega
      have := Finset.card_le_card this
      have uv : u ≠ v.1 := by rintro rfl; have := v.2; omega
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨uv, hu⟩), Finset.card_erase_of_mem hv, (h.real t ht).1] at this
      omega
    have sub : (sharedGraph x).neighborFinset v ⊆ ((allBases x).filter fun t => v.1 ∈ t).biUnion F := fun w hw => by
      obtain ⟨h1, t, ht, hv, hw⟩ := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
      exact Finset.mem_biUnion.2 ⟨t, Finset.mem_filter.2 ⟨ht, hv⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.symm, hw⟩⟩
    refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 1 F1).trans ?_))
    rw [smul_eq_mul, mul_one]; exact le_of_eq v.2
  · have l3 := hc.three_le_length
    have l4 : c.length ≤ 4 := by
      have := hc.support_nodup.length_le_card
      rw [List.length_tail, SimpleGraph.Walk.length_support] at this
      have := h.size; omega
    have ne : ∀ {v w : V}, ⟪x v, x w⟫_ℝ = 0 → v ≠ w := fun o e' => by subst e'; exact h.rays.ne_zero _ (inner_self_eq_zero.1 o)
    have tri : ∀ a b d, (sharedGraph x).Adj a b → (sharedGraph x).Adj b d → (sharedGraph x).Adj d a → False := by
      intro a b d h1 h2 h3
      have o1 := shared_orth h h1; have o2 := shared_orth h h2; have o3 := shared_orth h h3
      rw [real_inner_comm] at o3
      obtain ⟨u, hu, hu1⟩ := private_ray S₁ S₂ h (Centre.mem_all (ne o1) (ne o3) (ne o2) o1 o3 o2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      have := a.2; have := b.2; have := d.2
      rcases hu with rfl | rfl | rfl <;> omega
    have quad : ∀ a b d f, (sharedGraph x).Adj a b → (sharedGraph x).Adj b d → (sharedGraph x).Adj d f → (sharedGraph x).Adj f a →
        a ≠ d → b ≠ f → False := by
      intro a b d f h1 h2 h3 h4 ad bf
      have o1 := shared_orth h h1; have o2 := shared_orth h h2; have o3 := shared_orth h h3; have o4 := shared_orth h h4
      obtain ⟨-, t, ht, ha, hb⟩ := h1
      obtain ⟨p, hp, hm, hall, he, hl, -⟩ := EssentialBases.as_frame h.rays h.real ht
      obtain ⟨i, hi⟩ := hall _ ha
      obtain ⟨j, hj⟩ := hall _ hb
      have hij : i ≠ j := by rintro rfl; exact ne o1 (hi.trans hj.symm)
      have ax := fun i => ax_of_onLine he (h.rays.ne_zero _) (hl i)
      -- `d` is orthogonal to `b`, `f` to `a`
      have z1 := (ax j).zero ((orth_iff he).1 (hj ▸ o2))
      have z2 := (ax i).zero ((orth_iff he).1 (hi ▸ (by rw [real_inner_comm]; exact o4 : ⟪x a.1, x f.1⟫_ℝ = 0)))
      have o3 := (orth_iff he).1 o3
      obtain ⟨k, h1, h2, hd⟩ : ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ u v : Vec, dot u v = u i * v i + u j * v j + u k * v k := by
        obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := three i
        rcases h4 j with rfl | rfl | rfl
        · exact absurd rfl hij
        · exact ⟨q, h2, h3.symm, h5⟩
        · exact ⟨p, h1, h3, fun u v => by rw [h5]; ring⟩
      rw [hd, z1, z2, mul_zero, zero_mul, zero_add, zero_add] at o3
      have third : ∀ l, l = i ∨ l = j ∨ l = k := by clear * - hij h1 h2; revert i j k; decide
      have on : ∀ (v : V) (i₀ : Fin 3), (∀ l, l ≠ i₀ → at_ x (unit fun i => x (p i)) v l = 0) → v = p i₀ := fun v i₀ hv =>
        onLine_unique h.rays (onLine_of_ax he ⟨fun h0 => coords_ne he (h.rays.ne_zero v) (_root_.funext fun l => by
          by_cases hl : l = i₀
          · subst hl; exact h0
          · exact hv l hl), hv⟩) (hl i₀)
      rcases mul_eq_zero.1 o3 with z | z
      · refine ad (Subtype.ext (hi.trans (on d i fun l hl => ?_).symm))
        rcases third l with rfl | rfl | rfl
        exacts [absurd rfl hl, z1, z]
      · refine bf (Subtype.ext (hj.trans (on f j fun l hl => ?_).symm))
        rcases third l with rfl | rfl | rfl
        exacts [z2, absurd rfl hl, z]
    match c, hc, l3, l4 with
    | .cons h1 (.cons h2 (.cons h3 .nil)), _, _, _ => exact tri _ _ _ h1 h2 h3
    | .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))), hc, _, _ =>
      have nd := hc.support_nodup
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or] at nd
      exact quad _ _ _ _ h1 h2 h3 h4 (fun e => nd.2.1.2 e.symm) nd.1.2.1

end Private
end SevenApart30
