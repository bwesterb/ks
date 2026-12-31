import LinearRelations.Flex
import LinearRelations.Twelve
import SevenApart.Four
import SevenApart.Forced
import SevenApart.Residual

/-! # Known rays that meet every base: the pairs outside (049h, section 3) -/

open scoped InnerProductSpace
open TriangleRules SevenApart OneCut

namespace LinearRelations

variable {V : Type} {x : V → E} {S : Set V}

theorem cut_rays (h : IsKS x) : Cutting.IsRays x := ⟨h.ne_zero, h.not_parallel⟩

/-- `C` is a nonempty union of components of the graph on the rays outside `S`. -/
structure Piece (x : V → E) (S C : Set V) : Prop where
  sub : ∀ v ∈ C, v ∉ S
  nonempty : C.Nonempty
  closed : ∀ v ∈ C, ∀ w ∉ S, (orthGraph x).Adj v w → w ∈ C

theorem piece_component {v : V} (hv : v ∉ S) : Piece x S (component x S v) :=
  ⟨fun _ h => component_sub h, ⟨v, component_self hv⟩, fun _ hp q hq h => by
    by_contra hn; exact hq (component_out hp hn h)⟩

/-- `m v` is the mate of `v` in its only base, `h v` the third ray of this base (the *normal*, in `S`). -/
structure Pairing (x : V → E) (S : Set V) (m h : V → V) : Prop where
  vm : ∀ v ∉ S, (orthGraph x).Adj v (m v)
  vh : ∀ v ∉ S, (orthGraph x).Adj v (h v)
  mh : ∀ v ∉ S, (orthGraph x).Adj (m v) (h v)
  mS : ∀ v ∉ S, m v ∉ S
  hS : ∀ v ∉ S, h v ∈ S
  normal : ∀ v ∉ S, ∀ s ∈ S, (orthGraph x).Adj v s → s = h v
  mate : ∀ v ∉ S, ∀ p s, s ∈ S → (orthGraph x).Adj v p → (orthGraph x).Adj v s → (orthGraph x).Adj p s → p = m v

variable {m h : V → V} {C : Set V}

namespace Pairing

variable (P : Pairing x S m h)
include P

theorem mm {v : V} (hv : v ∉ S) : m (m v) = v :=
  (P.mate (m v) (P.mS v hv) v (h v) (P.hS v hv) (P.vm v hv).symm (P.mh v hv) (P.vh v hv)).symm

theorem hm {v : V} (hv : v ∉ S) : h (m v) = h v :=
  (P.normal (m v) (P.mS v hv) (h v) (P.hS v hv) (P.mh v hv)).symm

open Classical in
/-- The base of `v`. -/
noncomputable def base (_ : Pairing x S m h) (v : V) : Finset V := {v, m v, h v}

open Classical in
theorem base_clique {v : V} (hv : v ∉ S) : (orthGraph x).IsNClique 3 (P.base v) :=
  SimpleGraph.is3Clique_iff.2 ⟨v, m v, h v, P.vm v hv, P.vh v hv, P.mh v hv, rfl⟩

theorem mem_base {v w : V} : w ∈ P.base v ↔ w = v ∨ w = m v ∨ w = h v := by simp [base]

theorem base_m {v : V} (hv : v ∉ S) : P.base (m v) = P.base v := by
  ext w; rw [mem_base, mem_base, P.mm hv, P.hm hv]; tauto

/-- Rays outside `S` with the same base: the same ray or mates. -/
theorem base_eq {v w : V} (hv : v ∉ S) (hw : w ∉ S) (e : P.base w = P.base v) : w = v ∨ w = m v := by
  have : w ∈ P.base v := e ▸ P.mem_base.2 (Or.inl rfl)
  rcases P.mem_base.1 this with h | h | h
  exacts [Or.inl h, Or.inr h, absurd (h ▸ P.hS v hv) hw]

/-- Every base through a ray outside `S` is the base of that ray. -/
theorem base_of {v p q : V} (hM : MeetsBases x S) (hv : v ∉ S) (h1 : (orthGraph x).Adj v p) (h2 : (orthGraph x).Adj v q)
    (h3 : (orthGraph x).Adj p q) : (p = m v ∧ q = h v) ∨ (q = m v ∧ p = h v) := by
  rcases hM v p q h1 h2 h3 with h' | h' | h'
  · exact absurd h' hv
  · exact Or.inr ⟨P.mate v hv q p h' h2 h1 h3.symm, P.normal v hv p h' h1⟩
  · exact Or.inl ⟨P.mate v hv p q h' h1 h2 h3, P.normal v hv q h' h2⟩

end Pairing

variable [Fintype V]

theorem exists_pairing (hx : RayCritical x) (hM : MeetsBases x S) (hO : OneInside x S) : ∃ m h, Pairing x S m h := by
  have hc : Critical (orthGraph x) := ⟨hx.ks.uncol, hx.needed⟩
  have ex : ∀ v, ∃ p s, v ∉ S → (orthGraph x).Adj v p ∧ (orthGraph x).Adj v s ∧ (orthGraph x).Adj p s ∧ p ∉ S ∧ s ∈ S := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨v, v, fun h => absurd hv h⟩
    obtain ⟨p, q, h1, h2, h3⟩ := hc.in_triangle v
    have two : p ∈ S → q ∉ S := fun hp hq => h3.ne (hO v hv p hp q hq h1 h2)
    rcases hM v p q h1 h2 h3 with h | h | h
    · exact absurd h hv
    · exact ⟨q, p, fun _ => ⟨h2, h1, h3.symm, two h, h⟩⟩
    · exact ⟨p, q, fun _ => ⟨h1, h2, h3, fun h' => two h' h, h⟩⟩
  choose m h H using ex
  refine ⟨m, h, fun v hv => (H v hv).1, fun v hv => (H v hv).2.1, fun v hv => (H v hv).2.2.1, fun v hv => (H v hv).2.2.2.1,
    fun v hv => (H v hv).2.2.2.2, fun v hv s hs a => hO v hv s hs _ (H v hv).2.2.2.2 a (H v hv).2.1, fun v hv p s hs h1 h2 h3 => ?_⟩
  obtain ⟨g1, g2, g3, -, g5⟩ := H v hv
  have e := hO v hv s hs _ g5 h2 g2
  subst e
  by_contra hne
  exact noSquare (cut_rays hx.ks) p v (m v) (h v) hne g2.ne h1.symm g1 g3 h3.symm

/-- `c` is a colouring of the rays outside `C`. -/
structure Rest (x : V → E) (C c : Set V) : Prop where
  sub : ∀ v ∈ c, v ∉ C
  indep : ∀ v ∈ c, ∀ w ∈ c, ¬(orthGraph x).Adj v w
  hits : ∀ p q r, (orthGraph x).Adj p q → (orthGraph x).Adj p r → (orthGraph x).Adj q r → p ∉ C → q ∉ C → r ∉ C →
    p ∈ c ∨ q ∈ c ∨ r ∈ c

theorem exists_rest (hx : RayCritical x) (hC : C.Nonempty) : ∃ c, Rest x C c := by
  classical
  obtain ⟨q, hq⟩ := hC
  obtain ⟨c, h1, h2, h3⟩ := hx.needed q
  refine ⟨{v | v ∈ c ∧ v ∉ C}, fun v h => h.2, fun v hv w hw => h2 v hv.1 w hw.1, fun p r s a1 a2 a3 n1 n2 n3 => ?_⟩
  obtain ⟨v, hv, hvc⟩ := h3 _ (tri_of_adj a1 a2 a3) (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl) <;> contradiction)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  exacts [Or.inl ⟨hvc, n1⟩, Or.inr (Or.inl ⟨hvc, n2⟩), Or.inr (Or.inr ⟨hvc, n3⟩)]

section
variable (hx : RayCritical x) (hM : MeetsBases x S) (P : Pairing x S m h) (hC : Piece x S C)
include hx hM P hC

/-- **Selections cannot be made**: for a colouring `c` of the other rays there is no set `T` in `C`, without a right angle,
that contains a ray of every pair whose normal has the value 0. -/
theorem no_selection {c T : Set V} (hc : Rest x C c) (hT : T ⊆ C) (iT : ∀ v ∈ T, ∀ w ∈ T, ¬(orthGraph x).Adj v w)
    (hit : ∀ v ∈ C, h v ∉ c → v ∈ T ∨ m v ∈ T) : False := by
  classical
  have cross : ∀ v ∈ c, ∀ w, (w ∈ T ∧ h w ∉ c) → ¬(orthGraph x).Adj w v := fun v hv w hw a => by
    have hwC := hT hw.1
    by_cases hvS : v ∈ S
    · exact hw.2 (P.normal w (hC.sub w hwC) v hvS a ▸ hv)
    · exact hc.sub v hv (hC.closed w hwC v hvS a)
  obtain ⟨t, ht, hn⟩ := hx.ks.uncol (c ∪ {v | v ∈ T ∧ h v ∉ c}) (by
    rintro v (hv | hv) w (hw | hw)
    · exact hc.indep v hv w hw
    · exact fun a => cross v hv w hw a.symm
    · exact cross w hw v hv
    · exact iT v hv.1 w hw.1)
  obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 ht)
  have np := hn p (by simp); have nq := hn q (by simp); have nr := hn r (by simp)
  -- a base with a ray of `C`
  have key : ∀ v ∈ C, ∀ y z, (orthGraph x).Adj v y → (orthGraph x).Adj v z → (orthGraph x).Adj y z →
      v ∉ c ∪ {v | v ∈ T ∧ h v ∉ c} → y ∉ c ∪ {v | v ∈ T ∧ h v ∉ c} → z ∉ c ∪ {v | v ∈ T ∧ h v ∉ c} → False := by
    intro v hv y z h1 h2 h3 nv ny nz
    have hvS := hC.sub v hv
    have fin : m v ∉ c ∪ {v | v ∈ T ∧ h v ∉ c} → h v ∉ c ∪ {v | v ∈ T ∧ h v ∉ c} → False := fun g1 g2 => by
      have g3 : h v ∉ c := fun h' => g2 (Or.inl h')
      rcases hit v hv g3 with h' | h'
      · exact nv (Or.inr ⟨h', g3⟩)
      · exact g1 (Or.inr ⟨h', by rw [P.hm hvS]; exact g3⟩)
    rcases P.base_of hM hvS h1 h2 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [fin ny nz, fin nz ny]
  by_cases hp : p ∈ C
  · exact key p hp q r pq pr qr np nq nr
  by_cases hq : q ∈ C
  · exact key q hq p r pq.symm qr pr nq np nr
  by_cases hr : r ∈ C
  · exact key r hr p q pr.symm qr.symm pq nr np nq
  rcases hc.hits p q r pq pr qr hp hq hr with h' | h' | h'
  exacts [np (Or.inl h'), nq (Or.inl h'), nr (Or.inl h')]

omit hM in
open Classical in
/-- Four pairs can always be served, with a set `A` of allowed rays that contains these pairs. -/
theorem serve (D : Finset V) (hD : ∀ v ∈ D, v ∈ C) (h4 : (D.image P.base).card ≤ 4) :
    ∃ T : Set V, (∀ v ∈ T, v ∈ C ∧ P.base v ∈ D.image P.base) ∧ (∀ v ∈ T, ∀ w ∈ T, ¬(orthGraph x).Adj v w) ∧
      ∀ v ∈ D, v ∈ T ∨ m v ∈ T := by
  have mC : ∀ v ∈ C, m v ∈ C := fun v hv => hC.closed v hv _ (P.mS v (hC.sub v hv)) (P.vm v (hC.sub v hv))
  obtain ⟨T, h1, h2, h3⟩ := four_triples (noSquare (cut_rays hx.ks)) (D.image P.base) (by
      intro t ht
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
      exact P.base_clique (hC.sub v (hD v hv))) h4 {v | v ∈ C ∧ P.base v ∈ D.image P.base} (by
      intro t ht
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
      have hvS := hC.sub v (hD v hv)
      exact ⟨v, P.mem_base.2 (Or.inl rfl), m v, P.mem_base.2 (Or.inr (Or.inl rfl)), (P.vm v hvS).ne, ⟨hD v hv, ht⟩,
        mC v (hD v hv), by rw [P.base_m hvS]; exact ht⟩)
  refine ⟨T, fun v hv => h1 hv, h2, fun v hv => ?_⟩
  obtain ⟨a, ha, haT⟩ := h3 _ (Finset.mem_image_of_mem _ hv)
  rcases P.mem_base.1 ha with rfl | rfl | rfl
  · exact Or.inl haT
  · exact Or.inr haT
  · exact absurd (P.hS v (hC.sub v (hD v hv))) (hC.sub _ (h1 haT).1)

open Classical in
/-- **At least five normals are 0**, counted with their pairs, in every colouring of the other rays. -/
theorem five_zero {c : Set V} (hc : Rest x C c) (D : Finset V) (hD : ∀ v, v ∈ D ↔ v ∈ C ∧ h v ∉ c) :
    5 ≤ (D.image P.base).card := by
  by_contra hlt
  obtain ⟨T, h1, h2, h3⟩ := serve hx P hC D (fun v hv => ((hD v).1 hv).1) (by omega)
  exact no_selection hx hM P hC hc (fun v hv => (h1 v hv).1) h2 fun v hv hn => h3 v ((hD v).2 ⟨hv, hn⟩)

omit [Fintype V] hx hM in
open Classical in
/-- Two rays for every pair. -/
theorem card_pairs (D : Finset V) (hD : ∀ v, v ∈ D ↔ v ∈ C) : D.card = 2 * (D.image P.base).card := by
  rw [Finset.card_eq_sum_card_image P.base D, Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, smul_eq_mul, mul_comm]
  intro t ht
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
  have hvC := (hD v).1 hv
  have hvS := hC.sub v hvC
  have : D.filter (fun w => P.base w = P.base v) = {v, m v} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact P.base_eq hvS (hC.sub w ((hD w).1 h1)) h2
    · rintro (rfl | rfl)
      · exact ⟨hv, rfl⟩
      · exact ⟨(hD _).2 (hC.closed v hvC _ (P.mS v hvS) (P.vm v hvS)), P.base_m hvS⟩
  rw [this, Finset.card_pair (P.vm v hvS).ne]

/-- **The normals span the space**: no direction is at a right angle to all of them. -/
theorem normals_span {d : E} (hd : d ≠ 0) : ∃ v ∈ C, ⟪d, x (h v)⟫_ℝ ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hr := cut_rays hx.ks
  let q : V → ℝ := fun v => ThreeSquares.cosSq d (x v)
  have half : ∀ v ∈ C, 1 / 2 ≤ q v ∨ 1 / 2 ≤ q (m v) := fun v hv => by
    have hvS := hC.sub v hv
    have s := height_sum hr hd (P.base_clique hvS) (P.mem_base.2 (Or.inl rfl)) (P.mem_base.2 (Or.inr (Or.inl rfl)))
      (P.mem_base.2 (Or.inr (Or.inr rfl))) (P.vm v hvS).ne (P.vh v hvS).ne (P.mh v hvS).ne
    have z : ThreeSquares.cosSq d (x (h v)) = 0 := by unfold ThreeSquares.cosSq; rw [hcon v hv]; simp
    rw [z] at s
    by_contra h'
    push Not at h'
    simp only [q] at h'
    linarith [h'.1, h'.2]
  -- one choice for every pair
  have ex : ∀ t : Finset V, ∃ w, (∃ v ∈ C, P.base v = t) → w ∈ C ∧ P.base w = t ∧ 1 / 2 ≤ q w := fun t => by
    by_cases ht : ∃ v ∈ C, P.base v = t
    · obtain ⟨v, hv, rfl⟩ := ht
      have hvS := hC.sub v hv
      rcases half v hv with h' | h'
      · exact ⟨v, fun _ => ⟨hv, rfl, h'⟩⟩
      · exact ⟨m v, fun _ => ⟨hC.closed v hv _ (P.mS v hvS) (P.vm v hvS), P.base_m hvS, h'⟩⟩
    · exact ⟨hC.nonempty.some, fun h' => absurd h' ht⟩
  choose f hf using ex
  obtain ⟨c, hc⟩ := exists_rest hx hC.nonempty
  refine no_selection hx hM P hC (T := {w | ∃ v ∈ C, w = f (P.base v)}) hc ?_ ?_ ?_
  · rintro w ⟨v, hv, rfl⟩; exact (hf _ ⟨v, hv, rfl⟩).1
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ a
    obtain ⟨g1, g2, g3⟩ := hf _ ⟨v, hv, rfl⟩
    obtain ⟨k1, k2, k3⟩ := hf _ ⟨v', hv', rfl⟩
    set p := f (P.base v)
    set r := f (P.base v')
    have pS := hC.sub p g1
    -- `d` lies in the plane of `p` and `r`
    have np : (0 : ℝ) < ‖x p‖ ^ 2 := by have := norm_ne_zero_iff.2 (hr.ne_zero p); positivity
    have nr : (0 : ℝ) < ‖x r‖ ^ 2 := by have := norm_ne_zero_iff.2 (hr.ne_zero r); positivity
    have nd : (0 : ℝ) < ‖d‖ ^ 2 := by have := norm_ne_zero_iff.2 hd; positivity
    have hd' : d = (⟪d, x p⟫_ℝ / ‖x p‖ ^ 2) • x p + (⟪d, x r⟫_ℝ / ‖x r‖ ^ 2) • x r := by
      have o := a.2
      have o' : ⟪x r, x p⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
      rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
      have e : ⟪d - ((⟪d, x p⟫_ℝ / ‖x p‖ ^ 2) • x p + (⟪d, x r⟫_ℝ / ‖x r‖ ^ 2) • x r),
          d - ((⟪d, x p⟫_ℝ / ‖x p‖ ^ 2) • x p + (⟪d, x r⟫_ℝ / ‖x r‖ ^ 2) • x r)⟫_ℝ = ‖d‖ ^ 2 * (1 - q p - q r) := by
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          o, o', real_inner_comm d (x p), real_inner_comm d (x r)]
        simp only [real_inner_self_eq_norm_sq, q, ThreeSquares.cosSq]
        field_simp; ring
      refine le_antisymm ?_ real_inner_self_nonneg
      rw [e]; exact mul_nonpos_of_nonneg_of_nonpos nd.le (by linarith)
    have hn : ⟪d, x (h p)⟫_ℝ = 0 := hcon p g1
    rw [hd', inner_add_left, real_inner_smul_left, real_inner_smul_left, (P.vh p pS).2, mul_zero, zero_add] at hn
    have b0 : ⟪d, x r⟫_ℝ / ‖x r‖ ^ 2 ≠ 0 := fun h' => by
      have : ⟪d, x r⟫_ℝ = 0 := by rcases div_eq_zero_iff.1 h' with h' | h'; exacts [h', absurd h' nr.ne']
      simp only [q, ThreeSquares.cosSq, this] at k3; norm_num at k3
    have o := (mul_eq_zero.1 hn).resolve_left b0
    have rS := hC.sub r k1
    have hne : r ≠ h p := fun e => rS (e ▸ P.hS p pS)
    have := P.mate p pS r (h p) (P.hS p pS) a (P.vh p pS) ⟨hne, o⟩
    have e : P.base r = P.base p := by rw [this, P.base_m pS]
    rw [g2, k2] at e
    refine a.ne ?_
    simp only [p, r]; rw [e]
  · intro v hv _
    obtain ⟨g1, g2, -⟩ := hf _ ⟨v, hv, rfl⟩
    rcases P.base_eq (hC.sub v hv) (hC.sub _ g1) g2 with e | e
    · exact Or.inl ⟨v, hv, e.symm⟩
    · exact Or.inr ⟨v, hv, e.symm⟩

end

end LinearRelations
