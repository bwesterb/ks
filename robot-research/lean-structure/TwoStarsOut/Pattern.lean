import TwoStarsOut.Centres

/-!
# Bases that saturate a star

A base `B` disjoint from a star of three bases *saturates* it if there are three right angles between `B` and
the leaves.  Then each ray of `B` belongs to one base of the star (`Sat`).  Of three bases that saturate the
same star two are opposite (images under the half-turn), the third is a quarter-turn away (`Pat`).
-/

open scoped InnerProductSpace

namespace TwoStarsOut

open Classical TriangleRules NoFourfold
open StarBases (un norm_un inner_un)
open BowTies (cross)

/-! ### Lines -/

lemma Par.refl (y : E) : Par y y := ⟨1, one_ne_zero, by rw [one_smul]⟩
lemma Par.symm {y z : E} (h : Par y z) : Par z y := by
  obtain ⟨r, r0, h⟩ := h
  exact ⟨r⁻¹, inv_ne_zero r0, by rw [h, smul_smul, inv_mul_cancel₀ r0, one_smul]⟩
lemma Par.trans {y z u : E} (h : Par y z) (h' : Par z u) : Par y u := by
  obtain ⟨r, r0, h⟩ := h; obtain ⟨s, s0, h'⟩ := h'
  exact ⟨r * s, mul_ne_zero r0 s0, by rw [h, h', smul_smul]⟩
lemma Par.half {y z : E} (h : Par y z) (v : E) : Par (half v y) (half v z) := by
  obtain ⟨r, r0, h⟩ := h; exact ⟨r, r0, by rw [h, half_smul]⟩
lemma Par.turn {y z : E} (h : Par y z) (v : E) : Par (turn v y) (turn v z) := by
  obtain ⟨r, r0, h⟩ := h; exact ⟨r, r0, by rw [h, turn_smul]⟩
lemma Par.inner {y z : E} (h : Par y z) (u : E) : ⟪u, y⟫_ℝ = 0 ↔ ⟪u, z⟫_ℝ = 0 := by
  obtain ⟨r, r0, h⟩ := h; rw [h, inner_smul_right]; simp [r0]
lemma Par.inner' {y z : E} (h : Par y z) (u : E) : ⟪y, u⟫_ℝ = 0 ↔ ⟪z, u⟫_ℝ = 0 := by
  rw [real_inner_comm, h.inner, real_inner_comm]
lemma par_un {y : E} (h : y ≠ 0) : Par y (un y) :=
  Par.symm ⟨‖y‖⁻¹, inv_ne_zero (norm_ne_zero_iff.2 h), rfl⟩

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- No ring of four right angles among different rays of space (as in `NoFourfold/Main.lean`). -/
theorem noSquare (hx : BowTies.IsRays x) : NoSquare (orthGraph x) := by
  intro a b c d ab bc cd da
  by_contra h
  push Not at h
  obtain ⟨r, hr⟩ := BowTies.perp_unique (b := x b) (d := x d) (a := x a) (c := x c)
    (hx.ne_zero b) (hx.ne_zero a) (hx.not_parallel b d h.2) ab.2 (by rw [real_inner_comm]; exact da.2)
    (by rw [real_inner_comm]; exact bc.2) cd.2
  exact hx.not_parallel a c h.1 r hr

lemma par_eq (hx : BowTies.IsRays x) {a b : V} (h : Par (x a) (x b)) : a = b := by
  by_contra hne
  obtain ⟨r, -, h⟩ := h
  exact hx.not_parallel b a (Ne.symm hne) r h

lemma un_one (hx : BowTies.IsRays x) (c : V) : ⟪un (x c), un (x c)⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_un (hx.ne_zero c)]; norm_num

/-! ### The star -/

/-- The star of `c` with its three bases numbered: `{c, l i, l' i}`. -/
structure Star (x : V → E) (T : Finset (Finset V)) (c : V) (l l' : Fin 3 → V) : Prop where
  base : ∀ i, ({c, l i, l' i} : Finset V) ∈ T
  cl : ∀ i, (orthGraph x).Adj c (l i)
  cl' : ∀ i, (orthGraph x).Adj c (l' i)
  ll : ∀ i, (orthGraph x).Adj (l i) (l' i)
  all : ∀ t ∈ through T c, ∃ i, t = {c, l i, l' i}

lemma exists_star (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) {c : V} (h3 : (through T c).card = 3) :
    ∃ l l', Star x T c l l' := by
  let q := (through T c).equivFinOfCardEq h3
  have h : ∀ i, ∃ p : V × V, (orthGraph x).Adj c p.1 ∧ (orthGraph x).Adj c p.2 ∧
      (orthGraph x).Adj p.1 p.2 ∧ (q.symm i).1 = {c, p.1, p.2} := fun i => by
    obtain ⟨ht, hc⟩ := mem_through.1 (q.symm i).2
    obtain ⟨a, b, h1, h2, h3, e⟩ := TakeOver.others (hT _ ht) hc
    exact ⟨(a, b), h1, h2, h3, e⟩
  choose p h1 h2 h3 h4 using h
  refine ⟨fun i => (p i).1, fun i => (p i).2, fun i => ?_, h1, h2, h3, fun t ht => ⟨q ⟨t, ht⟩, ?_⟩⟩
  · rw [← h4]; exact (mem_through.1 (q.symm i).2).1
  · rw [← h4]; simp

/-- The rays of `B`, numbered as the bases of the star: `g i` is at a right angle to a leaf of base `i`. -/
structure Sat (x : V → E) (l l' : Fin 3 → V) (B : Finset V) (g : Fin 3 → V) : Prop where
  inj : Function.Injective g
  mem : ∀ i, g i ∈ B
  all : ∀ b ∈ B, ∃ i, b = g i
  leaf : ∀ i, (orthGraph x).Adj (l i) (g i) ∨ (orthGraph x).Adj (l' i) (g i)

section
variable (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) {c : V} {l l' : Fin 3 → V}
  (hs : Star x T c l l')
include hx hT hs

lemma exists_sat {B : Finset V} (hB : B ∈ T) (hd : ∀ s ∈ through T c, Disjoint s B)
    (h3 : 3 ≤ e (orthGraph x) T (leaves T c) B) : ∃ g, Sat x l l' B g := by
  have hN := noSquare hx
  set S := (leaves T c ×ˢ B).filter fun q => Extra (orthGraph x) T q.1 q.2 with hS
  have cS : e (orthGraph x) T (leaves T c) B = S.card := by
    rw [hS, Finset.card_filter, Finset.sum_product]; rfl
  have thr : ∀ i, ({c, l i, l' i} : Finset V) ∈ through T c := fun i =>
    mem_through.2 ⟨hs.base i, by simp⟩
  have idx : ∀ q : V × V, ∃ i, q ∈ S → q.1 = l i ∨ q.1 = l' i := fun q => by
    by_cases h : q ∈ S
    · obtain ⟨h1, -⟩ := Finset.mem_filter.1 h
      obtain ⟨h1, -⟩ := Finset.mem_product.1 h1
      obtain ⟨hc, t, ht, ct, qt⟩ := mem_leaves.1 h1
      obtain ⟨i, rfl⟩ := hs.all t (mem_through.2 ⟨ht, ct⟩)
      exact ⟨i, fun _ => by simpa [hc] using qt⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose k hk using idx
  have inS : ∀ q ∈ S, q.1 ∈ ({c, l (k q), l' (k q)} : Finset V) ∧ q.2 ∈ B ∧
      Extra (orthGraph x) T q.1 q.2 := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    exact ⟨by rcases hk q hq with h | h <;> simp [h], (Finset.mem_product.1 h1).2, h2⟩
  have inj : Set.InjOn k S := fun q hq r hr h => by
    obtain ⟨a1, a2, a3⟩ := inS q hq
    obtain ⟨b1, b2, b3⟩ := inS r hr
    rw [← h] at b1
    obtain ⟨e1, e2⟩ := unique hN hT (hs.base (k q)) hB (hd _ (thr _)) a1 a2 b1 b2 a3 b3
    exact Prod.ext e1 e2
  have sur : S.image k = Finset.univ := by
    apply Finset.eq_univ_of_card
    refine le_antisymm (Finset.card_le_univ _) ?_
    rw [Finset.card_image_of_injOn inj, Fintype.card_fin]; omega
  have ex : ∀ i, ∃ q ∈ S, k q = i := fun i => Finset.mem_image.1 (by rw [sur]; exact Finset.mem_univ i)
  choose q hq hqk using ex
  have nc : c ∉ B := fun h => Finset.disjoint_left.1 (hd _ (thr 0)) (by simp : c ∈ _) h
  have ac : ∀ i, (orthGraph x).Adj c (q i).1 := fun i => by
    rcases hk (q i) (hq i) with h | h <;> rw [h]
    · exact hs.cl _
    · exact hs.cl' _
  have gi : Function.Injective fun i => (q i).2 := fun i j (h : (q i).2 = (q j).2) => by
    have a1 := (inS _ (hq i)).2.2.1
    have a2 := (inS _ (hq j)).2.2.1
    rcases hN c (q i).1 (q i).2 (q j).1 (ac i) a1 (h ▸ a2.symm) (ac j).symm with h1 | h1
    · exact absurd (h1 ▸ (inS _ (hq i)).2.1) nc
    · rw [← hqk i, ← hqk j, Prod.ext h1 h]
  refine ⟨fun i => (q i).2, gi, fun i => (inS _ (hq i)).2.1, fun b hb => ?_, fun i => ?_⟩
  · have : Finset.univ.image (fun i => (q i).2) = B := by
      refine Finset.eq_of_subset_of_card_le (fun b hb => ?_) ?_
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb; exact (inS _ (hq i)).2.1
      · rw [Finset.card_image_of_injective _ gi, (hT B hB).card_eq]; simp
    rw [← this] at hb
    obtain ⟨i, -, h⟩ := Finset.mem_image.1 hb
    exact ⟨i, h.symm⟩
  · have a1 := (inS _ (hq i)).2.2.1
    rcases hk (q i) (hq i) with h | h <;> rw [h, hqk] at a1
    · exact Or.inl a1
    · exact Or.inr a1

/-- The centre is at a right angle to no ray of a base that saturates its star. -/
lemma sat_ne {B : Finset V} (hB : B ∈ T) (hd : ∀ s ∈ through T c, Disjoint s B)
    (h3 : 3 ≤ e (orthGraph x) T (leaves T c) B) : ∀ b ∈ B, ⟪x c, x b⟫_ℝ ≠ 0 := by
  intro b hb h0
  have cb : c ∉ B := fun h => Finset.disjoint_left.1 (hd _ (mem_through.2 ⟨hs.base 0, by simp⟩))
    (by simp : c ∈ _) h
  have h := star_base (noSquare hx) hT (v := c) ⟨_, hs.base 0, by simp⟩ hB cb
  rw [ite_eq_left hd] at h
  have : 1 ≤ e (orthGraph x) T {c} B := by
    unfold e
    rw [Finset.sum_singleton]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb)
    rw [ite_eq_left]
    refine ⟨⟨fun h => cb (h ▸ hb), h0⟩, fun t ht hc hb' => ?_⟩
    exact Finset.disjoint_left.1 (hd t (mem_through.2 ⟨ht, hc⟩)) hb' hb
  omega

/-- The orbit lemma for the bases of a list. -/
lemma sat_orbit {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) {g g' : Fin 3 → V} (sA : Sat x l l' A g)
    (sB : Sat x l l' B g') (nA : ∀ b ∈ A, ⟪x c, x b⟫_ℝ ≠ 0) (nB : ∀ b ∈ B, ⟪x c, x b⟫_ℝ ≠ 0) :
    (∀ i, Par (x (g' i)) (x (g i))) ∨ (∀ i, Par (x (g' i)) (half (un (x c)) (x (g i)))) ∨
      (∀ i, Par (x (g' i)) (turn (un (x c)) (x (g i)))) ∨
      ∀ i, Par (x (g' i)) (turn (-un (x c)) (x (g i))) := by
  have pc := (par_un (hx.ne_zero c)).symm
  have orth : ∀ {D : Finset V} (_ : D ∈ T) {h : Fin 3 → V} (_ : Sat x l l' D h) (i j), i ≠ j →
      ⟪x (h i), x (h j)⟫_ℝ = 0 := fun hD h sD i j hij =>
    ((hT _ hD).isClique (sD.mem i) (sD.mem j) fun h => hij (sD.inj h)).2
  refine orbit (un_one hx c) (l := fun i => x (l i)) (l' := fun i => x (l' i)) (fun i => hx.ne_zero _)
    (fun i => hx.ne_zero _) (fun i => (pc.inner' _).2 (hs.cl i).2) (fun i => (pc.inner' _).2 (hs.cl' i).2)
    (fun i => (hs.ll i).2) (orth hA sA) (orth hB sB) (fun i h => nA _ (sA.mem i) ((pc.inner' _).1 h))
    (fun i h => nB _ (sB.mem i) ((pc.inner' _).1 h)) (fun i => ?_) (fun i => ?_)
  · exact (sA.leaf i).imp (fun h => h.symm.2) fun h => h.symm.2
  · exact (sB.leaf i).imp (fun h => h.symm.2) fun h => h.symm.2

/-- **At most four bases saturate a star.** -/
theorem at_most_four {S : Finset (Finset V)} (hS : S ⊆ T)
    (dS : ∀ B ∈ S, ∀ C ∈ S, B ≠ C → Disjoint B C) (hd : ∀ B ∈ S, ∀ s ∈ through T c, Disjoint s B)
    (h3 : ∀ B ∈ S, 3 ≤ e (orthGraph x) T (leaves T c) B) : S.card ≤ 4 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
  · simp
  have sat : ∀ B, ∃ g, B ∈ S → Sat x l l' B g := fun B => by
    by_cases h : B ∈ S
    · obtain ⟨g, hg⟩ := exists_sat hx hT hs (hS h) (hd B h) (h3 B h)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => c, fun h' => absurd h' h⟩
  choose g hg using sat
  let R : Fin 4 → E → E := ![id, half (un (x c)), turn (un (x c)), turn (-un (x c))]
  have cls : ∀ B, ∃ k : Fin 4, B ∈ S → ∀ i, Par (x (g B i)) (R k (x (g A i))) := fun B => by
    by_cases h : B ∈ S
    · rcases sat_orbit hx hT hs (hS hA) (hS h) (hg A hA) (hg B h)
        (sat_ne hx hT hs (hS hA) (hd A hA) (h3 A hA)) (sat_ne hx hT hs (hS h) (hd B h) (h3 B h)) with
        k | k | k | k
      · exact ⟨0, fun _ => k⟩
      · exact ⟨1, fun _ => k⟩
      · exact ⟨2, fun _ => k⟩
      · exact ⟨3, fun _ => k⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose k hk using cls
  have inj : Set.InjOn k S := fun B hB C hC h => by
    by_contra hne
    have p1 := hk B hB 0
    have p2 := hk C hC 0
    rw [h] at p1
    have := par_eq hx (p1.trans p2.symm)
    exact Finset.disjoint_left.1 (dS B hB C hC hne) ((hg B hB).mem 0) (this ▸ (hg C hC).mem 0)
  have := Finset.card_le_card_of_injOn k (fun _ _ => Finset.mem_univ _) inj
  simpa using this

end

/-- Three bases that saturate the star of `c`: `B` opposite to `A`, `C` a quarter-turn away from `A`
(about `d`, the unit vector on the line of `c` or its opposite), numbered in the same way. -/
structure Pat (x : V → E) (c : V) (l l' : Fin 3 → V) (A B C : Finset V) (g g' g'' : Fin 3 → V) (d : E) :
    Prop where
  dd : d = un (x c) ∨ d = -un (x c)
  sA : Sat x l l' A g
  sB : Sat x l l' B g'
  sC : Sat x l l' C g''
  ab : ∀ i, Par (x (g' i)) (half d (x (g i)))
  ac : ∀ i, Par (x (g'' i)) (turn d (x (g i)))

lemma exists_pat (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) {c : V}
    {l l' : Fin 3 → V} (hs : Star x T c l l') {A B C : Finset V} (hA : A ∈ T) (hB : B ∈ T) (hC : C ∈ T)
    (AB : Disjoint A B) (AC : Disjoint A C) (BC : Disjoint B C) {g g' g'' : Fin 3 → V}
    (sA : Sat x l l' A g) (sB : Sat x l l' B g') (sC : Sat x l l' C g'')
    (nA : ∀ b ∈ A, ⟪x c, x b⟫_ℝ ≠ 0) (nB : ∀ b ∈ B, ⟪x c, x b⟫_ℝ ≠ 0) (nC : ∀ b ∈ C, ⟪x c, x b⟫_ℝ ≠ 0) :
    ∃ A' B' C' h h' h'' d, Pat x c l l' A' B' C' h h' h'' d ∧ ({A', B', C'} : Finset (Finset V)) = {A, B, C} := by
  have u1 := un_one hx c
  have u1' : ⟪-un (x c), -un (x c)⟫_ℝ = 1 := by simpa using u1
  have no : ∀ {P Q : Finset V} {p q : Fin 3 → V}, Disjoint P Q → Sat x l l' P p → Sat x l l' Q q →
      ¬Par (x (p 0)) (x (q 0)) := fun hd hp hq h =>
    Finset.disjoint_left.1 hd (hp.mem 0) (par_eq hx h ▸ hq.mem 0)
  have same : ∀ {y : E}, Par (x (g' 0)) y → Par (x (g'' 0)) y → False := fun h1 h2 =>
    no BC sB sC (h1.trans h2.symm)
  have hneg : ∀ y, half (-un (x c)) y = half (un (x c)) y := half_neg _
  have r1 := sat_orbit hx hT hs hA hB sA sB nA nB
  have r2 := sat_orbit hx hT hs hA hC sA sC nA nC
  rcases r1 with a | a | a | a
  · exact (no AB sA sB (a 0).symm).elim
  · rcases r2 with b | b | b | b
    · exact (no AC sA sC (b 0).symm).elim
    · exact (same (a 0) (b 0)).elim
    · exact ⟨A, B, C, g, g', g'', _, ⟨Or.inl rfl, sA, sB, sC, a, b⟩, rfl⟩
    · exact ⟨A, B, C, g, g', g'', _, ⟨Or.inr rfl, sA, sB, sC, fun i => by rw [hneg]; exact a i, b⟩, rfl⟩
  · rcases r2 with b | b | b | b
    · exact (no AC sA sC (b 0).symm).elim
    · exact ⟨A, C, B, g, g'', g', _, ⟨Or.inl rfl, sA, sC, sB, b, a⟩, by ext; simp; tauto⟩
    · exact (same (a 0) (b 0)).elim
    · refine ⟨B, C, A, g', g'', g, -un (x c), ⟨Or.inr rfl, sB, sC, sA, fun i => ?_, fun i => ?_⟩, by
        ext; simp; tauto⟩
      · have := (a i).half (-un (x c))
        rw [hneg (turn _ _), half_turn u1] at this
        exact (b i).trans this.symm
      · have := (a i).turn (-un (x c))
        rw [turn_neg_turn u1] at this
        exact this.symm
  · rcases r2 with b | b | b | b
    · exact (no AC sA sC (b 0).symm).elim
    · exact ⟨A, C, B, g, g'', g', _, ⟨Or.inr rfl, sA, sC, sB, fun i => by rw [hneg]; exact b i, a⟩, by
        ext; simp; tauto⟩
    · refine ⟨B, C, A, g', g'', g, un (x c), ⟨Or.inl rfl, sB, sC, sA, fun i => ?_, fun i => ?_⟩, by
        ext; simp; tauto⟩
      · have := (a i).half (un (x c))
        rw [← hneg (turn _ _), half_turn u1', neg_neg] at this
        exact (b i).trans this.symm
      · have := (a i).turn (un (x c))
        rw [turn_turn_neg u1] at this
        exact this.symm
    · exact (same (a 0) (b 0)).elim

/-! ### Right angles between the three bases -/

/-- Some right angle between `B` and `C`. -/
def Jn (x : V → E) (B C : Finset V) : Prop := ∃ b ∈ B, ∃ c ∈ C, (orthGraph x).Adj b c

lemma Jn.symm {B C : Finset V} (h : Jn x B C) : Jn x C B := by
  obtain ⟨b, hb, c, hc, h⟩ := h; exact ⟨c, hc, b, hb, h.symm⟩

section
variable (hx : BowTies.IsRays x) {c : V} {l l' : Fin 3 → V} {A B C : Finset V} {g g' g'' : Fin 3 → V} {d : E}
  (hp : Pat x c l l' A B C g g' g'' d)
include hx hp

lemma Pat.unit : ⟪d, d⟫_ℝ = 1 := by
  rcases hp.dd with h | h <;> rw [h]
  · exact un_one hx c
  · simpa using un_one hx c

/-- Being at a right angle to the centre, in terms of `d`. -/
lemma Pat.centre (y : E) : ⟪d, y⟫_ℝ = 0 ↔ ⟪x c, y⟫_ℝ = 0 := by
  rw [(par_un (hx.ne_zero c)).inner']
  rcases hp.dd with h | h <;> rw [h]
  rw [inner_neg_left, neg_eq_zero]

/-- The base `A` as an orthonormal basis. -/
lemma Pat.on (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hA : A ∈ T) : ON fun i => un (x (g i)) := by
  intro i j
  split_ifs with h
  · subst h; exact un_one hx _
  · exact inner_un ((hT _ hA).isClique (hp.sA.mem i) (hp.sA.mem j) fun h' => h (hp.sA.inj h')).2

lemma Pat.ab' (i : Fin 3) : Par (x (g' i)) (half d (un (x (g i)))) :=
  (hp.ab i).trans ((par_un (hx.ne_zero _)).half d)
lemma Pat.ac' (i : Fin 3) : Par (x (g'' i)) (turn d (un (x (g i)))) :=
  (hp.ac i).trans ((par_un (hx.ne_zero _)).turn d)

/-- If `B`, `C` are joined, so are `A`, `C`. -/
lemma Pat.join (AC : Disjoint A C) (h : Jn x B C) : Jn x A C := by
  obtain ⟨b, hb, c, hc, h⟩ := h
  obtain ⟨i, rfl⟩ := hp.sB.all b hb
  obtain ⟨j, rfl⟩ := hp.sC.all c hc
  have h1 := ((hp.ac j).inner _).1 (((hp.ab i).inner' _).1 h.2)
  rw [← turn_turn (hp.unit hx), turn_inner (hp.unit hx)] at h1
  have h2 := ((hp.ac i).inner' _).2 h1
  exact ⟨g j, hp.sA.mem j, g'' i, hp.sC.mem i,
    fun h => Finset.disjoint_left.1 AC (hp.sA.mem j) (h ▸ hp.sC.mem i), by rw [real_inner_comm]; exact h2⟩

/-- `A` and its opposite are joined: the two rays with the same number are at a right angle. -/
lemma Pat.opp (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hA : A ∈ T)
    (nA : ∀ b ∈ A, ⟪x c, x b⟫_ℝ ≠ 0) (h : Jn x A B) :
    ∃ i, (orthGraph x).Adj (g i) (g' i) := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  obtain ⟨i, rfl⟩ := hp.sA.all a ha
  obtain ⟨j, rfl⟩ := hp.sB.all b hb
  have h1 := ((hp.ab' hx j).inner _).1 (((par_un (hx.ne_zero _)).inner' _).1 h.2)
  obtain ⟨rfl, -⟩ := opposite_join (hp.on hx hT hA) (v := d)
    (fun i h => nA _ (hp.sA.mem i) ((par_un (hx.ne_zero _)).inner _ |>.2 ((hp.centre hx _).1 h))) h1
  exact ⟨i, h⟩

/-- Both joins: some ray of `A` has `cos² = 1/6` with the centre. -/
lemma Pat.sixth (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hA : A ∈ T)
    (nA : ∀ b ∈ A, ⟪x c, x b⟫_ℝ ≠ 0) (h : Jn x A B) (h' : Jn x A C) :
    ∃ k, ⟪d, un (x (g k))⟫_ℝ ^ 2 = 1 / 6 := by
  refine TwoStarsOut.sixth (hp.on hx hT hA) (hp.unit hx)
    (fun i h => nA _ (hp.sA.mem i) ((par_un (hx.ne_zero _)).inner _ |>.2 ((hp.centre hx _).1 h))) ?_ ?_
  · obtain ⟨a, ha, b, hb, h⟩ := h
    obtain ⟨i, rfl⟩ := hp.sA.all a ha
    obtain ⟨j, rfl⟩ := hp.sB.all b hb
    exact ⟨i, j, ((hp.ab' hx j).inner _).1 (((par_un (hx.ne_zero _)).inner' _).1 h.2)⟩
  · obtain ⟨a, ha, b, hb, h⟩ := h'
    obtain ⟨i, rfl⟩ := hp.sA.all a ha
    obtain ⟨j, rfl⟩ := hp.sC.all b hb
    exact ⟨i, j, ((hp.ac' hx j).inner _).1 (((par_un (hx.ne_zero _)).inner' _).1 h.2)⟩

end

/-- **The case of an absent join at both stars**: the same two opposite bases `A`, `B` for two centres that
are different rays and not at a right angle.  Then `C` is not touched by the second centre, and it is
not the third base there. -/
theorem clash (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) {c c' : V}
    {l l' m m' : Fin 3 → V} {A B C A' B' C' : Finset V} {g g' g'' h h' h'' : Fin 3 → V} {d d' : E}
    (hp : Pat x c l l' A B C g g' g'' d) (hq : Pat x c' m m' A' B' C' h h' h'' d') (hA : A ∈ T)
    (nA : ∀ b ∈ A, ⟪x c, x b⟫_ℝ ≠ 0) (nA' : ∀ b ∈ A, ⟪x c', x b⟫_ℝ ≠ 0) (hc : ⟪x c, x c'⟫_ℝ ≠ 0)
    (ne : c ≠ c') (hAB : (A = A' ∧ B = B') ∨ (A = B' ∧ B = A')) :
    (∀ b ∈ C, ⟪x c', x b⟫_ℝ ≠ 0) ∧ C ≠ C' := by
  have on := hp.on hx hT hA
  have u := hp.unit hx
  have u' := hq.unit hx
  -- the second centre with a suitable sense
  obtain ⟨f, uf, fc, P1, P2⟩ : ∃ f : E, ⟪f, f⟫_ℝ = 1 ∧ (∀ y, ⟪f, y⟫_ℝ = 0 ↔ ⟪x c', y⟫_ℝ = 0) ∧
      (∀ i, ∃ j, Par (half d (un (x (g i)))) (half f (un (x (g j))))) ∧
      (C = C' → ∀ i, ∃ j, Par (turn d (un (x (g i)))) (turn f (un (x (g j))))) := by
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨d', u', hq.centre hx, fun i => ?_, fun hC i => ?_⟩
      · obtain ⟨k, hk⟩ := hq.sB.all _ (hp.sB.mem i)
        obtain ⟨j, hj⟩ := hp.sA.all _ (hq.sA.mem k)
        have a := hq.ab' hx k
        rw [← hk, hj] at a
        exact ⟨j, (hp.ab' hx i).symm.trans a⟩
      · subst hC
        obtain ⟨k, hk⟩ := hq.sC.all _ (hp.sC.mem i)
        obtain ⟨j, hj⟩ := hp.sA.all _ (hq.sA.mem k)
        have a := hq.ac' hx k
        rw [← hk, hj] at a
        exact ⟨j, (hp.ac' hx i).symm.trans a⟩
    · -- `A = B'`, `B = A'`
      have back : ∀ k j, h' k = g j → Par (x (h k)) (half d' (un (x (g j)))) := fun k j e => by
        have a := (hq.ab k).half d'
        rw [half_half u', e] at a
        exact a.symm.trans ((par_un (hx.ne_zero _)).half d')
      refine ⟨-d', by simpa using u', fun y => by rw [inner_neg_left, neg_eq_zero]; exact hq.centre hx y,
        fun i => ?_, fun hC i => ?_⟩
      · obtain ⟨k, hk⟩ := hq.sA.all _ (hp.sB.mem i)
        obtain ⟨j, hj⟩ := hp.sA.all _ (hq.sB.mem k)
        have a := back k j hj
        rw [← hk] at a
        exact ⟨j, by rw [half_neg]; exact (hp.ab' hx i).symm.trans a⟩
      · subst hC
        obtain ⟨k, hk⟩ := hq.sC.all _ (hp.sC.mem i)
        obtain ⟨j, hj⟩ := hp.sA.all _ (hq.sB.mem k)
        have a := (hq.ac k).trans ((back k j hj).turn d')
        have e : ∀ y, turn d' (half d' y) = turn (-d') y := fun y => by
          rw [← turn_turn u']
          have := half_turn u' y
          rw [← turn_turn u'] at this; exact this
        rw [← hk, e] at a
        exact ⟨j, (hp.ac' hx i).symm.trans a⟩
  have ve : ∀ i, ⟪d, un (x (g i))⟫_ℝ ≠ 0 := fun i h => nA _ (hp.sA.mem i)
    ((par_un (hx.ne_zero _)).inner _ |>.2 ((hp.centre hx _).1 h))
  have we : ∀ i, ⟪f, un (x (g i))⟫_ℝ ≠ 0 := fun i h => nA' _ (hp.sA.mem i)
    ((par_un (hx.ne_zero _)).inner _ |>.2 ((fc _).1 h))
  have df : ⟪d, f⟫_ℝ ≠ 0 := fun h => by
    have h1 := (hp.centre hx _).1 h
    rw [real_inner_comm] at h1
    exact hc (by rw [real_inner_comm]; exact (fc _).1 h1)
  have np : ∀ r : ℝ, d ≠ r • f := fun r h => by
    -- every vector orthogonal to the first centre would be orthogonal to the second
    have r0 : r ≠ 0 := by rintro rfl; rw [h, zero_smul, inner_zero_left] at u; norm_num at u
    have k : ∀ y, ⟪x c, y⟫_ℝ = 0 → ⟪x c', y⟫_ℝ = 0 := fun y hy => by
      have := (hp.centre hx y).2 hy
      rw [h, inner_smul_left] at this
      exact (fc y).1 ((mul_eq_zero.1 this).resolve_left (by simpa using r0))
    set z : E := (⟪x c, x c⟫_ℝ) • x c' - (⟪x c, x c'⟫_ℝ) • x c with hz
    have z1 : ⟪x c, z⟫_ℝ = 0 := by rw [hz, inner_sub_right, inner_smul_right, inner_smul_right]; ring
    have z2 := k z z1
    have z3 : z = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      nth_rw 1 [hz]
      rw [inner_sub_left, inner_smul_left, inner_smul_left, z1, z2]; ring
    have cc : ⟪x c, x c⟫_ℝ ≠ 0 := fun h => hx.ne_zero c (inner_self_eq_zero.1 h)
    refine hx.not_parallel c c' ne ((⟪x c, x c⟫_ℝ)⁻¹ * ⟪x c, x c'⟫_ℝ) ?_
    rw [mul_smul, ← sub_eq_zero.1 z3, smul_smul, inv_mul_cancel₀ cc, one_smul]
  obtain ⟨c4, n4⟩ := sixty on u uf df np ve we fun i => by
    obtain ⟨j, r, -, h⟩ := P1 i; exact ⟨j, r, h⟩
  refine ⟨fun b hb h0 => ?_, fun hC => ?_⟩
  · obtain ⟨i, rfl⟩ := hp.sC.all b hb
    exact untouched on u ve c4 n4 i (((hp.ac' hx i).inner _).1 ((fc _).2 h0))
  · exact no_common_quarter on u uf c4 fun i => by
      obtain ⟨j, r, -, h⟩ := P2 hC i; exact ⟨j, r, h⟩

end TwoStarsOut
