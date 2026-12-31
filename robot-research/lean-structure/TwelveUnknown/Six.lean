import TwelveUnknown.Reduce
import FourAngles.FieldMain

/-! # The exceptional six (072g, section 5, "Six"): two loose bases joined by one right angle -/

open scoped InnerProductSpace
open TriangleRules BowTies LinearRelations OneOffPlanes OneCut

namespace TwelveUnknown

variable {V : Type} {x y : V → E} {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {U U' : Set V}

/-- The six rays. -/
def sixSet (f g : Fin 3 → V) : Set V := Set.range f ∪ Set.range g

/-- **Two loose bases joined by one right angle.**  The bases `f`, `g` consist of six different rays; `f 0` and `g 0` are at a right angle; `f 1, f 2, g 1, g 2` have the
contacts `p, q, s, t` among the other rays (contacts of different bases may coincide); there are no other right angles at the six rays; and each of the four contacts
is **1 in every colouring of the other rays**. -/
structure LoosePair (x : V → E) (f g : Fin 3 → V) (p q s t : V) : Prop where
  f_inj : Function.Injective f
  g_inj : Function.Injective g
  apart : ∀ i j, f i ≠ g j
  f_base : ∀ i j, i ≠ j → (orthGraph x).Adj (f i) (f j)
  g_base : ∀ i j, i ≠ j → (orthGraph x).Adj (g i) (g j)
  axis : (orthGraph x).Adj (f 0) (g 0)
  hp : p ∉ sixSet f g ∧ (orthGraph x).Adj (f 1) p
  hq : q ∉ sixSet f g ∧ (orthGraph x).Adj (f 2) q
  hs : s ∉ sixSet f g ∧ (orthGraph x).Adj (g 1) s
  ht : t ∉ sixSet f g ∧ (orthGraph x).Adj (g 2) t
  only_f : ∀ i v, (orthGraph x).Adj (f i) v → (∃ j, v = f j) ∨ (i = 0 ∧ v = g 0) ∨ (i = 1 ∧ v = p) ∨ (i = 2 ∧ v = q)
  only_g : ∀ i v, (orthGraph x).Adj (g i) v → (∃ j, v = g j) ∨ (i = 0 ∧ v = f 0) ∨ (i = 1 ∧ v = s) ∨ (i = 2 ∧ v = t)
  forced : ∀ c, IsColouring x (sixSet f g)ᶜ c → p ∈ c ∧ q ∈ c ∧ s ∈ c ∧ t ∈ c

theorem mem_six {f g : Fin 3 → V} {v : V} : v ∈ sixSet f g ↔ (∃ i, f i = v) ∨ ∃ i, g i = v := Iff.rfl

/-- The six of the table is such a pair. -/
theorem loose_of_six (hx : IsKS x) (h1 : OneOutside x U) (h : IsSix (marked x U)) : ∃ f g p q s t, LoosePair x f g p q s t ∧ sixSet f g = U := by
  have all := fun {β} hβ v hv => six_all (β := β) h hβ v hv
  obtain ⟨e, hE, hB, hC⟩ := h
  have M : ∀ i : Fin 6, i ∈ [(0 : Fin 6), 1, 2, 3] → ∃ q ∉ U, (orthGraph x).Adj (e i) q := fun i hi => (hB i).2 hi
  obtain ⟨q0, k0, a0⟩ := M 0 (by decide)
  obtain ⟨q1, k1, a1⟩ := M 1 (by decide)
  obtain ⟨q2, k2, a2⟩ := M 2 (by decide)
  obtain ⟨q3, k3, a3⟩ := M 3 (by decide)
  let F : Fin 3 → Fin 6 := ![4, 1, 2]
  let G : Fin 3 → Fin 6 := ![5, 0, 3]
  have cov : ∀ i : Fin 6, (∃ j, F j = i) ∨ ∃ j, G j = i := by decide
  have eq : sixSet (fun i => (e (F i) : V)) (fun i => (e (G i) : V)) = U := by
    ext v
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact Subtype.property _
    · intro hv
      obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
      have hv' : (e i : V) = v := by rw [hi]
      rcases cov i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      exacts [Or.inl ⟨j, hv'⟩, Or.inr ⟨j, hv'⟩]
  have no : ∀ {q : V}, q ∉ U → q ∉ sixSet (fun i => (e (F i) : V)) (fun i => (e (G i) : V)) := fun hq => by rw [eq]; exact hq
  have inj : ∀ {i j}, (e i : V) = e j → i = j := fun h => e.injective (Subtype.ext h)
  have out : ∀ i : Fin 6, i ∉ [(0 : Fin 6), 1, 2, 3] → ∀ q ∉ U, ¬(orthGraph x).Adj (e i) q := fun i hi q hq a => hi ((hB i).1 ⟨q, hq, a⟩)
  have nF : ∀ i j, (F i, j) ∈ six ∨ (j, F i) ∈ six → (∃ k, j = F k) ∨ (i = 0 ∧ j = G 0) := by decide
  have nG : ∀ i j, (G i, j) ∈ six ∨ (j, G i) ∈ six → (∃ k, j = G k) ∨ (i = 0 ∧ j = F 0) := by decide
  refine ⟨fun i => e (F i), fun i => e (G i), q1, q2, q0, q3, ⟨fun i j h => ?_, fun i j h => ?_, fun i j h => ?_, fun i j ij => (hE _ _).2 ?_, fun i j ij => (hE _ _).2 ?_,
    (hE _ _).2 (by decide), ⟨no k1, a1⟩, ⟨no k2, a2⟩, ⟨no k0, a0⟩, ⟨no k3, a3⟩, fun i v a => ?_, fun i v a => ?_, fun c hc => ?_⟩, eq⟩
  · have := inj h; clear * - this; revert this; revert i j; decide
  · have := inj h; clear * - this; revert this; revert i j; decide
  · have := inj h; clear * - this; revert this; revert i j; decide
  · clear * - ij; revert ij; revert i j; decide
  · clear * - ij; revert ij; revert i j; decide
  · by_cases hv : v ∈ U
    · obtain ⟨j, hj⟩ := e.surjective ⟨v, hv⟩
      have hv' : v = e j := by rw [hj]
      subst hv'
      rcases nF i j ((hE _ _).1 a) with ⟨k, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl ⟨k, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)]
    · fin_cases i
      · exact absurd a (out 4 (by decide) v hv)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, h1 _ (Subtype.property _) _ hv _ k1 a a1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h1 _ (Subtype.property _) _ hv _ k2 a a2⟩))
  · by_cases hv : v ∈ U
    · obtain ⟨j, hj⟩ := e.surjective ⟨v, hv⟩
      have hv' : v = e j := by rw [hj]
      subst hv'
      rcases nG i j ((hE _ _).1 a) with ⟨k, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl ⟨k, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)]
    · fin_cases i
      · exact absurd a (out 5 (by decide) v hv)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, h1 _ (Subtype.property _) _ hv _ k0 a a0⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h1 _ (Subtype.property _) _ hv _ k3 a a3⟩))
  · rw [eq] at hc
    have B := all (bad_of_colouring hx h1 hc)
    have get : ∀ {i : Fin 6} {q : V}, i ∈ [(0 : Fin 6), 1, 2, 3] → q ∉ U → (orthGraph x).Adj (e i) q → q ∈ c := fun hi hq a => by
      by_contra h; exact not_blocked h1 hq a h (B _ ((hB _).2 hi))
    exact ⟨get (by decide) k1 a1, get (by decide) k2 a2, get (by decide) k0 a0, get (by decide) k3 a3⟩

/-! ### Two sixes do not occur -/

theorem six_fits {W : Type} {M : Marked W} (h : IsSix M) {β : Set W} (hβ : ∀ v ∈ β, M.mark v) {v : W} (hv : M.mark v) (hn : v ∉ β) : ∃ S, M.Fits β ∅ S := by
  by_contra hc
  refine hn (six_all h ⟨hβ, fun a c cr => ?_, hc⟩ v hv)
  obtain ⟨e, -, -, hC⟩ := h
  have := (hC (e.symm a) (e.symm c)).1 (by simpa using cr)
  simp at this

theorem no_two_sixes [Fintype V] (hx : IsKS x) (T : Thresholds) (hn : Fintype.card V ≤ 31) (h1 : OneOutside x U) (h1' : OneOutside x U')
    (dis : Disjoint U U') (far : ∀ v ∈ U, ∀ w ∈ U', ¬(orthGraph x).Adj v w) (h : IsSix (marked x U)) (h' : IsSix (marked x U')) : False := by
  have hr := hx.isRays
  have cs : ∀ {U : Set V}, IsSix (marked x U) → U.ncard = 6 := fun {U} h => by
    obtain ⟨e, -⟩ := h; rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  have mk : ∀ {U : Set V}, IsSix (marked x U) → ∃ v : U, mark x U v := fun {U} h => by obtain ⟨e, -, hB, -⟩ := h; exact ⟨e 0, (hB 0).2 (by decide)⟩
  obtain ⟨v, q, hq, a⟩ := mk h
  obtain ⟨v', q', hq', a'⟩ := mk h'
  have qo : q ∉ U ∪ U' := fun h => h.elim hq fun h => far v v.2 q h a
  have qo' : q' ∉ U ∪ U' := fun h => h.elim (fun h => far q' h v' v'.2 a'.symm) hq'
  have c1 : (U ∪ U').ncard = 12 := by rw [Set.ncard_union_eq dis, cs h, cs h']
  have c2 : (U ∪ U').ncard + (U ∪ U')ᶜ.ncard = Fintype.card V := by rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  obtain ⟨c, hc, cq, cq'⟩ := T_zeros hr T (A := (U ∪ U')ᶜ) (by omega) qo qo'
  have o : OneOutside x (U ∪ U') := by
    rintro v (hv | hv) p hp r hr' a a'
    · exact h1 v hv p (fun h => hp (Or.inl h)) r (fun h => hr' (Or.inl h)) a a'
    · exact h1' v hv p (fun h => hp (Or.inr h)) r (fun h => hr' (Or.inr h)) a a'
  obtain ⟨S, hS⟩ := six_fits h (β := blocked x U c) (fun v ⟨q, hq, a, _⟩ => ⟨q, hq, a⟩) (v := v) ⟨q, hq, a⟩ (not_blocked h1 hq a cq)
  obtain ⟨S', hS'⟩ := six_fits h' (β := blocked x U' c) (fun v ⟨q, hq, a, _⟩ => ⟨q, hq, a⟩) (v := v') ⟨q', hq', a'⟩ (not_blocked h1' hq' a' cq')
  have nc : ∀ {U : Set V}, IsSix (marked x U) → ∀ a c : U, ¬(marked x U).cross a c := fun {U} h a c cr => by
    obtain ⟨e, -, -, hC⟩ := h
    have := (hC (e.symm a) (e.symm c)).1 (by simpa using cr)
    simp at this
  have far' : ∀ v ∈ U', ∀ w ∈ U, ¬(orthGraph x).Adj v w := fun v hv w hw a => far w hw v hv a.symm
  refine (bad_of_colouring hx o hc).stuck ⟨{w | (w : V) ∈ Subtype.val '' S ∪ Subtype.val '' S'}, ?_, ?_, ?_, ?_⟩
  · rintro ⟨w, hw⟩ (⟨w, hs, rfl⟩ | ⟨w, hs, rfl⟩)
    · exact ⟨fun ⟨p, hp, b, k⟩ => (hS.avoid w hs).1 ⟨p, fun h => hp (Or.inl h), b, k⟩, Set.notMem_empty _⟩
    · exact ⟨fun ⟨p, hp, b, k⟩ => (hS'.avoid w hs).1 ⟨p, fun h => hp (Or.inr h), b, k⟩, Set.notMem_empty _⟩
  · rintro ⟨w, hw⟩ (⟨w, hs, rfl⟩ | ⟨w, hs, rfl⟩) ⟨z, hz⟩ (⟨z, ht, rfl⟩ | ⟨z, ht, rfl⟩) b
    exacts [hS.indep w hs z ht b, far w w.2 z z.2 b, far' w w.2 z z.2 b, hS'.indep w hs z ht b]
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr'⟩ ⟨t1, t2, t3⟩ - - -
    rcases hp with hp | hp
    · have hq := hq.resolve_right fun h => far p hp q h t1
      have hr' := hr'.resolve_right fun h => far p hp r h t2
      exact (hS.bases ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr'⟩ ⟨t1, t2, t3⟩ (Set.notMem_empty _) (Set.notMem_empty _) (Set.notMem_empty _)).imp (fun h => Or.inl ⟨_, h, rfl⟩)
        fun h => h.imp (fun h => Or.inl ⟨_, h, rfl⟩) fun h => Or.inl ⟨_, h, rfl⟩
    · have hq := hq.resolve_left fun h => far' p hp q h t1
      have hr' := hr'.resolve_left fun h => far' p hp r h t2
      exact (hS'.bases ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr'⟩ ⟨t1, t2, t3⟩ (Set.notMem_empty _) (Set.notMem_empty _) (Set.notMem_empty _)).imp (fun h => Or.inr ⟨_, h, rfl⟩)
        fun h => h.imp (fun h => Or.inr ⟨_, h, rfl⟩) fun h => Or.inr ⟨_, h, rfl⟩
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ ⟨pq, r, hr', pr, qr⟩ - - -
    rcases hp with hp | hp
    · have hq := hq.resolve_right fun h => far p hp q h pq
      exact absurd ⟨pq, r, fun h => hr' (Or.inl h), pr, qr⟩ (nc h ⟨p, hp⟩ ⟨q, hq⟩)
    · have hq := hq.resolve_left fun h => far' p hp q h pq
      exact absurd ⟨pq, r, fun h => hr' (Or.inr h), pr, qr⟩ (nc h' ⟨p, hp⟩ ⟨q, hq⟩)

/-! ### New positions of the six -/

section loose
variable {f g : Fin 3 → V} {p q s t : V}

open Classical in
/-- The placement `y` with the six rays at new positions. -/
noncomputable def put (y : V → E) (f g : Fin 3 → V) (F G : Fin 3 → E) (v : V) : E :=
  if h : ∃ i, f i = v then F h.choose else if h : ∃ i, g i = v then G h.choose else y v

theorem put_f (h : LoosePair x f g p q s t) (F G : Fin 3 → E) (i : Fin 3) : put y f g F G (f i) = F i := by
  have : ∃ j, f j = f i := ⟨i, rfl⟩
  rw [put, dite_eq_left this, h.f_inj this.choose_spec]

theorem put_g (h : LoosePair x f g p q s t) (F G : Fin 3 → E) (i : Fin 3) : put y f g F G (g i) = G i := by
  have : ∃ j, g j = g i := ⟨i, rfl⟩
  rw [put, dite_eq_right (fun ⟨j, hj⟩ => h.apart j i hj), dite_eq_left this, h.g_inj this.choose_spec]

theorem put_out {v : V} (hv : v ∉ sixSet f g) (F G : Fin 3 → E) : put y f g F G v = y v := by
  have h1 : ¬∃ i, f i = v := fun h => hv (Or.inl h)
  have h2 : ¬∃ i, g i = v := fun h => hv (Or.inr h)
  rw [put, dite_eq_right h1, dite_eq_right h2]

/-- New positions of the two bases with the same contacts give a placement of all right angles. -/
theorem put_assignment (h : LoosePair x f g p q s t) (hy : RealEmbeddings.Assignment x y) {F G : Fin 3 → E} (B : FourAngles.TwoBases (y p) (y q) (y s) (y t) F G) :
    RealEmbeddings.Assignment x (put y f g F G) := by
  have pf := put_f (y := y) h F G
  have pg := put_g (y := y) h F G
  have po := fun {v} hv => put_out (y := y) (f := f) (g := g) (v := v) hv F G
  have Hf : ∀ i v, (orthGraph x).Adj (f i) v → ⟪put y f g F G (f i), put y f g F G v⟫_ℝ = 0 := fun i v a => by
    rcases h.only_f i v a with ⟨j, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [pf, pf]; exact B.f_orth i j fun e => a.1 (congrArg f e)
    · rw [pf, pg]; exact B.xy
    · rw [pf, po h.hp.1]; exact sw B.pu
    · rw [pf, po h.hq.1]; exact sw B.qv
  have Hg : ∀ i v, (orthGraph x).Adj (g i) v → ⟪put y f g F G (g i), put y f g F G v⟫_ℝ = 0 := fun i v a => by
    rcases h.only_g i v a with ⟨j, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [pg, pg]; exact B.g_orth i j fun e => a.1 (congrArg g e)
    · rw [pg, pf]; exact sw B.xy
    · rw [pg, po h.hs.1]; exact sw B.sw
    · rw [pg, po h.ht.1]; exact sw B.tz
  refine ⟨fun v => ?_, fun v w vw o => ?_⟩
  · by_cases hv : v ∈ sixSet f g
    · rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [by rw [pf]; exact B.f_ne i, by rw [pg]; exact B.g_ne i]
    · rw [po hv]; exact hy.ne_zero v
  · have a : (orthGraph x).Adj v w := ⟨vw, o⟩
    by_cases hv : v ∈ sixSet f g
    · rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [Hf i w a, Hg i w a]
    · by_cases hw : w ∈ sixSet f g
      · rcases hw with ⟨i, rfl⟩ | ⟨i, rfl⟩
        exacts [sw (Hf i v a.symm), sw (Hg i v a.symm)]
      · rw [po hv, po hw]; exact hy.orth v w vw o

/-- The six rays themselves, scaled. -/
theorem bases_of (h : LoosePair x f g p q s t) (hy : RealEmbeddings.Assignment x y) {k l : Fin 3 → ℝ} (hk : ∀ i, k i ≠ 0) (hl : ∀ i, l i ≠ 0) :
    FourAngles.TwoBases (y p) (y q) (y s) (y t) (fun i => k i • y (f i)) (fun i => l i • y (g i)) := by
  have o : ∀ {v w}, (orthGraph x).Adj v w → ⟪y v, y w⟫_ℝ = 0 := fun a => hy.orth _ _ a.1 a.2
  refine ⟨fun i => smul_ne_zero (hk i) (hy.ne_zero _), fun i => smul_ne_zero (hl i) (hy.ne_zero _), fun i j ij => ?_, fun i j ij => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [real_inner_smul_left, real_inner_smul_right, o (h.f_base i j ij), mul_zero]
  · simp only [real_inner_smul_left, real_inner_smul_right, o (h.g_base i j ij), mul_zero]
  · simp only [real_inner_smul_left, real_inner_smul_right, o h.axis, mul_zero]
  · simp only [real_inner_smul_right, sw (o h.hp.2), mul_zero]
  · simp only [real_inner_smul_right, sw (o h.hq.2), mul_zero]
  · simp only [real_inner_smul_right, sw (o h.hs.2), mul_zero]
  · simp only [real_inner_smul_right, sw (o h.ht.2), mul_zero]

/-- The two contacts at one base are different. -/
theorem contacts_ne (hr : IsRays x) (h : LoosePair x f g p q s t) : p ≠ q ∧ s ≠ t := by
  constructor <;> rintro rfl
  · exact no_ring_of_four hr (a := f 0) (b := f 1) (c := p) (d := f 2) (fun e => h.hp.1 (Or.inl ⟨0, e⟩)) (fun e => absurd (h.f_inj e) (by decide))
      (h.f_base 0 1 (by decide)).2 h.hp.2.2 (sym0 h.hq.2.2) (h.f_base 2 0 (by decide)).2
  · exact no_ring_of_four hr (a := g 0) (b := g 1) (c := s) (d := g 2) (fun e => h.hs.1 (Or.inr ⟨0, e⟩)) (fun e => absurd (h.g_inj e) (by decide))
      (h.g_base 0 1 (by decide)).2 h.hs.2.2 (sym0 h.ht.2.2) (h.g_base 2 0 (by decide)).2

/-- The two wings of the six. -/
theorem loose_wings (h : LoosePair x f g p q s t) (hy : RealEmbeddings.Assignment x y) (hK : ∀ v, IsKRay K b (y v) ↔ v ∉ sixSet f g) :
    Wing K b (y (f 0)) (y (f 1)) (y (f 2)) (y p) (y q) ∧ Wing K b (y (g 0)) (y (g 1)) (y (g 2)) (y s) (y t) := by
  have o : ∀ {v w}, (orthGraph x).Adj v w → ⟪y v, y w⟫_ℝ = 0 := fun a => hy.orth _ _ a.1 a.2
  have nf : ∀ i, ¬IsKRay K b (y (f i)) := fun i k => (hK _).1 k (Or.inl ⟨i, rfl⟩)
  have ng : ∀ i, ¬IsKRay K b (y (g i)) := fun i k => (hK _).1 k (Or.inr ⟨i, rfl⟩)
  exact ⟨⟨hy.ne_zero _, hy.ne_zero _, hy.ne_zero _, o (h.f_base 0 1 (by decide)), o (h.f_base 0 2 (by decide)), o (h.f_base 1 2 (by decide)), (hK _).2 h.hp.1,
      (hK _).2 h.hq.1, sw (o h.hp.2), sw (o h.hq.2), nf 0, nf 1, nf 2⟩,
    ⟨hy.ne_zero _, hy.ne_zero _, hy.ne_zero _, o (h.g_base 0 1 (by decide)), o (h.g_base 0 2 (by decide)), o (h.g_base 1 2 (by decide)), (hK _).2 h.hs.1,
      (hK _).2 h.ht.1, sw (o h.hs.2), sw (o h.ht.2), ng 0, ng 1, ng 2⟩⟩

theorem loose_clean (nc : NoCollision x) (hr : IsRays x) (h : LoosePair x f g p q s t) (hy : RealEmbeddings.Assignment x y)
    (hK : ∀ v, IsKRay K b (y v) ↔ v ∉ sixSet f g) : FourAngles.Clean (y p) (y q) (y s) (y t) := by
  obtain ⟨w1, w2⟩ := loose_wings h hy hK
  obtain ⟨pq, st⟩ := contacts_ne hr h
  refine ⟨w1.dot_ne, w2.dot_ne, nc y hy _ _ pq, nc y hy _ _ st, fun F G P => ?_⟩
  have A := put_assignment h hy P.bases
  have D := fun v w vw => nc _ A v w vw
  have pf := put_f (y := y) h F G 0
  have pg := put_g (y := y) h F G 0
  have k := fun {v} hv => put_out (y := y) (f := f) (g := g) (v := v) hv F G
  have d1 := D p (f 0) fun e => h.hp.1 (Or.inl ⟨0, e.symm⟩)
  have d2 := D q (f 0) fun e => h.hq.1 (Or.inl ⟨0, e.symm⟩)
  have d3 := D s (g 0) fun e => h.hs.1 (Or.inr ⟨0, e.symm⟩)
  have d4 := D t (g 0) fun e => h.ht.1 (Or.inr ⟨0, e.symm⟩)
  rw [pf, k h.hp.1] at d1; rw [pf, k h.hq.1] at d2; rw [pg, k h.hs.1] at d3; rw [pg, k h.ht.1] at d4
  exact ⟨d1, d2, d3, d4⟩

/-- Such a pair needs thirty rays. -/
theorem LoosePair.thirty [Fintype V] (T : Thresholds) (hr : IsRays x) (h : LoosePair x f g p q s t) : 30 ≤ Fintype.card V := by
  classical
  have c1 : (sixSet f g).ncard = 6 := by
    rw [sixSet, Set.ncard_union_eq (Set.disjoint_left.2 (by rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; exact h.apart i j hj.symm)),
      ← Set.image_univ, ← Set.image_univ, Set.ncard_image_of_injective _ h.f_inj, Set.ncard_image_of_injective _ h.g_inj, Set.ncard_univ]
    simp
  have c2 : (sixSet f g).ncard + (sixSet f g)ᶜ.ncard = Fintype.card V := by rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  by_contra hn
  obtain ⟨c, hc, hp⟩ := T_zero hr T (A := (sixSet f g)ᶜ) (by omega) h.hp.1
  exact hp (h.forced c hc).1

end loose

end TwelveUnknown
