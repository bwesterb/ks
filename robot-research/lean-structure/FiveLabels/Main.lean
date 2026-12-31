import FiveLabels.Bridge
import FiveLabels.Angles

/-!
# The pattern at five square classes (081c)

`x : V → E` is a critical Kochen-Specker system with rational squared cosines whose turns have exactly five square classes.
No hypothesis stands for an outside result.
-/

open scoped InnerProductSpace
open TriangleRules CosineField FiveClasses

namespace FiveLabels

variable {V : Type}

/-! ### Parts and indices of whole-number rays -/

section
variable (z : V → Fin 3 → ℤ) (h : ∀ v, ∃ i, z v i % 2 = 1)

theorem part8 (v : V) : ((par8 z h).A v ↔ normSq (z v) % 8 = 1) ∧ ((par8 z h).B v ↔ normSq (z v) % 8 = 5) ∧
    ((par8 z h).C v ↔ normSq (z v) % 8 = 2) ∧ ((par8 z h).D v ↔ normSq (z v) % 8 = 6) ∧ ((par8 z h).W v ↔ normSq (z v) % 8 = 3) := by
  have t : (((par8 z h).t v : ℕ) : ℤ) = normSq (z v) % 4 := par_t z h v
  have e : (par8 z h).e v = decide (normSq (z v) % 8 = 1 ∨ normSq (z v) % 8 = 2) := rfl
  have n := norm8 (h v)
  parts
  rw [e, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem ix_spec : ∀ a b c : ZMod 4, ty a b c = 1 ∨ ty a b c = 2 → ∀ j, j ≠ ix a b c →
    odd4 (![a, b, c] j) ≠ odd4 (![a, b, c] (ix a b c)) := by decide +kernel

theorem index_spec (v : V) (ht : (par8 z h).t v = 1 ∨ (par8 z h).t v = 2) : HasIndex (z v) ((par8 z h).i v) := by
  intro j hj
  have o : ∀ n : ℤ, odd4 (n : ZMod 4) = decide (n % 2 = 1) := fun n => by
    have := val4 n
    unfold odd4; rw [decide_eq_decide]; omega
  have s : ∀ i, (![(z v 0 : ZMod 4), (z v 1 : ZMod 4), (z v 2 : ZMod 4)] : Fin 3 → ZMod 4) i = ((z v i : ℤ) : ZMod 4) := by
    intro i; fin_cases i <;> rfl
  have k := ix_spec (z v 0) (z v 1) (z v 2) ht j hj
  rw [s, s, o, o] at k
  change (z v j - z v (ix (z v 0) (z v 1) (z v 2))) % 2 = 1
  rw [ne_eq, decide_eq_decide] at k
  omega

end

theorem sos_nat {a : ℕ} (ha : a ≠ 0) (h : Sos (cls a)) : ∃ s t : ℚ, (a : ℚ) = s ^ 2 + t ^ 2 := by
  obtain ⟨s, t, h0, h1⟩ := h
  have a0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  obtain ⟨r, hr⟩ := (cls_eq a0 h0).1 h1.symm
  refine ⟨r * s / (s ^ 2 + t ^ 2), r * t / (s ^ 2 + t ^ 2), ?_⟩
  field_simp
  linear_combination hr

/-! ### 081c, sections 1 and 2 -/

/-- **081c, the pattern**: exactly five labels. -/
theorem pattern {x : V → E} (hx : RayCritical x) (hr : RationalSquaredCosines x) (h5 : (turnClasses x).encard = 5) :
    ∃ a c d b, Pattern x a c d b := by
  classical
  obtain ⟨z, hz⟩ := exists_wholeCoordinates hx.1 hr
  have := hx.finite
  have : Fintype V := Fintype.ofFinite V
  have T := tightR hx hz
  set P := par8 z hz.1 with hP
  have e5 := encard_labels hx hz
  rw [h5, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.encard_coe_eq_coe_finsetCard] at e5
  obtain ⟨a', c', d', b', F⟩ := P.five_parts T (Finset.univ.image (L z)) (fun v => Finset.mem_image_of_mem _ (Finset.mem_univ v))
    (by have : (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) := rfl
        rw [this] at e5; exact_mod_cast e5.ge)
  have hi := fun v s => hasLabel_iff hx hz v s
  obtain ⟨vb, hvb⟩ := F.exB; obtain ⟨vc, hvc⟩ := F.exC; obtain ⟨vd, hvd⟩ := F.exD; obtain ⟨vw, hvw⟩ := F.exW
  obtain ⟨a, ha⟩ := exists_label hx hz vb
  obtain ⟨c, hc⟩ := exists_label hx hz vc
  obtain ⟨d, hd⟩ := exists_label hx hz vd
  obtain ⟨b, hb⟩ := exists_label hx hz vw
  rw [hi] at ha hc hd hb
  have p8 := part8 z hz.1
  have na := norm_label hz ha.1 ha.2; have nc := norm_label hz hc.1 hc.2
  have nd := norm_label hz hd.1 hd.2; have nb := norm_label hz hb.1 hb.2
  have ea : cls a = a' := ha.2.trans (F.hB vb hvb)
  have ec : cls c = c' := hc.2.trans (F.hC vc hvc)
  have ed : cls d = d' := hd.2.trans (F.hD vd hvd)
  have eb : cls b = b' := hb.2.trans (F.hW vw hvw)
  have lA : ∀ v, P.A v → HasLabel x v 1 := fun v h => (hi _ _).2 ⟨squarefree_one, by rw [Nat.cast_one, cls_one]; exact (F.hA v h).symm⟩
  have lB : ∀ v, P.B v → HasLabel x v a := fun v h => (hi _ _).2 ⟨ha.1, ea.trans (F.hB v h).symm⟩
  have lC : ∀ v, P.C v → HasLabel x v c := fun v h => (hi _ _).2 ⟨hc.1, ec.trans (F.hC v h).symm⟩
  have lD : ∀ v, P.D v → HasLabel x v d := fun v h => (hi _ _).2 ⟨hd.1, ed.trans (F.hD v h).symm⟩
  have lW : ∀ v, P.W v → HasLabel x v b := fun v h => (hi _ _).2 ⟨hb.1, eb.trans (F.hW v h).symm⟩
  have O := orth_iff hz
  have base : ∀ {u v w}, B 1 1 (rv (z u)) (rv (z v)) = 0 → B 1 1 (rv (z u)) (rv (z w)) = 0 → B 1 1 (rv (z v)) (rv (z w)) = 0 →
      IsBase x u v w := fun a b c => ⟨(O _ _).1 a, (O _ _).1 b, (O _ _).1 c⟩
  have q0 : ∀ {n : ℕ}, Squarefree n → (n : ℚ) ≠ 0 := fun h => by exact_mod_cast h.ne_zero
  refine ⟨a, c, d, b, ?_, fun v => ?_, ?_, ?_, ?_, ?_, ?_, sos_nat ha.1.ne_zero (by rw [ea]; exact F.sosa T),
    sos_nat hc.1.ne_zero (by rw [ec]; exact F.sosc T.nocol), ?_, ?_, ?_, ?_, ?_⟩
  · ext s
    rw [mem_turnClasses]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv⟩
      rcases P.parts v with k | k | k | k | k
      · exact Or.inl (label_unique hx hz hv (lA v k))
      · exact Or.inr (Or.inl (label_unique hx hz hv (lB v k)))
      · exact Or.inr (Or.inr (Or.inl (label_unique hx hz hv (lC v k))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (label_unique hx hz hv (lD v k)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (label_unique hx hz hv (lW v k)))))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · obtain ⟨v, hv⟩ := F.exA; exact ⟨v, lA v hv⟩
      · exact ⟨vb, lB _ hvb⟩
      · exact ⟨vc, lC _ hvc⟩
      · exact ⟨vd, lD _ hvd⟩
      · exact ⟨vw, lW _ hvw⟩
  · obtain ⟨s, hs⟩ := exists_label hx hz v
    exact ⟨s, hs, fun t ht => label_unique hx hz ht hs⟩
  · have := (p8 vb).2.1.1 hvb; omega
  · have := (p8 vc).2.2.1.1 hvc; omega
  · have := (p8 vd).2.2.2.1.1 hvd; omega
  · have := (p8 vw).2.2.2.2.1 hvw; omega
  · have m := F.prod T.nocol
    rw [← ec, ← ed, ← eb, ← cls_mul (q0 hc.1) (q0 hd.1), eq_comm] at m
    have cd := mul_ne_zero (q0 hc.1) (q0 hd.1)
    obtain ⟨r, hr⟩ := (cls_eq (q0 hb.1) cd).1 m
    have b0 := q0 hb.1
    have r0 : r ≠ 0 := by rintro rfl; exact mul_ne_zero b0 cd (by simpa using hr)
    refine ⟨r / b, div_ne_zero r0 b0, ?_⟩
    have : (c * d : ℚ) = b * (r / b) ^ 2 := by rw [div_pow, ← hr]; field_simp
    exact_mod_cast this
  · rintro x' y' w' ⟨h1, h2, h3⟩
    obtain ⟨u, v, w, hs, -, -, -, k⟩ := F.types ((O _ _).2 h1) ((O _ _).2 h2) ((O _ _).2 h3)
    refine ⟨u, v, w, hs, ?_⟩
    rcases k with k | k | k | k
    · exact Or.inl ⟨lA _ k.1, lA _ k.2.1, lA _ k.2.2⟩
    · exact Or.inr (Or.inl ⟨lA _ k.1, lB _ k.2.1, lB _ k.2.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨lA _ k.1, lC _ k.2.1, lC _ k.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨lW _ k.1, lC _ k.2.1, lD _ k.2.2⟩))
  · obtain ⟨u, v, w, h1, h2, h3, k⟩ := F.exABB T
    exact ⟨u, v, w, base h1 h2 h3, lA _ k.1, lB _ k.2.1, lB _ k.2.2⟩
  · obtain ⟨u, v, w, h1, h2, h3, k1, k2, k3, -⟩ := F.exACC T.nocol 0
    exact ⟨u, v, w, base h1 h2 h3, lA _ k1, lC _ k2, lC _ k3⟩
  · obtain ⟨u, v, w, h1, h2, h3, k1, k2, k3, -⟩ := P.exWCD T.nocol 0
    exact ⟨u, v, w, base h1 h2 h3, lW _ k1, lC _ k2, lD _ k3⟩
  · obtain ⟨v, w, h1, k1, k2, -⟩ := F.edge T 0
    refine ⟨v, w, (O _ _).1 h1, lB _ k1, lD _ k2, fun u hu => F.edge_outside h1 k1 k2 (z := u) ?_ ?_⟩
    · rw [B_comm]; exact (O _ _).2 hu.uv
    · rw [B_comm]; exact (O _ _).2 hu.uw

/-! ### The same facts with coordinates -/

section
variable {x : V → E} (hx : RayCritical x) {z : V → Fin 3 → ℤ} (hz : WholeCoordinates x z) {a c d b : ℕ} (hp : Pattern x a c d b)
include hx hz hp

/-- **The table of 081c**: the squared length and the label of a ray agree modulo 8, and the label modulo 4 is the number of
odd coordinates: one for the labels `1`, `a`, two for `c`, `d`, three for `b`. -/
theorem table {v : V} {s : ℕ} (h : HasLabel x v s) :
    normSq (z v) % 8 = s % 8 ∧ z v 0 % 2 + z v 1 % 2 + z v 2 % 2 = s % 4 ∧
    ((s = 1 ∧ (par8 z hz.1).A v) ∨ (s = a ∧ (par8 z hz.1).B v) ∨ (s = c ∧ (par8 z hz.1).C v) ∨ (s = d ∧ (par8 z hz.1).D v) ∨
      (s = b ∧ (par8 z hz.1).W v)) := by
  have m : s ∈ turnClasses x := mem_turnClasses.2 ⟨v, h⟩
  have k := (hasLabel_iff hx hz v s).1 h
  have n := norm_label hz k.1 k.2
  have n4 := (norm8 (hz.1 v)).1
  have p8 := part8 z hz.1 v
  have a8 := hp.a8; have c8 := hp.c8; have d8 := hp.d8; have b8 := hp.b8
  rw [hp.labels] at m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m
  refine ⟨n, by clear m; omega, ?_⟩
  clear n4
  rcases m with h | h | h | h | h
  · exact Or.inl ⟨h, p8.1.2 (by rw [n, h]; rfl)⟩
  · exact Or.inr (Or.inl ⟨h, p8.2.1.2 (by rw [n, h]; omega)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, p8.2.2.1.2 (by rw [n, h]; omega)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, p8.2.2.2.1.2 (by rw [n, h]; omega)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, p8.2.2.2.2.2 (by rw [n, h]; omega)⟩)))

theorem label_of (v : V) : ((par8 z hz.1).A v → HasLabel x v 1) ∧ ((par8 z hz.1).B v → HasLabel x v a) ∧
    ((par8 z hz.1).C v → HasLabel x v c) ∧ ((par8 z hz.1).D v → HasLabel x v d) ∧ ((par8 z hz.1).W v → HasLabel x v b) := by
  obtain ⟨s, hs⟩ := exists_label hx hz v
  have t := (table hx hz hp hs).2.2
  parts
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> rcases t with ⟨rfl, t⟩ | ⟨rfl, t⟩ | ⟨rfl, t⟩ | ⟨rfl, t⟩ | ⟨rfl, t⟩ <;>
    first | exact hs | (exfalso; grind)

/-- The pattern in terms of parts. -/
theorem five : Five (par8 z hz.1) (cls a) (cls c) (cls d) (cls b) := by
  have l := label_of hx hz hp
  have g : ∀ {v s}, HasLabel x v s → L z v = cls s := fun h => ((hasLabel_iff hx hz _ _).1 h).2.symm
  have ex : ∀ s, s ∈ turnClasses x → ∃ v, HasLabel x v s := fun s h => mem_turnClasses.1 h
  rw [hp.labels] at ex
  have a8 := hp.a8; have c8 := hp.c8; have d8 := hp.d8; have b8 := hp.b8
  refine ⟨fun v h => (g ((l v).1 h)).trans (by rw [Nat.cast_one, cls_one]), fun v h => g ((l v).2.1 h),
    fun v h => g ((l v).2.2.1 h), fun v h => g ((l v).2.2.2.1 h), fun v h => g ((l v).2.2.2.2 h), ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := ex 1 (by simp)
    have := (table hx hz hp hv).2.2; exact ⟨v, by rcases this with h | h | h | h | h <;> first | exact h.2 | omega⟩
  · obtain ⟨v, hv⟩ := ex a (by simp)
    have := (table hx hz hp hv).2.2; exact ⟨v, by rcases this with h | h | h | h | h <;> first | omega | exact h.2⟩
  · obtain ⟨v, hv⟩ := ex c (by simp)
    have := (table hx hz hp hv).2.2; exact ⟨v, by rcases this with h | h | h | h | h <;> first | omega | exact h.2⟩
  · obtain ⟨v, hv⟩ := ex d (by simp)
    have := (table hx hz hp hv).2.2; exact ⟨v, by rcases this with h | h | h | h | h <;> first | omega | exact h.2⟩
  · obtain ⟨v, hv⟩ := ex b (by simp)
    have := (table hx hz hp hv).2.2; exact ⟨v, by rcases this with h | h | h | h | h <;> first | omega | exact h.2⟩

theorem mkBase {u v w : V} (h1 : B 1 1 (rv (z u)) (rv (z v)) = 0) (h2 : B 1 1 (rv (z u)) (rv (z w)) = 0)
    (h3 : B 1 1 (rv (z v)) (rv (z w)) = 0) : IsBase x u v w :=
  ⟨(orth_iff hz _ _).1 h1, (orth_iff hz _ _).1 h2, (orth_iff hz _ _).1 h3⟩

/-- **For every index `i` a WCD base** with index `i` at its two rays of even squared length. -/
theorem wcd_index (i : Fin 3) : ∃ u v w, IsBase x u v w ∧ Labels x u v w b c d ∧ HasIndex (z v) i ∧ HasIndex (z w) i := by
  obtain ⟨u, v, w, h1, h2, h3, k1, k2, k3, i1, i2⟩ := (par8 z hz.1).exWCD (tightR hx hz).nocol i
  have l := label_of hx hz hp
  have s1 := index_spec z hz.1 v (Or.inr k2.1); have s2 := index_spec z hz.1 w (Or.inr k3.1)
  rw [i1] at s1; rw [i2] at s2
  exact ⟨u, v, w, mkBase hx hz hp h1 h2 h3, ⟨(l u).2.2.2.2 k1, (l v).2.2.1 k2, (l w).2.2.2.1 k3⟩, s1, s2⟩

/-- **For every index `i` a right angle of type BD outside all bases**, both rays with index `i`. -/
theorem bd_index (i : Fin 3) : ∃ v w, ExtraRightAngle x v w a d ∧ HasIndex (z v) i ∧ HasIndex (z w) i := by
  have F := five hx hz hp
  obtain ⟨v, w, h1, k1, k2, i1, i2⟩ := F.edge (tightR hx hz) i
  have l := label_of hx hz hp
  have s1 := index_spec z hz.1 v (Or.inl k1.1); have s2 := index_spec z hz.1 w (Or.inr k2.1)
  rw [i1] at s1; rw [i2] at s2
  refine ⟨v, w, ⟨(orth_iff hz _ _).1 h1, (l v).2.1 k1, (l w).2.2.2.1 k2, fun u hu => F.edge_outside h1 k1 k2 (z := u) ?_ ?_⟩, s1, s2⟩
  · rw [B_comm]; exact (orth_iff hz _ _).2 hu.uv
  · rw [B_comm]; exact (orth_iff hz _ _).2 hu.uw

/-- **At least two indices occur at ACC bases** (all three rays of such a base have the same index). -/
theorem acc_index : ∃ i j, i ≠ j ∧ ∀ k, k = i ∨ k = j → ∃ u v w, IsBase x u v w ∧ Labels x u v w 1 c c ∧ HasIndex (z u) k ∧
    HasIndex (z v) k ∧ HasIndex (z w) k := by
  have F := five hx hz hp
  have l := label_of hx hz hp
  have go : ∀ i, ∃ k, k ≠ i ∧ ∃ u v w, IsBase x u v w ∧ Labels x u v w 1 c c ∧ HasIndex (z u) k ∧ HasIndex (z v) k ∧ HasIndex (z w) k := by
    intro i
    obtain ⟨u, v, w, h1, h2, h3, k1, k2, k3, i1, i2, i3⟩ := F.exACC (tightR hx hz).nocol i
    have s1 := index_spec z hz.1 u (Or.inl k1.1); have s2 := index_spec z hz.1 v (Or.inr k2.1)
    have s3 := index_spec z hz.1 w (Or.inr k3.1)
    rw [i2] at s2; rw [i3] at s3
    exact ⟨_, i1, u, v, w, mkBase hx hz hp h1 h2 h3, ⟨(l u).1 k1, (l v).2.2.1 k2, (l w).2.2.1 k3⟩, s1, s2, s3⟩
  obtain ⟨i, -, hi⟩ := go 0
  obtain ⟨j, ji, hj⟩ := go i
  exact ⟨i, j, ji.symm, fun k hk => by rcases hk with rfl | rfl <;> assumption⟩

end

/-! ### 081c, section 3 -/

theorem Joined.symm {x : V → E} {r s : ℕ} (h : Joined x r s) : Joined x s r := by
  obtain ⟨v, y, z, a, b, c, d, e⟩ := h; exact ⟨v, z, y, a, c, b, e, d⟩

section
variable {x : V → E} (hx : RayCritical x) (hr : RationalSquaredCosines x) {a c d b : ℕ} (hp : Pattern x a c d b)
include hx hr hp

/-- **081c, section 3**: the graph on the labels `1, a, c` is connected: none of the three is isolated. -/
theorem connected : (Joined x 1 a ∨ Joined x 1 c) ∧ (Joined x a 1 ∨ Joined x a c) ∧ (Joined x c 1 ∨ Joined x c a) := by
  obtain ⟨z, hz⟩ := exists_wholeCoordinates hx.1 hr
  have F := five hx hz hp
  have hn := (tightR hx hz).nocol
  have l := label_of hx hz hp
  have O := orth_iff hz
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨v, y, w, h1, h2, h3, h4, h5⟩ := F.join1 hn
    exact h5.imp (fun h => ⟨v, y, w, (l v).1 h1, (O _ _).1 h2, (O _ _).1 h3, (l y).1 h4, (l w).2.1 h⟩)
      (fun h => ⟨v, y, w, (l v).1 h1, (O _ _).1 h2, (O _ _).1 h3, (l y).1 h4, (l w).2.2.1 h⟩)
  · obtain ⟨v, y, w, h1, h2, h3, h4, h5⟩ := F.joina hn
    exact h5.imp (fun h => ⟨v, y, w, (l v).1 h1, (O _ _).1 h2, (O _ _).1 h3, (l y).2.1 h4, (l w).1 h⟩)
      (fun h => ⟨v, y, w, (l v).1 h1, (O _ _).1 h2, (O _ _).1 h3, (l y).2.1 h4, (l w).2.2.1 h⟩)
  · obtain ⟨v, y, w, h1, h2, h3, h4, h5⟩ := F.joinc hn
    exact h5.imp (fun h => ⟨v, y, w, (l v).1 h1, (O _ _).1 h2, (O _ _).1 h3, (l y).2.2.1 h4, (l w).1 h⟩)
      (fun h => ⟨v, y, w, (l v).1 h1, (O _ _).1 h2, (O _ _).1 h3, (l y).2.2.1 h4, (l w).2.1 h⟩)

/-- Different labels at a common neighbour of label 1: a turn, whose squared cosine has the class of the product. -/
theorem joined_turn {r s : ℕ} (h : Joined x r s) (hrs : r ≠ s) : ∃ v y z, IsTurn x v y z ∧ HasLabel x v 1 ∧
    Ang 1 (turnAngle x y z) (cls r * cls s) := by
  obtain ⟨z, hz⟩ := exists_wholeCoordinates hx.1 hr
  obtain ⟨v, y, w, hv, vy, vw, hy, hw⟩ := h
  have hi := fun v s => hasLabel_iff hx hz v s
  have hv' := (hi _ _).1 hv; have hy' := (hi _ _).1 hy; have hw' := (hi _ _).1 hw
  have O := orth_iff hz
  have ne : ∀ v, rv (z v) ≠ 0 := fun v => rv_ne (hz.1 v)
  have ht : IsTurn x v y w := by
    refine ⟨vy, vw, fun e => hrs (label_unique hx hz hy (e ▸ hw)), fun yw => hrs ?_⟩
    have m := lab_base one_pos one_pos (ne v) (ne y) (ne w) ((O _ _).2 vy) ((O _ _).2 vw) ((O _ _).2 yw)
    refine sqf_inj hy'.1 hw'.1 ?_
    rw [hy'.2, hw'.2]
    change L z v * L z y = L z w at m
    rw [← hv'.2, Nat.cast_one, cls_one, one_mul] at m; exact m
  obtain ⟨k, M⟩ := hz.model
  obtain ⟨t, t0, h1, h2⟩ := M.tan_class hx.1 ht
  have hc := M.cosSq_eq y w
  rw [← cos_angle_sq] at hc
  have := (M.cos_class ht hc).2
  refine ⟨v, y, w, ht, hv, ?_⟩
  have a := ang_of one_pos t0 h1 hc (by rw [h2]; have := hv'.2; rw [Nat.cast_one] at this; exact this)
  rw [this] at a; rw [hy'.2, hw'.2]; exact a

/-- The three classes `a`, `c`, `a c` are different, nontrivial. -/
theorem classes : (cls a : G) ≠ 1 ∧ (cls c : G) ≠ 1 ∧ (cls a : G) ≠ cls c ∧ (cls a : G) ≠ cls 2 := by
  obtain ⟨z, hz⟩ := exists_wholeCoordinates hx.1 hr
  have F := five hx hz hp
  obtain ⟨h1, h2, h3, -⟩ := F.distinct
  refine ⟨h1, h2, h3, fun e => ?_⟩
  obtain ⟨v, hv⟩ := F.exB
  have := (par8 z hz.1).two v ((F.hB v hv).trans e)
  have := hv.1; omega

/-- Two turns at label 1 whose squared cosines have different classes among `a`, `c`, `a c`. -/
theorem two_turns : ∃ v y z v' y' z' g h, IsTurn x v y z ∧ HasLabel x v 1 ∧ Ang 1 (turnAngle x y z) g ∧ IsTurn x v' y' z' ∧ HasLabel x v' 1 ∧
    Ang 1 (turnAngle x y' z') h ∧ g ≠ h ∧ (g = cls a ∨ g = cls c ∨ g = cls a * cls c) ∧ (h = cls a ∨ h = cls c ∨ h = cls a * cls c) := by
  have a8 := hp.a8; have c8 := hp.c8
  obtain ⟨a1, c1, ac, -⟩ := classes hx hr hp
  have t1a : Joined x 1 a → _ := fun h => joined_turn hx hr hp h (by omega)
  have t1c : Joined x 1 c → _ := fun h => joined_turn hx hr hp h (by omega)
  have tac : Joined x a c → _ := fun h => joined_turn hx hr hp h (by omega)
  rw [Nat.cast_one, cls_one, one_mul] at t1a t1c
  have C := connected hx hr hp
  have s1 : Joined x a 1 → Joined x 1 a := Joined.symm
  have s2 : Joined x c 1 → Joined x 1 c := Joined.symm
  have s3 : Joined x c a → Joined x a c := Joined.symm
  have n1 : (cls a : G) ≠ cls a * cls c := fun e => c1 (mul_eq_left.1 e.symm)
  have n2 : (cls c : G) ≠ cls a * cls c := fun e => a1 (mul_eq_right.1 e.symm)
  by_cases j1 : Joined x 1 a
  · obtain ⟨v, y, z, h1, h2, h3⟩ := t1a j1
    by_cases j2 : Joined x 1 c
    · obtain ⟨v', y', z', h1', h2', h3'⟩ := t1c j2
      exact ⟨v, y, z, v', y', z', _, _, h1, h2, h3, h1', h2', h3', ac, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · obtain ⟨v', y', z', h1', h2', h3'⟩ := tac (C.2.2.elim (fun k => (j2 (s2 k)).elim) s3)
      exact ⟨v, y, z, v', y', z', _, _, h1, h2, h3, h1', h2', h3', n1, Or.inl rfl, Or.inr (Or.inr rfl)⟩
  · obtain ⟨v, y, z, h1, h2, h3⟩ := t1c (C.1.resolve_left j1)
    obtain ⟨v', y', z', h1', h2', h3'⟩ := tac (C.2.1.resolve_left fun k => j1 (s1 k))
    exact ⟨v, y, z, v', y', z', _, _, h1, h2, h3, h1', h2', h3', n2, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩

/-! ### 081c, section 4 -/

/-- **There are irrational turns at label 1.** -/
theorem irrational_at_one : 1 ∈ irrationalTurnClasses x := by
  obtain ⟨z, hz⟩ := exists_wholeCoordinates hx.1 hr
  obtain ⟨a1, c1, ac, -⟩ := classes hx hr hp
  obtain ⟨v, y, w, v', y', w', g, h, t, l, A, t', l', A', gh, hg, hh⟩ := two_turns hx hr hp
  have nt : ∀ g : G, (g = cls a ∨ g = cls c ∨ g = cls a * cls c) → g ≠ 1 := by
    rintro g (rfl | rfl | rfl)
    exacts [a1, c1, fun e => ac (eq_of_mul e)]
  have mem : ∀ {v y w}, IsTurn x v y w → HasLabel x v 1 → ¬RationalAngle (turnAngle x y w) → 1 ∈ irrationalTurnClasses x :=
    fun t l n => ⟨squarefree_one, _, _, _, t, n, (turn_label hx hz t squarefree_one).2 l⟩
  by_cases r : RationalAngle (turnAngle x y w)
  · by_cases r' : RationalAngle (turnAngle x y' w')
    · exact (gh (((A.rational r).resolve_left (nt g hg)).1.trans ((A'.rational r').resolve_left (nt h hh)).1.symm)).elim
    · exact mem t' l' r'
  · exact mem t l r

/-- **081c, section 4**: if the turns at label 1 span at most one dimension modulo `π`, then `c` is 2 or `2a`, and an integer
combination of two turns at label 1 is `π/4` up to a multiple of `π/2`. -/
theorem rank_one (h1 : turnRankAt x 1 ≤ 1) : (c = 2 ∨ c = 2 * a) ∧
    ∃ v y z v' y' z', IsTurn x v y z ∧ HasLabel x v 1 ∧ IsTurn x v' y' z' ∧ HasLabel x v' 1 ∧
      ∃ m n k : ℤ, m * turnAngle x y z + n * turnAngle x y' z' = Real.pi / 4 + k * (Real.pi / 2) := by
  obtain ⟨z, hz⟩ := exists_wholeCoordinates hx.1 hr
  obtain ⟨a1, c1, ac, a2⟩ := classes hx hr hp
  obtain ⟨v, y, w, v', y', w', g, h, t, l, A, t', l', A', gh, hg, hh⟩ := two_turns hx hr hp
  have nt : ∀ g : G, (g = cls a ∨ g = cls c ∨ g = cls a * cls c) → g ≠ 1 := by
    rintro g (rfl | rfl | rfl)
    exacts [a1, c1, fun e => ac (eq_of_mul e)]
  have dep : ¬LinearIndependent ℚ ![(Submodule.span ℚ {Real.pi}).mkQ (turnAngle x y w), (Submodule.span ℚ {Real.pi}).mkQ (turnAngle x y' w')] := by
    intro li
    have r := rank_span li
    rw [Cardinal.mk_range_eq _ li.injective, Cardinal.mk_fin] at r
    have le : Module.rank ℚ (Submodule.span ℚ (Set.range ![(Submodule.span ℚ {Real.pi}).mkQ (turnAngle x y w),
        (Submodule.span ℚ {Real.pi}).mkQ (turnAngle x y' w')])) ≤ turnRankAt x 1 := by
      refine Submodule.rank_mono (Submodule.span_mono ?_)
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨_, ⟨v, y, w, t, by exact_mod_cast (turn_label hx hz t squarefree_one).2 l, rfl⟩, rfl⟩
      · exact ⟨_, ⟨v', y', w', t', by exact_mod_cast (turn_label hx hz t' squarefree_one).2 l', rfl⟩, rfl⟩
    rw [r] at le
    have := le.trans h1
    exact absurd (by exact_mod_cast this : 2 ≤ 1) (by decide)
  obtain ⟨m, n, ⟨-, two⟩, q⟩ := dependent A A' (nt g hg) (nt h hh) gh dep
  refine ⟨?_, v, y, w, v', y', w', t, l, t', l', m, n, q⟩
  -- the class of 2 is one of `a`, `c`, `a c`
  have key : (cls 2 : G) = cls a ∨ cls 2 = cls c ∨ cls 2 = cls a * cls c := by
    have e1 : (cls a : G) * (cls a * cls c) = cls c := mul_cancel _ _
    have e2 : (cls c : G) * (cls a * cls c) = cls a := by rw [mul_left_comm, self_mul, mul_one]
    have e3 : (cls c : G) * cls a = cls a * cls c := mul_comm _ _
    have e4 : (cls a * cls c : G) * cls a = cls c := by rw [mul_comm, e1]
    have e5 : (cls a * cls c : G) * cls c = cls a := by rw [mul_comm, e2]
    rcases hg with rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl <;>
      (try simp only [e1, e2, e3, e4, e5] at two) <;> first | exact (gh rfl).elim | tauto
  have hs : ∀ s, s ∈ turnClasses x → Squarefree s := fun s h => h.1
  have sa := hs a (by rw [hp.labels]; simp)
  have sc := hs c (by rw [hp.labels]; simp)
  have s2 : Squarefree 2 := Nat.prime_two.prime.squarefree
  rcases key with e | e | e
  · exact (a2 e.symm).elim
  · exact Or.inl (sqf_inj sc s2 (by rw [← e]; rfl))
  · right
    have a8 := hp.a8
    have s2a : Squarefree (2 * a) := (Nat.squarefree_mul (by
      rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 (by omega))).2 ⟨s2, sa⟩
    refine sqf_inj sc s2a ?_
    push_cast
    rw [cls_mul two_ne_zero (by exact_mod_cast sa.ne_zero), e, mul_right_comm, self_mul, one_mul]

end

end FiveLabels
