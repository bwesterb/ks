import TightFrame.Geometry
import TightFrame.Split

/-! # Main theorem -/

open scoped InnerProductSpace
open TriangleRules

namespace TightFrame

/-- Other names of the six vertices. -/
theorem Conf.relabel {t : Fin 6 → Fin 6 → Bool} {D : Fin 6 → Fin 6 → ℝ} {q : Fin 4 → Fin 3 → Pr} (h : Conf t D q) (e : Fin 6 ≃ Fin 6) :
    Conf (fun i j => t (e i) (e j)) (fun i j => D (e i) (e j)) (fun k j => (e.symm (q k j).1, e.symm (q k j).2)) where
  symm x y := h.symm _ _
  diag x := h.diag _
  sq x y := by rw [← h.sq]; exact e.sum_comp fun z => D (e x) z * D z (e y)
  ne x y := h.ne _ _
  lt x y hxy := h.lt _ _ (e.injective.ne hxy)
  tri x y z a b c := h.tri _ _ _ a b (e.injective.ne c)
  comp f hf := h.comp (fun i => e (f i)) (e.injective.comp hf)
  arcs k j := by simp only [arc, Equiv.apply_symm_apply]; exact h.arcs k j
  disj k i j hij := by
    have := h.disj k i j hij
    simp only [dis, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    simpa only [ne_eq, e.symm.injective.eq_iff] using this
  orth k i j hij := by simp only [Equiv.apply_symm_apply]; exact h.orth k i j hij
  cover a ha := by
    obtain ⟨k, j, e'⟩ := h.cover (e a.1, e a.2) ha
    exact ⟨k, j, by rw [e']; simp⟩

theorem Shape.adj_iff' (S : Shape) {x y : Fin 6} : S.adj x y = true ↔ y = S.target (x, 0) ∨ y = S.target (x, 1) := by
  rw [S.adj_iff, Fin.exists_fin_two, eq_comm, eq_comm (a := S.target (x, 1))]

/-- Section 2, first part: the arc with the smallest dot. -/
theorem Conf.not_joined {S : Shape} {D : Fin 6 → Fin 6 → ℝ} {q : Fin 4 → Fin 3 → Pr} (h : Conf S.adj D q) :
    ∃ x y z, S.adj x y = true ∧ S.adj x z = true ∧ y ≠ z ∧ S.adj y z = false ∧ S.adj z y = false := by
  obtain ⟨⟨x, i⟩, hm⟩ := Finite.exists_min fun a : Arc => D a.1 (S.target a) ^ 2
  obtain ⟨j, hj⟩ : ∃ j, S.target (x, i) ≠ S.target (x, j) := by
    fin_cases i
    exacts [⟨1, S.simple x⟩, ⟨0, (S.simple x).symm⟩]
  have t := h.tri x _ _ (S.adj_target (x, i)) (S.adj_target (x, j)) hj
  have n := h.ne x _ (S.adj_target (x, i))
  have l := h.lt x _ (S.loopless (x, j)).symm
  have less : D (S.target (x, i)) (S.target (x, j)) ^ 2 < D x (S.target (x, i)) ^ 2 := by
    rw [t, mul_pow]
    exact mul_lt_of_lt_one_right (by positivity) l
  have no : ∀ y z, D y z ^ 2 < D x (S.target (x, i)) ^ 2 → S.adj y z = false := by
    intro y z hyz
    by_contra hh
    obtain ⟨k, hk⟩ := S.adj_iff.1 (by simpa using hh)
    have := hm (y, k)
    dsimp only at this
    rw [hk] at this
    exact absurd hyz (not_lt.2 this)
  exact ⟨x, _, _, S.adj_target (x, i), S.adj_target (x, j), hj, no _ _ less, no _ _ (by rw [h.symm]; exact less)⟩

/-- Section 2: two source triples are not complementary. -/
theorem Conf.not_complementary {S : Shape} {D : Fin 6 → Fin 6 → ℝ} {q : Fin 4 → Fin 3 → Pr} (h : Conf S.adj D q) (x y : Fin 6) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ S.adj x z = false ∧ S.adj y z = false := by
  by_contra hh
  push Not at hh
  have pos : ∀ v, 0 < D v (S.target (v, 0)) * D (S.target (v, 0)) (S.target (v, 1)) * D (S.target (v, 1)) v := by
    intro v
    rw [h.tri v _ _ (S.adj_target (v, 0)) (S.adj_target (v, 1)) (S.simple v), h.symm (S.target (v, 1)) v]
    have a := h.ne v _ (S.adj_target (v, 0))
    have b := h.ne v _ (S.adj_target (v, 1))
    have : 0 < (D v (S.target (v, 0)) * D v (S.target (v, 1))) ^ 2 := by positivity
    linarith
  have sur : Function.Surjective ![x, S.target (x, 0), S.target (x, 1), y, S.target (y, 0), S.target (y, 1)] := by
    intro z
    by_cases h1 : z = x
    · exact ⟨0, h1.symm⟩
    by_cases h2 : z = y
    · exact ⟨3, h2.symm⟩
    by_cases h3 : S.adj x z = true
    · rcases S.adj_iff'.1 h3 with e | e
      exacts [⟨1, e.symm⟩, ⟨2, e.symm⟩]
    · have h4 := hh z h1 h2 (by simpa using h3)
      rcases S.adj_iff'.1 (by simpa using h4) with e | e
      exacts [⟨4, e.symm⟩, ⟨5, e.symm⟩]
  have := h.comp _ (Finite.injective_iff_surjective.2 sur)
  have p := pos x; have p' := pos y
  change D x (S.target (x, 0)) * D (S.target (x, 0)) (S.target (x, 1)) * D (S.target (x, 1)) x =
    -(D y (S.target (y, 0)) * D (S.target (y, 0)) (S.target (y, 1)) * D (S.target (y, 1)) y) at this
  linarith

theorem Shape.two (S : Shape) (x : Fin 6) : (Finset.univ.filter fun y => S.adj x y = true).card = 2 := by
  have : (Finset.univ.filter fun y => S.adj x y = true) = {S.target (x, 0), S.target (x, 1)} := by
    ext y; simp [S.adj_iff']
  rw [this, Finset.card_pair (S.simple x)]

theorem Shape.not_three (S : Shape) (y a b c : Fin 6) (ab : a < b) (bc : b < c) :
    ¬(S.adj a y = true ∧ S.adj b y = true ∧ S.adj c y = true) := by
  rintro ⟨h1, h2, h3⟩
  obtain ⟨i, hi⟩ := S.adj_iff.1 h1
  obtain ⟨j, hj⟩ := S.adj_iff.1 h2
  obtain ⟨k, hk⟩ := S.adj_iff.1 h3
  have s : ({(a, i), (b, j), (c, k)} : Finset Arc) ⊆ Finset.univ.filter fun a => S.target a = y := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> simp [hi, hj, hk]
  have := Finset.card_le_card s
  rw [S.indegree, Finset.card_eq_three.2 ⟨_, _, _, fun e => ab.ne (congrArg Prod.fst e), fun e => (ab.trans bc).ne (congrArg Prod.fst e),
    fun e => bc.ne (congrArg Prod.fst e), rfl⟩] at this
  omega

/-- **Theorem** (057zzak).  No shape has a placement on 30 different rays of real 3-space, for every orientation and every partition
of the twelve arcs into four triples. -/
theorem not_isPlacement (S : Shape) (x : Ray → E) : ¬IsPlacement S x := by
  intro hx
  have h := hx.conf
  obtain ⟨e, inj, he⟩ := orient S.adj
    (fun v => by
      by_contra hh
      obtain ⟨i, hi⟩ := S.adj_iff.1 (by simpa using hh)
      exact S.loopless (v, i) hi)
    S.two
    (fun v w hvw => by
      by_contra hh
      obtain ⟨i, rfl⟩ := S.adj_iff.1 hvw
      obtain ⟨j, hj⟩ := S.adj_iff.1 (by simpa using hh)
      exact S.no_opposite (v, i) j hj)
    S.not_three h.not_joined h.not_complementary
  have r := h.relabel (Equiv.ofBijective e (Finite.injective_iff_bijective.1 inj))
  simp only [Equiv.ofBijective_apply] at r
  rcases he with he | he
  · simp only [he] at r; exact cyc_false r
  · simp only [he] at r; exact spl_false r

end TightFrame
