import FiveMoreRays.Statement

/-! # A least counterexample can be constructed step by step (051h, sections 1 and 2) -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace FiveMoreRays

variable {Y : Type} {y : Y → E}

lemma osy {a b : Y} (h : Orth y a b) : Orth y b a := by unfold Orth at *; rwa [real_inner_comm]
lemma one' (hy : IsRays y) {a b : Y} (h : Orth y a b) : a ≠ b := ForcedOne.ne_of_orth hy h
/-- Two different rays have at most one common perpendicular. -/
lemma perp_eq (hy : IsRays y) {a b v w : Y} (hab : a ≠ b) (h1 : Orth y v a) (h2 : Orth y v b) (h3 : Orth y w a)
    (h4 : Orth y w b) : v = w := ForcedOne.perp_eq hy hab h1 h2 h3 h4

/-- A colouring in terms of three rays at a time. -/
lemma isCol_iff {S c : Set Y} : IsColouring y S c ↔ c ⊆ S ∧ (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ¬Orth y a b) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, Orth y a b → Orth y a d → Orth y b d → a ∈ c ∨ b ∈ c ∨ d ∈ c := by
  constructor
  · intro h
    refine ⟨h.subset, h.not_orth, fun a ha b hb d hd h1 h2 h3 => ?_⟩
    obtain ⟨i, hi⟩ := h.meets ![a, b, d] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | exact osy (by assumption))
      (by intro i; fin_cases i <;> assumption)
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun T hT hS => ?_⟩
    rcases h3 _ (hS 0) _ (hS 1) _ (hS 2) (hT 0 1 (by decide)) (hT 0 2 (by decide)) (hT 1 2 (by decide)) with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

/-- **Extension.**  A colouring `c` of `T` and further 1s `I` outside `T`. -/
lemma extend {T M c : Set Y} (hTM : T ⊆ M) (hc : IsColouring y T c) {I : Set Y} (hI : I ⊆ M \ T)
    (h1 : ∀ x ∈ I, ∀ t ∈ c, ¬Orth y x t) (h2 : ∀ x ∈ I, ∀ z ∈ I, x ≠ z → ¬Orth y x z)
    (h3 : ∀ a ∈ M \ T, ∀ b ∈ M, ∀ d ∈ M, Orth y a b → Orth y a d → Orth y b d → a ∈ c ∪ I ∨ b ∈ c ∪ I ∨ d ∈ c ∪ I) :
    IsColouring y M (c ∪ I) := by
  obtain ⟨k1, k2, k3⟩ := isCol_iff.1 hc
  refine isCol_iff.2 ⟨Set.union_subset (k1.trans hTM) fun x hx => (hI hx).1, ?_, ?_⟩
  · rintro a (ha | ha) b (hb | hb) hab
    · exact k2 a ha b hb hab
    · exact fun h => h1 b hb a ha (osy h)
    · exact h1 a ha b hb
    · exact h2 a ha b hb hab
  · intro a ha b hb d hd o1 o2 o3
    by_cases aT : a ∈ T
    · by_cases bT : b ∈ T
      · by_cases dT : d ∈ T
        · rcases k3 a aT b bT d dT o1 o2 o3 with h | h | h
          exacts [Or.inl (Or.inl h), Or.inr (Or.inl (Or.inl h)), Or.inr (Or.inr (Or.inl h))]
        · rcases h3 d ⟨hd, dT⟩ a ha b hb (osy o2) (osy o3) o1 with h | h | h
          exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]
      · rcases h3 b ⟨hb, bT⟩ a ha d hd (osy o1) o3 o2 with h | h | h
        exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
    · exact h3 a ⟨ha, aT⟩ b hb d hd o1 o2 o3

variable {S M : Set Y} {m : ℕ} {u : Y}

section
variable (hL : Least y S M m u) (hy : IsRays y)
include hL hy

omit hy in
/-- Every added ray lies in a base. -/
lemma Least.base {x : Y} (hx : x ∈ M \ S) : ∃ a ∈ M, ∃ b ∈ M, Orth y x a ∧ Orth y x b ∧ Orth y a b := by
  by_contra hno
  push Not at hno
  have hTM : M \ {x} ⊆ M := Set.sdiff_subset
  have hS : S ⊆ M \ {x} := fun s hs => ⟨hL.sub hs, fun h => hx.2 (h ▸ hs)⟩
  have hne : M \ {x} ≠ M := fun h => (h.ge hx.1).2 rfl
  have hfr := hL.free _ hS hTM hne
  have key : ∀ c, IsColouring y (M \ {x}) c → IsColouring y M c := by
    intro c hc
    have := extend hTM hc (I := ∅) (Set.empty_subset _) (by simp) (by simp) (by
      rintro a ⟨ha, ha'⟩ b hb d hd o1 o2 o3
      have : a = x := by by_contra h; exact ha' ⟨ha, h⟩
      subst this
      exact absurd o3 (hno b hb d hd o1 o2))
    rwa [Set.union_empty] at this
  by_cases hux : u = x
  · -- any colouring of the rest
    by_cases hemp : (M \ {x}).Nonempty
    · obtain ⟨w, hw⟩ := hemp
      obtain ⟨c, hc, -⟩ := hfr w hw
      exact (hc.subset (hux ▸ hL.stuck c (key c hc))).2 rfl
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      have : IsColouring y (M \ {x}) ∅ := isCol_iff.2 ⟨Set.empty_subset _, by simp, by simp [hemp]⟩
      exact hL.stuck ∅ (key ∅ this)
  · obtain ⟨c, hc, huc⟩ := hfr u ⟨hL.mem, hux⟩
    exact huc (hL.stuck c (key c hc))

/-- Every added ray other than `u` has at least three right angles. -/
lemma Least.three {x : Y} (hx : x ∈ M \ S) (hux : x ≠ u) : ∃ a ∈ M, ∃ b ∈ M, ∃ d ∈ M, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
    Orth y x a ∧ Orth y x b ∧ Orth y x d := by
  by_contra hno
  push Not at hno
  obtain ⟨a, ha, b, hb, o1, o2, o3⟩ := hL.base hx
  have only : ∀ d ∈ M, Orth y x d → d = a ∨ d = b := by
    intro d hd o
    by_contra h
    push Not at h
    exact hno a ha b hb d hd (one' hy o3) (Ne.symm h.1) (Ne.symm h.2) o1 o2 o
  have hTM : M \ {x} ⊆ M := Set.sdiff_subset
  have hS : S ⊆ M \ {x} := fun s hs => ⟨hL.sub hs, fun h => hx.2 (h ▸ hs)⟩
  have hne : M \ {x} ≠ M := fun h => (h.ge hx.1).2 rfl
  obtain ⟨c, hc, huc⟩ := hL.free _ hS hTM hne u ⟨hL.mem, Ne.symm hux⟩
  by_cases hab : a ∈ c ∨ b ∈ c
  · have := extend hTM hc (I := ∅) (Set.empty_subset _) (by simp) (by simp) (by
      rintro p ⟨hp, hp'⟩ q hq d hd q1 q2 q3
      have : p = x := by by_contra h; exact hp' ⟨hp, h⟩
      subst this
      have hqd := one' hy q3
      rcases only q hq q1 with h1 | h1 <;> rcases only d hd q2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hqd
      · subst h1 h2; exact hab.elim (fun h => Or.inr (Or.inl (Or.inl h))) fun h => Or.inr (Or.inr (Or.inl h))
      · subst h1 h2; exact hab.elim (fun h => Or.inr (Or.inr (Or.inl h))) fun h => Or.inr (Or.inl (Or.inl h))
      · exact absurd (h1.trans h2.symm) hqd)
    rw [Set.union_empty] at this
    exact huc (hL.stuck c this)
  · push Not at hab
    have := extend hTM hc (I := {x}) (by intro z hz; obtain rfl : z = x := hz; exact ⟨hx.1, fun h => h.2 rfl⟩) (by
      rintro _ rfl t ht o
      rcases only t (hTM (hc.subset ht)) o with rfl | rfl
      exacts [hab.1 ht, hab.2 ht]) (by rintro _ rfl _ rfl h; exact absurd rfl h) (by
      rintro p ⟨hp, hp'⟩ q hq d hd q1 q2 q3
      have : p = x := by by_contra h; exact hp' ⟨hp, h⟩
      subst this
      exact Or.inl (Or.inr rfl))
    rcases hL.stuck _ this with h | h
    exacts [huc h, hux h.symm]

end

/-! ### Graphs on four and five points -/

/-- A ring `p q r s`. -/
def ring4 {n : ℕ} (A : Fin n → Fin n → Bool) (p q r s : Fin n) : Bool := A p q && A q r && A r s && A s p

/-- The table of a graph on five points. -/
def tab (a b c d e f g h i j : Bool) (p q : Fin 5) : Bool :=
  match p.1, q.1 with
  | 0, 1 => a | 1, 0 => a | 0, 2 => b | 2, 0 => b | 0, 3 => c | 3, 0 => c | 0, 4 => d | 4, 0 => d
  | 1, 2 => e | 2, 1 => e | 1, 3 => f | 3, 1 => f | 1, 4 => g | 4, 1 => g
  | 2, 3 => h | 3, 2 => h | 2, 4 => i | 4, 2 => i | 3, 4 => j | 4, 3 => j
  | _, _ => false

/-- The table of a graph on four points. -/
def tab4 (a b c e f h : Bool) (p q : Fin 4) : Bool :=
  match p.1, q.1 with
  | 0, 1 => a | 1, 0 => a | 0, 2 => b | 2, 0 => b | 0, 3 => c | 3, 0 => c
  | 1, 2 => e | 2, 1 => e | 1, 3 => f | 3, 1 => f | 2, 3 => h | 3, 2 => h
  | _, _ => false

/-- The point `p` has two neighbours. -/
def two' {n : ℕ} (A : Fin n → Fin n → Bool) (p : Fin n) : Bool := 2 ≤ ((List.finRange n).map fun q => (A p q).toNat).sum

/-- No ring of four; all points except perhaps `v` have two neighbours. -/
def ok5 (A : Fin 5 → Fin 5 → Bool) (v : Fin 5) : Bool :=
  !ring4 A 0 1 2 3 && !ring4 A 0 1 3 2 && !ring4 A 0 2 1 3 && !ring4 A 0 1 2 4 && !ring4 A 0 1 4 2 && !ring4 A 0 2 1 4 &&
  !ring4 A 0 1 3 4 && !ring4 A 0 1 4 3 && !ring4 A 0 3 1 4 && !ring4 A 0 2 3 4 && !ring4 A 0 2 4 3 && !ring4 A 0 3 2 4 &&
  !ring4 A 1 2 3 4 && !ring4 A 1 2 4 3 && !ring4 A 1 3 2 4 && (List.finRange 5).all fun p => p == v || two' A p

/-- The three pictures on five points: a triangle 0, 1, 2 with the path 2, 3, 4 that ends in `v`; two triangles with the
centre 0; a ring. -/
def pic5 (A : Fin 5 → Fin 5 → Bool) (v : Fin 5) (p : Fin 5 → Fin 5) (k : Fin 3) : Bool :=
  let B := fun i j => A (p i) (p j)
  match k.1 with
  | 0 => B 0 1 && B 0 2 && B 1 2 && B 2 3 && B 3 4 && !B 0 3 && !B 0 4 && !B 1 3 && !B 1 4 && !B 2 4 && p 4 == v
  | 1 => B 0 1 && B 0 2 && B 1 2 && B 0 3 && B 0 4 && B 3 4 && !B 1 3 && !B 1 4 && !B 2 3 && !B 2 4
  | _ => B 0 1 && B 1 2 && B 2 3 && B 3 4 && B 4 0 && !B 0 2 && !B 0 3 && !B 1 3 && !B 1 4 && !B 2 4

/-- The orders of five points. -/
def orders : List (List (Fin 5)) := 
  [[0, 1, 2, 3, 4], [0, 1, 2, 4, 3], [0, 1, 3, 2, 4], [0, 1, 3, 4, 2], [0, 1, 4, 2, 3], [0, 1, 4, 3, 2], [0,
  2, 1, 3, 4], [0, 2, 1, 4, 3], [0, 2, 3, 1, 4], [0, 2, 3, 4, 1], [0, 2, 4, 1, 3], [0, 2, 4, 3, 1], [0, 3, 1,
  2, 4], [0, 3, 1, 4, 2], [0, 3, 2, 1, 4], [0, 3, 2, 4, 1], [0, 3, 4, 1, 2], [0, 3, 4, 2, 1], [0, 4, 1, 2, 3],
  [0, 4, 1, 3, 2], [0, 4, 2, 1, 3], [0, 4, 2, 3, 1], [0, 4, 3, 1, 2], [0, 4, 3, 2, 1], [1, 0, 2, 3, 4], [1, 0,
  2, 4, 3], [1, 0, 3, 2, 4], [1, 0, 3, 4, 2], [1, 0, 4, 2, 3], [1, 0, 4, 3, 2], [1, 2, 0, 3, 4], [1, 2, 0, 4,
  3], [1, 2, 3, 0, 4], [1, 2, 3, 4, 0], [1, 2, 4, 0, 3], [1, 2, 4, 3, 0], [1, 3, 0, 2, 4], [1, 3, 0, 4, 2],
  [1, 3, 2, 0, 4], [1, 3, 2, 4, 0], [1, 3, 4, 0, 2], [1, 3, 4, 2, 0], [1, 4, 0, 2, 3], [1, 4, 0, 3, 2], [1, 4,
  2, 0, 3], [1, 4, 2, 3, 0], [1, 4, 3, 0, 2], [1, 4, 3, 2, 0], [2, 0, 1, 3, 4], [2, 0, 1, 4, 3], [2, 0, 3, 1,
  4], [2, 0, 3, 4, 1], [2, 0, 4, 1, 3], [2, 0, 4, 3, 1], [2, 1, 0, 3, 4], [2, 1, 0, 4, 3], [2, 1, 3, 0, 4],
  [2, 1, 3, 4, 0], [2, 1, 4, 0, 3], [2, 1, 4, 3, 0], [2, 3, 0, 1, 4], [2, 3, 0, 4, 1], [2, 3, 1, 0, 4], [2, 3,
  1, 4, 0], [2, 3, 4, 0, 1], [2, 3, 4, 1, 0], [2, 4, 0, 1, 3], [2, 4, 0, 3, 1], [2, 4, 1, 0, 3], [2, 4, 1, 3,
  0], [2, 4, 3, 0, 1], [2, 4, 3, 1, 0], [3, 0, 1, 2, 4], [3, 0, 1, 4, 2], [3, 0, 2, 1, 4], [3, 0, 2, 4, 1],
  [3, 0, 4, 1, 2], [3, 0, 4, 2, 1], [3, 1, 0, 2, 4], [3, 1, 0, 4, 2], [3, 1, 2, 0, 4], [3, 1, 2, 4, 0], [3, 1,
  4, 0, 2], [3, 1, 4, 2, 0], [3, 2, 0, 1, 4], [3, 2, 0, 4, 1], [3, 2, 1, 0, 4], [3, 2, 1, 4, 0], [3, 2, 4, 0,
  1], [3, 2, 4, 1, 0], [3, 4, 0, 1, 2], [3, 4, 0, 2, 1], [3, 4, 1, 0, 2], [3, 4, 1, 2, 0], [3, 4, 2, 0, 1],
  [3, 4, 2, 1, 0], [4, 0, 1, 2, 3], [4, 0, 1, 3, 2], [4, 0, 2, 1, 3], [4, 0, 2, 3, 1], [4, 0, 3, 1, 2], [4, 0,
  3, 2, 1], [4, 1, 0, 2, 3], [4, 1, 0, 3, 2], [4, 1, 2, 0, 3], [4, 1, 2, 3, 0], [4, 1, 3, 0, 2], [4, 1, 3, 2,
  0], [4, 2, 0, 1, 3], [4, 2, 0, 3, 1], [4, 2, 1, 0, 3], [4, 2, 1, 3, 0], [4, 2, 3, 0, 1], [4, 2, 3, 1, 0],
  [4, 3, 0, 1, 2], [4, 3, 0, 2, 1], [4, 3, 1, 0, 2], [4, 3, 1, 2, 0], [4, 3, 2, 0, 1], [4, 3, 2, 1, 0]]

/-- The table of all graphs on five points. -/
theorem pictures : ∀ a b c d e f g h i j : Bool, ∀ v : Fin 5, ok5 (tab a b c d e f g h i j) v = true →
    ∃ p ∈ orders, ∃ k, pic5 (tab a b c d e f g h i j) v (fun i => p.getD i 0) k = true := by decide +kernel

theorem orders_inj : ∀ p ∈ orders, (∀ i j : Fin 5, p.getD i 0 = p.getD j 0 → i = j) := by decide +kernel

/-- On four points only a triangle with one more ray `v` at its corner 2. -/
def pic4 (A : Fin 4 → Fin 4 → Bool) (v : Fin 4) (p : Fin 4 → Fin 4) : Bool :=
  let B := fun i j => A (p i) (p j)
  B 0 1 && B 0 2 && B 1 2 && B 2 3 && !B 0 3 && !B 1 3 && p 3 == v

def orders4 : List (List (Fin 4)) := 
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1], [1, 0, 2, 3], [1, 0, 3,
  2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0], [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1,
  3, 0], [2, 3, 0, 1], [2, 3, 1, 0], [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3,
  2, 1, 0]]

theorem pictures4 : ∀ a b c e f h : Bool, ∀ v : Fin 4, !ring4 (tab4 a b c e f h) 0 1 2 3 && !ring4 (tab4 a b c e f h) 0 1 3 2 &&
    !ring4 (tab4 a b c e f h) 0 2 1 3 && ((List.finRange 4).all fun p => p == v || two' (tab4 a b c e f h) p) &&
    (List.finRange 4).any (tab4 a b c e f h v) = true →
    ∃ p ∈ orders4, pic4 (tab4 a b c e f h) v (fun i => p.getD i 0) = true := by decide +kernel

theorem orders4_inj : ∀ p ∈ orders4, (∀ i j : Fin 4, p.getD i 0 = p.getD j 0 → i = j) := by decide +kernel

/-! ### No ray can be constructed -/

section
variable {T : Set Y} (hy : IsRays y) (hTM : T ⊆ M) (hno : ∀ r ∈ M \ T, ¬Constructible y T r)
include hy hno

omit hy in
/-- Two rays of `T` at a right angle to the same outside ray are equal. -/
lemma tn {x s t : Y} (hx : x ∈ M \ T) (hs : s ∈ T) (ht : t ∈ T) (o : Orth y x s) (o' : Orth y x t) : s = t := by
  by_contra h; exact hno x hx ⟨s, hs, t, ht, h, o, o'⟩

include hTM

/-- **Extension when no ray can be constructed.**  Every base that meets `M \ T` contains a right angle `p, q` outside `T`. -/
lemma extendR {c I : Set Y} (hc : IsColouring y T c) (hI : I ⊆ M \ T) (h1 : ∀ x ∈ I, ∀ t ∈ c, ¬Orth y x t)
    (h2 : ∀ x ∈ I, ∀ z ∈ I, x ≠ z → ¬Orth y x z)
    (h3 : ∀ p ∈ M \ T, ∀ q ∈ M \ T, Orth y p q → p ∈ I ∨ q ∈ I ∨ (∃ w ∈ M \ T, Orth y w p ∧ Orth y w q ∧ w ∈ I) ∨
      ((∀ w ∈ M \ T, ¬(Orth y w p ∧ Orth y w q)) ∧ ∀ h ∈ T, Orth y p h → Orth y q h → h ∈ c)) :
    IsColouring y M (c ∪ I) := by
  have key : ∀ p ∈ M \ T, ∀ q ∈ M \ T, ∀ d ∈ M, Orth y p q → Orth y p d → Orth y q d →
      p ∈ c ∪ I ∨ q ∈ c ∪ I ∨ d ∈ c ∪ I := by
    intro p hp q hq d hd o1 o2 o3
    rcases h3 p hp q hq o1 with h | h | ⟨w, -, w1, w2, h⟩ | ⟨h, h'⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl (Or.inr h))
    · have : d = w := perp_eq hy (one' hy o1) (osy o2) (osy o3) w1 w2
      exact Or.inr (Or.inr (Or.inr (this ▸ h)))
    · by_cases dT : d ∈ T
      · exact Or.inr (Or.inr (Or.inl (h' d dT o2 o3)))
      · exact absurd ⟨osy o2, osy o3⟩ (h d ⟨hd, dT⟩)
  refine extend hTM hc hI h1 h2 fun a ha b hb d hd o1 o2 o3 => ?_
  by_cases bT : b ∈ T
  · by_cases dT : d ∈ T
    · exact absurd (tn hno ha bT dT o1 o2) (one' hy o3)
    · rcases key a ha d ⟨hd, dT⟩ b hb o2 o1 (osy o3) with h | h | h
      exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]
  · exact key a ha b ⟨hb, bT⟩ d hd o1 o2 o3

end

/-- No ring of four right angles, in the form used here. -/
lemma nr (hy : IsRays y) {a b c d : Y} (ac : a ≠ c) (bd : b ≠ d) (h1 : Orth y a b) (h2 : Orth y b c) (h3 : Orth y c d)
    (h4 : Orth y d a) : False := bd (perp_eq hy ac (osy h1) h2 h4 (osy h3))

section
variable {T : Set Y} (hL : Least y S M m u) (hy : IsRays y) (hST : S ⊆ T) (hTM : T ⊆ M)
  (hno : ∀ r ∈ M \ T, ¬Constructible y T r)
include hL hy hST hTM hno

omit hTM in
/-- Every ray of `M \ T` except `u` has two neighbours in `M \ T`. -/
lemma Least.two {x : Y} (hx : x ∈ M \ T) (hux : x ≠ u) :
    ∃ p ∈ M \ T, ∃ q ∈ M \ T, p ≠ q ∧ Orth y x p ∧ Orth y x q := by
  obtain ⟨a, ha, b, hb, d, hd, ab, ad, bd, o1, o2, o3⟩ := hL.three hy ⟨hx.1, fun h => hx.2 (hST h)⟩ hux
  by_cases aT : a ∈ T
  · have bT : b ∉ T := fun h => ab (tn hno hx aT h o1 o2)
    have dT : d ∉ T := fun h => ad (tn hno hx aT h o1 o3)
    exact ⟨b, ⟨hb, bT⟩, d, ⟨hd, dT⟩, bd, o2, o3⟩
  · by_cases bT : b ∈ T
    · have dT : d ∉ T := fun h => bd (tn hno hx bT h o2 o3)
      exact ⟨a, ⟨ha, aT⟩, d, ⟨hd, dT⟩, ad, o1, o3⟩
    · exact ⟨a, ⟨ha, aT⟩, b, ⟨hb, bT⟩, ab, o1, o2⟩

/-- Three rays left: impossible. -/
theorem Least.not_three (hS : S.Nonempty) (h3 : (M \ T).ncard = 3) (hf : EveryZero y T) (hp : FewPartners y T) : False := by
  obtain ⟨x0, x1, x2, n01, n02, n12, hR⟩ := Set.ncard_eq_three.1 h3
  have hT := hS.mono hST
  have m0 : x0 ∈ M \ T := by rw [hR]; simp
  have m1 : x1 ∈ M \ T := by rw [hR]; simp
  have m2 : x2 ∈ M \ T := by rw [hR]; simp
  have hall : ∀ x ∈ M \ T, x ≠ u → ∀ z ∈ M \ T, z ≠ x → Orth y x z := by
    intro x hx hxu z hz hzx
    obtain ⟨p, hp, q, hq, pq, o1, o2⟩ := hL.two hy hST hno hx hxu
    have e1 := one' hy o1
    have e2 := one' hy o2
    rw [hR] at hx hz hp hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hz hp hq
    have : z = p ∨ z = q := by
      rcases hx with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl <;> simp_all
    rcases this with rfl | rfl <;> assumption
  have tri : ∀ x ∈ M \ T, ∀ z ∈ M \ T, x ≠ z → Orth y x z := by
    intro x hx z hz hxz
    by_cases h : x = u
    · exact osy (hall z hz (fun h' => hxz (h.trans h'.symm)) x hx hxz)
    · exact hall x hx h z hz hxz.symm
  have third : ∀ x ∈ M \ T, ∀ p ∈ M \ T, ∀ q ∈ M \ T, p ≠ q → p = x ∨ q = x ∨ (x ≠ p ∧ x ≠ q) := by tauto
  -- one of the three rays, with its neighbour in `T` at 0, can be 1
  have good : ∀ x ∈ M \ T, x ≠ u → ∀ c, IsColouring y T c → u ∉ c → (∀ t ∈ c, ¬Orth y x t) → False := by
    intro x hx hxu c hc huc h1
    have := extendR hy hTM hno hc (I := {x}) (by rintro _ rfl; exact hx) (by rintro _ rfl; exact h1)
      (by rintro _ rfl _ rfl h; exact absurd rfl h) (by
        intro p hp q hq o
        by_cases e1 : p = x
        · exact Or.inl e1
        by_cases e2 : q = x
        · exact Or.inr (Or.inl e2)
        exact Or.inr (Or.inr (Or.inl ⟨x, hx, tri x hx p hp (Ne.symm e1), tri x hx q hq (Ne.symm e2), rfl⟩)))
    rcases hL.stuck _ this with h | h
    exacts [huc h, hxu h.symm]
  by_cases uT : u ∈ T
  · have hne : ∀ x ∈ M \ T, x ≠ u := fun x hx h => hx.2 (h ▸ uT)
    by_cases hh : ∀ x ∈ M \ T, ∃ t ∈ T, Orth y x t
    · obtain ⟨t0, a0, b0⟩ := hh x0 m0
      obtain ⟨t1, a1, b1⟩ := hh x1 m1
      obtain ⟨t2, a2, b2⟩ := hh x2 m2
      have dis : ∀ x ∈ M \ T, ∀ z ∈ M \ T, ∀ w ∈ M \ T, x ≠ z → x ≠ w → z ≠ w → ∀ s ∈ T, ∀ t ∈ T, Orth y x s → Orth y z t →
          s ≠ t := by
        rintro x hx z hz w hw e1 e2 e3 s hs t - o1 o2 rfl
        exact nr hy (a := x) (b := s) (c := z) (d := w) e1 (fun h => hw.2 (h ▸ hs)) o1 (osy o2) (tri z hz w hw e3)
          (tri w hw x hx e2.symm)
      obtain ⟨c, hc, huc, h⟩ := hp u uT t0 a0 t1 a1 t2 a2 (dis x0 m0 x1 m1 x2 m2 n01 n02 n12 _ a0 _ a1 b0 b1)
        (dis x0 m0 x2 m2 x1 m1 n02 n01 n12.symm _ a0 _ a2 b0 b2) (dis x1 m1 x2 m2 x0 m0 n12 n01.symm n02.symm _ a1 _ a2 b1 b2)
      have fin : ∀ x ∈ M \ T, ∀ t ∈ T, Orth y x t → t ∉ c → False := fun x hx t ht o htc =>
        good x hx (hne x hx) c hc huc fun s hs os => htc (tn hno hx (hc.subset hs) ht os o ▸ hs)
      rcases h with h | h | h
      exacts [fin x0 m0 t0 a0 b0 h, fin x1 m1 t1 a1 b1 h, fin x2 m2 t2 a2 b2 h]
    · push Not at hh
      obtain ⟨x, hx, h⟩ := hh
      obtain ⟨c, hc, huc⟩ := hf u uT
      exact good x hx (hne x hx) c hc huc fun t ht => h t (hc.subset ht)
  · obtain ⟨x, hx, hxu⟩ : ∃ x ∈ M \ T, x ≠ u := by
      by_cases h : x0 = u
      · exact ⟨x1, m1, fun h' => n01 (h.trans h'.symm)⟩
      · exact ⟨x0, m0, h⟩
    by_cases hh : ∃ t ∈ T, Orth y x t
    · obtain ⟨t, ht, o⟩ := hh
      obtain ⟨c, hc, htc⟩ := hf t ht
      exact good x hx hxu c hc (fun h => uT (hc.subset h)) fun s hs os => htc (tn hno hx (hc.subset hs) ht os o ▸ hs)
    · push Not at hh
      obtain ⟨t, ht⟩ := hT
      obtain ⟨c, hc, -⟩ := hf t ht
      exact good x hx hxu c hc (fun h => uT (hc.subset h)) fun s hs => hh s (hc.subset hs)

end

end FiveMoreRays
