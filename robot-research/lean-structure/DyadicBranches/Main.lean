import DyadicBranches.Bits
import DyadicBranches.Local

/-!
# A dyadic tree must branch at a frame (math-model 111b)

READ THIS.  `System`, `Colour`; `degree_three`, `three_branches`, `link_alternative`, `all_one`, `four_marked`.
-/

open Finset FrameTree
namespace DyadicBranches
variable {K : Type} [Field K] {v : K → ℝ}

/-- **The ray system**: unit vectors `x a`, frames `F t` (bases, and right angles completed by a third axis) that contain every pair at a right angle.
`L` is a field that contains the squared cosines of the frame slots. -/
structure System (L : Subfield K) {V T : Type} (x : V → Fin 3 → K) (F : T → Fin 3 → Fin 3 → K) : Prop where
  unit : ∀ a, ip (x a) (x a) = 1
  frame : ∀ t, IsFrame (F t)
  real : ∀ s t i j, Genuine (F s i) (F t j)
  cover : ∀ a b, ip (x a) (x b) = 0 → ∃ t, Uses (F t) (x a) ∧ Uses (F t) (x b)
  sq : ∀ s t i j, ip (F s i) (F t j) ^ 2 ∈ L

/-- **A Kochen-Specker labelling**: never two at a right angle, at least one (so exactly one) in every base. -/
def Colour {V : Type} (x : V → Fin 3 → K) (f : V → Prop) : Prop :=
  (∀ a b, ip (x a) (x b) = 0 → ¬ (f a ∧ f b)) ∧ ∀ a b c, ip (x a) (x b) = 0 → ip (x a) (x c) = 0 → ip (x b) (x c) = 0 → f a ∨ f b ∨ f c

theorem ip_neg_right (x y : Fin 3 → K) : ip x (-y) = -ip x y := by unfold ip; simp only [Pi.neg_apply]; ring
theorem ip_neg_left (x y : Fin 3 → K) : ip (-x) y = -ip x y := by unfold ip; simp only [Pi.neg_apply]; ring

section
variable (hv : IsVal v) (two : (2 : K) ≠ 0) {I : K} (hI : I ^ 2 = -1) {L : Subfield K} (res : Two v L)
variable {V T : Type} {x : V → Fin 3 → K} {F : T → Fin 3 → Fin 3 → K} (H : System L x F)

omit [Field K] in
theorem uses_genuine [Field K] {x : V → Fin 3 → K} {L : Subfield K} {F : T → Fin 3 → Fin 3 → K} (H : System L x F) {a : V} {s : T} (h : Uses (F s) (x a)) (t : T) (i : Fin 3) : Genuine (x a) (F t i) := by
  obtain ⟨j, e | e⟩ := h
  · rw [e]; exact H.real s t j i
  · rw [e]; intro q; rw [ip_neg_left, neg_sq] at q
    rcases H.real s t j i q with h | h
    · right; rw [h]
    · left; rw [h, neg_neg]
theorem uses_sq (H : System L x F) {a : V} {s : T} (h : Uses (F s) (x a)) (t : T) (i : Fin 3) : ip (x a) (F t i) ^ 2 ∈ L := by
  obtain ⟨j, e | e⟩ := h
  · rw [e]; exact H.sq s t j i
  · rw [e, ip_neg_left, neg_sq]; exact H.sq s t j i

include hv two hI res H

/-- The label of a ray used at the point of the frame `F t`: exactly one direction. -/
theorem one_label {t s : T} {p : Pt v} (A : At I (F t) p) (B : At I (F s) p) {a : V} (h : Uses (F s) (x a)) :
    ∃ i, One v (ip (x a) (F t i) ^ 2) ∧ ∀ j, One v (ip (x a) (F t j) ^ 2) → j = i := by
  have g := (integral_at_frame hv two hI (H.frame t) A (H.unit a) (uses_genuine H h t)).1 (uses_mem hv two hI B h)
  obtain ⟨k, e⟩ := id h
  obtain ⟨l, kl⟩ := exists_ne k
  have o : ip (x a) (F s l) = 0 := by
    have := (H.frame s).2 k l (Ne.symm kl)
    rcases e with e | e <;> rw [e]; exacts [this, by rw [ip_neg_left, this, neg_zero]]
  have g' := (integral_at_frame hv two hI (H.frame t) A ((H.frame s).1 l) (fun i => H.real s t l i)).1 (B l)
  have n := (labels_perp hv res (H.frame t) (H.unit a) ((H.frame s).1 l) o (uses_sq H h t) (H.sq s t l) g g').1
  rcases label hv res (H.frame t) (H.unit a) (uses_sq H h t) g with ⟨i, i1, i2⟩ | q
  · exact ⟨i, i1, fun j hj => by by_contra ne; exact not_both hv (i2 j ne) hj⟩
  · exact absurd q n

/-- Two rays at a right angle, used at the same point, have different labels. -/
theorem labels_ne {t s s' : T} {p : Pt v} (A : At I (F t) p) (B : At I (F s) p) (B' : At I (F s') p) {a b : V} (h : Uses (F s) (x a)) (h' : Uses (F s') (x b)) (o : ip (x a) (x b) = 0) {i : Fin 3}
    (ia : One v (ip (x a) (F t i) ^ 2)) (ib : One v (ip (x b) (F t i) ^ 2)) : False :=
  (labels_perp hv res (H.frame t) (H.unit a) (H.unit b) o (uses_sq H h t) (uses_sq H h' t)
    ((integral_at_frame hv two hI (H.frame t) A (H.unit a) (uses_genuine H h t)).1 (uses_mem hv two hI B h))
    ((integral_at_frame hv two hI (H.frame t) A (H.unit b) (uses_genuine H h' t)).1 (uses_mem hv two hI B' h'))).2 i ia ib

variable {P : T → Pt v} (hP : ∀ t, At I (F t) (P t))
include hP

theorem at_zero {s t : T} (z : d (P s) (P t) = 0) : At I (F s) (P t) := fun i => S_zero hv two hI ((H.frame s).1 i) (hP s i) z

omit hv two hI res H hP in
/-- `s` and `t` are frames at the same point; `a` is used at the point of `t`. -/
def UsedAt (P : T → Pt v) (x : V → Fin 3 → K) (F : T → Fin 3 → Fin 3 → K) (a : V) (t : T) : Prop := ∃ s, d (P t) (P s) = 0 ∧ Uses (F s) (x a)

/-- **Colouring from a choice of directions.**  `i t` depends on the point of `t` only through `rep`. -/
theorem colour_of (rep : T → T) (r0 : ∀ t, d (P (rep t)) (P t) = 0) (r1 : ∀ s t, d (P s) (P t) = 0 → rep s = rep t) (i : T → Fin 3)
    (cons : ∀ a s t, Uses (F s) (x a) → Uses (F t) (x a) → rep s ≠ rep t → (One v (ip (x a) (F (rep s) (i (rep s))) ^ 2) ↔ One v (ip (x a) (F (rep t) (i (rep t))) ^ 2))) : ∃ f, Colour x f := by
  have At' : ∀ t, At I (F t) (P (rep t)) := fun t => at_zero hv two hI res H hP (by rw [d_comm hv]; exact r0 t)
  let f : V → Prop := fun a => ∃ t, Uses (F t) (x a) ∧ One v (ip (x a) (F (rep t) (i (rep t))) ^ 2)
  have fe : ∀ a t, Uses (F t) (x a) → (f a ↔ One v (ip (x a) (F (rep t) (i (rep t))) ^ 2)) := fun a t h => by
    refine ⟨fun ⟨s, h', o⟩ => ?_, fun o => ⟨t, h, o⟩⟩
    by_cases e : rep s = rep t
    · rwa [e] at o
    · exact (cons a s t h' h e).1 o
  refine ⟨f, fun a b o ⟨fa, fb⟩ => ?_, fun a b c ab ac bc => ?_⟩
  · obtain ⟨t, ha, hb⟩ := H.cover a b o
    exact labels_ne hv two hI res H (hP (rep t)) (At' t) (At' t) ha hb o ((fe a t ha).1 fa) ((fe b t hb).1 fb)
  · obtain ⟨t, ha, hb⟩ := H.cover a b ab
    -- the third ray is the third slot
    have hc : Uses (F t) (x c) := by
      obtain ⟨s, -, hc⟩ := H.cover a c ac
      obtain ⟨k, ek⟩ := id ha; obtain ⟨l, el⟩ := id hb
      have kl : k ≠ l := fun e => by
        subst e
        have u := (H.frame t).1 k
        have n : ip (x a) (x b) ^ 2 = 1 := by
          rcases ek with ek | ek <;> rcases el with el | el <;> rw [ek, el] <;> simp only [ip_neg_left, ip_neg_right, neg_neg, neg_sq, u, one_pow]
        rw [ab] at n; norm_num at n
      have ck : ip (x c) (F t k) = 0 := by
        have := ac; rw [ip_comm] at this
        rcases ek with ek | ek <;> rw [ek] at this; exacts [this, by rwa [ip_neg_right, neg_eq_zero] at this]
      have cl : ip (x c) (F t l) = 0 := by
        have := bc; rw [ip_comm] at this
        rcases el with el | el <;> rw [el] at this; exacts [this, by rwa [ip_neg_right, neg_eq_zero] at this]
      obtain ⟨m, mk, ml⟩ : ∃ m : Fin 3, m ≠ k ∧ m ≠ l := (by decide : ∀ k l : Fin 3, k ≠ l → ∃ m : Fin 3, m ≠ k ∧ m ≠ l) k l kl
      have s3 := parseval (H.frame t) (x c) (x c)
      rw [H.unit c, sum_eq_single m (fun j _ jm => by
        have : j = k ∨ j = l := by clear s3 ck cl ek el; revert j k l m; decide
        rcases this with e | e <;> rw [e]; exacts [by rw [ck, mul_zero], by rw [cl, mul_zero]]) (fun h => absurd (mem_univ m) h)] at s3
      exact ⟨m, uses_genuine H hc t m (by rw [pow_two]; exact s3.symm)⟩
    rw [fe a t ha, fe b t hb, fe c t hc]
    obtain ⟨la, a1, -⟩ := one_label hv two hI res H (hP (rep t)) (At' t) ha
    obtain ⟨lb, b1, -⟩ := one_label hv two hI res H (hP (rep t)) (At' t) hb
    obtain ⟨lc, c1, -⟩ := one_label hv two hI res H (hP (rep t)) (At' t) hc
    have n1 : la ≠ lb := fun e => labels_ne hv two hI res H (hP (rep t)) (At' t) (At' t) ha hb ab a1 (by rw [e]; exact b1)
    have n2 : la ≠ lc := fun e => labels_ne hv two hI res H (hP (rep t)) (At' t) (At' t) ha hc ac a1 (by rw [e]; exact c1)
    have n3 : lb ≠ lc := fun e => labels_ne hv two hI res H (hP (rep t)) (At' t) (At' t) hb hc bc b1 (by rw [e]; exact c1)
    have cov : ∀ p q r m : Fin 3, p ≠ q → p ≠ r → q ≠ r → m = p ∨ m = q ∨ m = r := by decide
    rcases cov la lb lc (i (rep t)) n1 n2 n3 with e | e | e <;> rw [e]
    exacts [Or.inl a1, Or.inr (Or.inl b1), Or.inr (Or.inr c1)]

/-- The direction of another marked point. -/
theorem dir_exists {s t : T} (pos : 0 < d (P s) (P t)) : ∃ i, Along I (F s i) (P s) (P t) :=
  along_exists hv res two hI (H.frame s) (H.frame t) (H.real s t) (H.sq s t) (hP s) (hP t) pos

/-- **The degree is at most three**: of four marked points different from `t`, two lie in the same branch at `t`. -/
theorem degree_three (t : T) (g : Fin 4 → T) (pos : ∀ k, 0 < d (P t) (P (g k))) : ∃ k l, k ≠ l ∧ d (P (g k)) (P (g l)) < d (P t) (P (g k)) + d (P t) (P (g l)) := by
  choose i hi using fun k => dir_exists hv two hI res H hP (pos k)
  obtain ⟨k, l, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simp)
  refine ⟨k, l, ne, lt_of_le_of_ne ?_ fun h => along_split hv res two hI (H.frame t) (hP t) (hi k) (by rw [e]; exact hi l) ?_⟩
  · rw [d_comm hv (P t) (P (g k))]; exact d_tri hv _ _ _
  · rw [h, d_comm hv (P t) (P (g k))]

/-- A ray used at `t` and at `s` has at `t` the label of the direction towards `s`. -/
theorem label_dir {s t : T} {a : V} (ta : P t ∈ S v I (x a)) (sa : P s ∈ S v I (x a)) {i : Fin 3} (h : Along I (F t i) (P t) (P s)) : One v (ip (x a) (F t i) ^ 2) :=
  one_along hv two hI ((small_two hv res).resolve_left two) ((H.frame t).1 i) (H.unit a) (hP t i) h ta sa

/-- Points in different directions have `t` between them. -/
theorem between {s r t : T} {i j : Fin 3} (h : Along I (F t i) (P t) (P s)) (k : Along I (F t j) (P t) (P r)) (ne : i ≠ j) : d (P s) (P r) = d (P t) (P s) + d (P t) (P r) := by
  by_contra n
  refine ne (along_one hv two hI (H.frame t) (hP t) (along_same hv two hI ((H.frame t).1 i) (hP t i) h fun e => n ?_) k)
  rw [← e, d_comm hv (P s) (P t)]

omit hv two hI res H hP in
/-- **A link at `t`**: a ray `a` that occurs in frames in two different branches at `t`. -/
def Link (P : T → Pt v) (x : V → Fin 3 → K) (F : T → Fin 3 → Fin 3 → K) (t g h : T) (a : V) : Prop :=
  0 < d (P t) (P g) ∧ 0 < d (P t) (P h) ∧ d (P g) (P h) = d (P t) (P g) + d (P t) (P h) ∧ UsedAt P x F a g ∧ UsedAt P x F a h

/-- **A linking ray** reduces to `(1,1,1)` in the frame, and is never used at that point. -/
theorem all_one {t g h : T} {a : V} (k : Link P x F t g h a) : (∀ i, One v (ip (x a) (F t i) ^ 2)) ∧ ∀ s, d (P t) (P s) = 0 → ¬ Uses (F s) (x a) := by
  obtain ⟨g0, h0, b, ⟨sg, zg, ug⟩, sh, zh, uh⟩ := k
  have gS := uses_mem hv two hI (at_zero hv two hI res H hP (s := sg) (t := g) (by rw [d_comm hv]; exact zg)) ug
  have hS := uses_mem hv two hI (at_zero hv two hI res H hP (s := sh) (t := h) (by rw [d_comm hv]; exact zh)) uh
  have ta : P t ∈ S v I (x a) := S_convex hv two hI (H.unit a) gS hS (by rw [b, d_comm hv (P g)])
  obtain ⟨i, hi⟩ := dir_exists hv two hI res H hP g0
  obtain ⟨j, hj⟩ := dir_exists hv two hI res H hP h0
  have ij : i ≠ j := fun e => along_split hv res two hI (H.frame t) (hP t) hi (by rw [e]; exact hj) (by rw [b, d_comm hv (P g)])
  have oi := label_dir hv two hI res H hP ta gS hi
  have oj := label_dir hv two hI res H hP ta hS hj
  have all : ∀ i, One v (ip (x a) (F t i) ^ 2) := by
    rcases label hv res (H.frame t) (H.unit a) (uses_sq H ug t) ((integral_at_frame hv two hI (H.frame t) (hP t) (H.unit a) (uses_genuine H ug t)).1 ta) with ⟨l, -, c⟩ | q
    · exfalso; exact ij ((by by_contra n; exact not_both hv (c i n) oi : i = l).trans (by by_contra n; exact not_both hv (c j (Ne.symm n)) oj : l = j))
    · exact q
  refine ⟨all, fun s z us => ?_⟩
  obtain ⟨l, -, c⟩ := one_label hv two hI res H (t := t) (s := s) (hP t) (at_zero hv two hI res H hP (by rw [d_comm hv]; exact z)) us
  exact ij ((c i (all i)).trans (c j (all j)).symm)

omit two hI res H hP in
/-- One frame for every point. -/
theorem exists_rep (P : T → Pt v) : ∃ rep : T → T, (∀ t, d (P (rep t)) (P t) = 0) ∧ ∀ s t, d (P s) (P t) = 0 → rep s = rep t := by
  let R : Setoid T := ⟨fun s t => d (P s) (P t) = 0, ⟨fun _ => d_self _, fun h => by rw [d_comm hv]; exact h, fun {a b c} h k => le_antisymm (by have := d_tri hv (P a) (P b) (P c); linarith) (d_nonneg _ _)⟩⟩
  exact ⟨fun t => (Quotient.mk R t).out, fun t => Quotient.mk_out (s := R) t, fun s t h => congrArg Quotient.out (Quotient.sound (s := R) h)⟩

/-- **Three branches.**  If the system has no labelling, some marked point `t` has frames `g 0, g 1, g 2` in three different branches, each sharing a ray with a frame at `t`.  In particular there are four marked points. -/
theorem three_branches (un : ¬ ∃ f, Colour x f) : ∃ (t : T) (g : Fin 3 → T) (a : Fin 3 → V), (∀ i, 0 < d (P t) (P (g i))) ∧ (∀ i j, i ≠ j → d (P (g i)) (P (g j)) = d (P t) (P (g i)) + d (P t) (P (g j))) ∧
    ∀ i, Uses (F (g i)) (x (a i)) ∧ UsedAt P x F (a i) t := by
  obtain ⟨rep, r0, r1⟩ := exists_rep hv P
  by_contra no
  have At' : ∀ t, At I (F t) (P (rep t)) := fun t => at_zero hv two hI res H hP (by rw [d_comm hv]; exact r0 t)
  have free : ∀ t, ∃ i, ∀ a s s', rep s = t → Uses (F s) (x a) → Uses (F s') (x a) → rep s' ≠ t → ¬ One v (ip (x a) (F t i) ^ 2) := fun t => by
    by_contra h
    have h : ∀ i, ∃ a s s', rep s = t ∧ Uses (F s) (x a) ∧ Uses (F s') (x a) ∧ rep s' ≠ t ∧ One v (ip (x a) (F t i) ^ 2) := fun i => by
      by_contra k; refine h ⟨i, fun a s s' h1 h2 h3 h4 h5 => k ⟨a, s, s', h1, h2, h3, h4, h5⟩⟩
    choose a s s' h1 h2 h3 h4 h5 using h
    have rt : rep t = t := by have := r1 _ _ (r0 (s 0)); rwa [h1 0] at this
    have pos : ∀ i, 0 < d (P t) (P (s' i)) := fun i => lt_of_le_of_ne (d_nonneg _ _) fun e => h4 i (by rw [← r1 _ _ e.symm, rt])
    have ts : ∀ i, d (P t) (P (s i)) = 0 := fun i => by have := r0 (s i); rwa [h1 i] at this
    have al : ∀ i, Along I (F t i) (P t) (P (s' i)) := fun i => by
      obtain ⟨j, hj⟩ := dir_exists hv two hI res H hP (pos i)
      have At2 : At I (F (s i)) (P t) := by have := At' (s i); rwa [h1 i] at this
      have o := label_dir hv two hI res H hP (uses_mem hv two hI At2 (h2 i)) (uses_mem hv two hI (hP (s' i)) (h3 i)) hj
      obtain ⟨l, -, c⟩ := one_label hv two hI res H (t := t) (hP t) At2 (h2 i)
      have e := (c i (h5 i)).trans (c j o).symm
      rw [← e] at hj; exact hj
    exact no ⟨t, s', a, pos, fun i j ij => between hv two hI res H hP (al i) (al j) ij, fun i => ⟨h3 i, s i, ts i, h2 i⟩⟩
  choose i hi using free
  exact un (colour_of hv two hI res H hP rep r0 r1 i fun a s t hs ht ne => iff_of_false (hi _ a s t rfl hs ht (Ne.symm ne)) (hi _ a t s rfl ht hs ne))

omit two hI res H hP in
theorem d_congr {p p' q q' : Pt v} (h : d p p' = 0) (k : d q q' = 0) : d p q = d p' q' := by
  have := d_tri hv p p' q; have := d_tri hv p' q' q; have := d_tri hv p' p q'; have := d_tri hv p q q'
  have := d_comm hv p' p; have := d_comm hv q' q; linarith

/-- **The link alternative.**  If the system has no labelling, then either the links at some marked point connect all three branches, or there are links at two different marked points. -/
theorem link_alternative [Finite T] (un : ¬ ∃ f, Colour x f) : (∃ t, ∀ i, ∃ g h a, Link P x F t g h a ∧ Along I (F t i) (P t) (P g)) ∨
    ∃ t t', 0 < d (P t) (P t') ∧ (∃ g h a, Link P x F t g h a) ∧ ∃ g h a, Link P x F t' g h a := by
  classical
  obtain ⟨rep, r0, r1⟩ := exists_rep hv P
  by_contra no
  rw [not_or] at no
  obtain ⟨no1, no2⟩ := no
  have idem : ∀ t, rep (rep t) = rep t := fun t => r1 _ _ (r0 t)
  have At' : ∀ t, At I (F t) (P (rep t)) := fun t => at_zero hv two hI res H hP (by rw [d_comm hv]; exact r0 t)
  let M := {t : T // rep t = t}
  have pos : ∀ {m n : M}, m ≠ n → 0 < d (P m.1) (P n.1) := fun {m n} h => lt_of_le_of_ne (d_nonneg _ _) fun e => h (Subtype.ext (by rw [← m.2, ← n.2]; exact r1 _ _ e.symm))
  let dr : M → M → Fin 3 := fun m n => if h : 0 < d (P m.1) (P n.1) then (dir_exists hv two hI res H hP h).choose else 0
  have drs : ∀ {m n : M}, m ≠ n → Along I (F m.1 (dr m n)) (P m.1) (P n.1) := fun {m n} h => by
    simp only [dr]; rw [dite_eq_left (pos h)]; exact (dir_exists hv two hI res H hP (pos h)).choose_spec
  let A : Star M := ⟨fun m n => d (P m.1) (P n.1), dr, pos, fun _ => d_self _, fun _ _ => d_comm hv _ _, fun _ _ _ => d_tri hv _ _ _, fun {m u w} hu hw => by
    constructor
    · intro n; have := between hv two hI res H hP (drs (Ne.symm hu)) (drs (Ne.symm hw)) n; rw [this, d_comm hv (P m.1) (P u.1)]
    · intro b e; exact along_split hv res two hI (H.frame m.1) (hP m.1) (drs (Ne.symm hu)) (by rw [e]; exact drs (Ne.symm hw)) b⟩
  let used : V → M → Prop := fun a m => UsedAt P x F a m.1
  -- a place for all links
  obtain ⟨r, a, links⟩ : ∃ (r : M) (a : Fin 3), ∀ y m u w, used y u → used y w → u ≠ m → w ≠ m → A.dir m u ≠ A.dir m w → m = r ∧ A.dir m u ≠ a ∧ A.dir m w ≠ a := by
    have mk : ∀ {y m u w}, used y u → used y w → u ≠ m → w ≠ m → A.dir m u ≠ A.dir m w → Link P x F m.1 u.1 w.1 y := fun {y m u w} h1 h2 h3 h4 h5 =>
      ⟨pos (Ne.symm h3), pos (Ne.symm h4), by have := (A.split h3 h4).1 h5; change d (P u.1) (P m.1) + d (P m.1) (P w.1) = d (P u.1) (P w.1) at this; rw [← this, d_comm hv (P u.1)], h1, h2⟩
    by_cases some : ∃ (r : M) (g h : T) (y : V), Link P x F r.1 g h y
    · obtain ⟨r, g, h, y, l⟩ := some
      obtain ⟨a, ha⟩ := not_forall.1 (not_exists.1 no1 r.1)
      refine ⟨r, a, fun y' m u w h1 h2 h3 h4 h5 => ?_⟩
      have l' := mk h1 h2 h3 h4 h5
      have e : m = r := by
        by_contra n
        exact no2 ⟨m.1, r.1, pos n, ⟨_, _, _, l'⟩, _, _, _, l⟩
      subst e
      refine ⟨rfl, fun e => ha ⟨u.1, w.1, y', l', ?_⟩, fun e => ha ⟨w.1, u.1, y', mk h2 h1 h4 h3 (Ne.symm h5), ?_⟩⟩
      · rw [← e]; exact drs (Ne.symm h3)
      · rw [← e]; exact drs (Ne.symm h4)
    · by_cases ne : Nonempty T
      · obtain ⟨t⟩ := ne
        exact ⟨⟨rep t, idem t⟩, 0, fun y m u w h1 h2 h3 h4 h5 => absurd ⟨m, u.1, w.1, y, mk h1 h2 h3 h4 h5⟩ some⟩
      · exact absurd ⟨fun _ => False, fun _ _ _ h => h.1, fun a b _ o _ _ => by obtain ⟨t, -⟩ := H.cover a b o; exact absurd ⟨t⟩ ne⟩ un
  obtain ⟨i, hi⟩ := bits A used r a links
  let j : T → Fin 3 := fun t => i ⟨rep t, idem t⟩
  refine un (colour_of hv two hI res H hP rep r0 r1 j fun a s t hs ht ne => ?_)
  let m : M := ⟨rep s, idem s⟩; let n : M := ⟨rep t, idem t⟩
  have mn : m ≠ n := fun e => ne (congrArg Subtype.val e)
  have jm : j (rep s) = i m := congrArg i (Subtype.ext (idem s))
  have jn : j (rep t) = i n := congrArg i (Subtype.ext (idem t))
  have c := hi a m n ⟨s, r0 s, hs⟩ ⟨t, r0 t, ht⟩ mn
  have lab : ∀ {m n : M} {s t : T}, m.1 = rep s → n.1 = rep t → Uses (F s) (x a) → Uses (F t) (x a) → m ≠ n → ∀ k, One v (ip (x a) (F m.1 k) ^ 2) ↔ A.dir m n = k := fun {m n s t} em en hs ht mn k => by
    have As : At I (F s) (P m.1) := by rw [em]; exact At' s
    have At2 : At I (F t) (P n.1) := by rw [en]; exact At' t
    have o := label_dir hv two hI res H hP (uses_mem hv two hI As hs) (uses_mem hv two hI At2 ht) (drs mn)
    obtain ⟨l, -, u⟩ := one_label hv two hI res H (t := m.1) (hP m.1) As hs
    constructor
    · intro o'; exact (u _ o).trans (u _ o').symm
    · intro e; rw [← e]; exact o
  rw [jm, jn]
  exact (lab (m := m) (n := n) rfl rfl hs ht mn _).trans (c.trans (lab (m := n) (n := m) rfl rfl ht hs (Ne.symm mn) _).symm)

/-- **A ray with all squared coordinates odd**: a system without labelling has a ray `a` and a frame in which all three squared coordinates are integral and reduce to one. -/
theorem exists_all_one [Finite T] (un : ¬ ∃ f, Colour x f) : ∃ t a, ∀ i, One v (ip (x a) (F t i) ^ 2) := by
  rcases link_alternative hv two hI res H hP un with ⟨t, h⟩ | ⟨t, -, -, ⟨g, h, a, l⟩, -⟩
  · obtain ⟨g, h, a, l, -⟩ := h 0; exact ⟨t, a, (all_one hv two hI res H hP l).1⟩
  · exact ⟨t, a, (all_one hv two hI res H hP l).1⟩

/-- **Exactly four marked points**: a star with centre `c` and leaves `l 0, l 1, l 2`.  Every leaf shares a ray with the centre, and with another leaf a ray that does not occur at the centre. -/
theorem four_marked [Finite T] (un : ¬ ∃ f, Colour x f) (e : Fin 4 → T) (he : ∀ t, ∃ k, d (P (e k)) (P t) = 0) :
    ∃ (c : T) (l : Fin 3 → T), (∀ t, d (P c) (P t) = 0 ∨ ∃ i, d (P (l i)) (P t) = 0) ∧ (∀ i, 0 < d (P c) (P (l i))) ∧ (∀ i j, i ≠ j → d (P (l i)) (P (l j)) = d (P c) (P (l i)) + d (P c) (P (l j))) ∧
      (∀ i, ∃ a, UsedAt P x F a (l i) ∧ UsedAt P x F a c) ∧ ∀ i, ∃ j, j ≠ i ∧ ∃ a, UsedAt P x F a (l i) ∧ UsedAt P x F a (l j) ∧ ¬ UsedAt P x F a c := by
  obtain ⟨c, l, a, lpos, star, sh⟩ := three_branches hv two hI res H hP un
  have zs : ∀ {p q : Pt v}, d p q = 0 → d q p = 0 := fun h => by rw [d_comm hv]; exact h
  have zt : ∀ {p q r : Pt v}, d p q = 0 → d q r = 0 → d p r = 0 := fun h k => by rw [d_congr hv h (d_self _)]; exact k
  have cov : ∀ t, d (P c) (P t) = 0 ∨ ∃ i, d (P (l i)) (P t) = 0 := by
    let w : Fin 4 → T := Fin.cons c l
    choose σ hσ using fun k => he (w k)
    have wne : ∀ k k', d (P (w k)) (P (w k')) = 0 → k = k' := fun k k' => by
      refine Fin.cases ?_ (fun i => ?_) k <;> refine Fin.cases ?_ (fun j => ?_) k'
      · intro _; rfl
      · intro z; have := lpos j; change d (P c) (P (l j)) = 0 at z; linarith
      · intro z; have := lpos i; change d (P (l i)) (P c) = 0 at z; have := zs z; linarith
      · intro z; change d (P (l i)) (P (l j)) = 0 at z
        by_contra n
        have := star i j fun q => n (by rw [q]); have := lpos i; have := lpos j; linarith
    have inj : Function.Injective σ := fun k k' h => wne k k' (zt (zs (hσ k)) (by rw [h]; exact hσ k'))
    intro t
    obtain ⟨k, hk⟩ := he t
    obtain ⟨k', rfl⟩ := Finite.surjective_of_injective inj k
    have z := zt (zs (hσ k')) hk
    revert z; refine Fin.cases ?_ (fun i => ?_) k'
    · intro z; exact Or.inl z
    · intro z; exact Or.inr ⟨i, z⟩
  refine ⟨c, l, cov, lpos, star, fun i => ⟨a i, ⟨l i, d_self _, (sh i).1⟩, (sh i).2⟩, ?_⟩
  -- links sit at the centre
  have centre : ∀ {t g h a}, Link P x F t g h a → d (P c) (P t) = 0 := fun {t g h a} ⟨g0, h0, b, _, _⟩ => by
    rcases cov t with z | ⟨i, z⟩
    · exact z
    exfalso
    rw [← d_congr hv z (d_self _)] at g0 h0 b
    rw [← d_congr hv z (d_self (P h))] at b
    have pi := lpos i
    have out : ∀ {g}, 0 < d (P (l i)) (P g) → (d (P c) (P g) = 0 ∧ d (P (l i)) (P g) = d (P c) (P (l i))) ∨ ∃ j, j ≠ i ∧ d (P (l j)) (P g) = 0 ∧ d (P (l i)) (P g) = d (P c) (P (l i)) + d (P c) (P (l j)) := fun {g} g0 => by
      rcases cov g with z | ⟨j, z⟩
      · left; exact ⟨z, by rw [← d_congr hv (d_self (P (l i))) z, d_comm hv]⟩
      · right; refine ⟨j, fun e => by rw [e] at z; linarith, z, ?_⟩
        rw [← d_congr hv (d_self (P (l i))) z]; exact star i j fun e => by rw [e] at g0; linarith
    rcases out g0 with ⟨zg, eg⟩ | ⟨j, ji, zg, eg⟩ <;> rcases out h0 with ⟨zh, eh⟩ | ⟨k, ki, zh, eh⟩ <;> rw [← d_congr hv zg zh, eg, eh] at b
    · rw [d_self] at b; linarith
    · linarith
    · rw [d_comm hv] at b; linarith
    · have pj := lpos j; have pk := lpos k
      by_cases jk : j = k
      · rw [jk, d_self] at b; linarith
      · rw [star j k jk] at b; linarith
  rcases link_alternative hv two hI res H hP un with ⟨t, h⟩ | ⟨t, t', p, ⟨_, _, _, k⟩, _, _, _, k'⟩
  · intro i
    have z : d (P c) (P t) = 0 := by obtain ⟨_, _, _, k, -⟩ := h 0; exact centre k
    have near : ∀ {q : Pt v}, d (P t) q = d (P c) q := fun {q} => (d_congr hv z (d_self q)).symm
    obtain ⟨m, hm⟩ := dir_exists hv two hI res H hP (s := t) (t := l i) (by rw [near]; exact lpos i)
    obtain ⟨g, h', y, k, al⟩ := h m
    have O := (all_one hv two hI res H hP k).2
    obtain ⟨g0, h0, b, ug, uh⟩ := k
    have leaf : ∀ {g}, 0 < d (P t) (P g) → ∃ j, d (P (l j)) (P g) = 0 := fun {g} g0 => (cov g).resolve_left fun q => by rw [near, q] at g0; exact lt_irrefl _ g0
    obtain ⟨j, zj⟩ := leaf g0; obtain ⟨j', zj'⟩ := leaf h0
    have ij : j = i := by
      by_contra n
      refine along_split hv res two hI (H.frame t) (hP t) al hm ?_
      rw [d_comm hv (P g), near, near, ← d_congr hv (d_self (P c)) zj, ← d_congr hv zj (d_self (P (l i))), star j i n]
    subst ij
    refine ⟨j', fun e => ?_, y, ?_, ?_, ?_⟩
    · rw [e] at zj'; have := zt (zs zj) zj'; linarith
    · obtain ⟨s, s0, s1⟩ := ug; exact ⟨s, zt zj s0, s1⟩
    · obtain ⟨s, s0, s1⟩ := uh; exact ⟨s, zt zj' s0, s1⟩
    · rintro ⟨s, s0, s1⟩; exact O s (by rw [near]; exact s0) s1
  · have := zt (zs (centre k)) (centre k'); linarith

omit res hP in
/-- The points exist, and their distances are those of 111 (from the nine squared cosines). -/
theorem exists_points : ∃ P : T → Pt v, (∀ t, At I (F t) (P t)) ∧ ∀ s t, d (P s) (P t) = D v (F s) (F t) := by
  choose P h _ using fun t => frame_point hv two hI (H.frame t)
  exact ⟨P, h, fun s t => frame_dist hv two hI (H.frame s) (H.frame t) (H.real s t) (h s) (h t)⟩
end
end DyadicBranches
