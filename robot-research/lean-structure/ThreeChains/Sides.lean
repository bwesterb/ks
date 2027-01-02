import ThreeChains.Ends

/-! # Section 1: the sides of one chain, all different, and their leaves -/

open TriangleRules OneFailure AnyDeletion FieldRecovered

namespace ThreeChains

variable {V : Type} {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ} {c : Fin 3 → Bool → V} {p : Fin 3 → Bool → ℝ}

theorem den_add {q : Bool → ℝ} {s : ℕ → Bool} {N : ℕ} (h : ∀ k < N, s (k + 1) = !s k) (k : ℕ) : ∀ i, k + 2 * i ≤ N → s (k + 2 * i) = s k ∧ den q s (k + 2 * i) = den q s k * ((1 + q true ^ 2) * (1 + q false ^ 2)) ^ i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    obtain ⟨e1, e2⟩ := ih (by omega)
    have h1 := h (k + 2 * i) (by omega); have h2 := h (k + 2 * i + 1) (by omega)
    have D : ∀ n, den q s (n + 1) = den q s n * (1 + q (s (n + 1)) ^ 2) := fun n => Finset.prod_range_succ _ _
    rw [show k + 2 * (i + 1) = k + 2 * i + 1 + 1 by ring]
    refine ⟨by rw [h2, h1, e1, Bool.not_not], ?_⟩
    rw [D, D, h2, h1, e1, e2, Bool.not_not]
    cases s k <;> simp only [Bool.not_true, Bool.not_false] <;> ring

/-- Equal centres: an even number of steps. -/
theorem even_of_same {s : ℕ → Bool} {N : ℕ} (h : ∀ k < N, s (k + 1) = !s k) {k l : ℕ} (kl : k < l) (hl : l ≤ N) (e : s l = s k) : ∃ i, l = k + 2 * i ∧ 1 ≤ i := by
  rcases Nat.even_or_odd' (l - k) with ⟨i, hi | hi⟩
  · exact ⟨i, by omega, by omega⟩
  · exfalso
    have h1 := (den_add (q := fun _ => 0) h k i (by omega)).1
    have h2 := h (k + 2 * i) (by omega)
    rw [show k + 2 * i + 1 = l by omega, h1, e] at h2
    revert h2; cases s k <;> decide

/-- **The leaves of different sides of a chain at the same centre are different.** -/
theorem Cen.other {c1 c2 : V} {q : Bool → ℝ} (C : Cen G a c1 c2 q) (hR : (1 + q true * q false) ^ 2 < (1 + q true ^ 2) * (1 + q false ^ 2)) (hP : 1 + q true * q false ≠ 0) {v : V} {N : ℕ} {s : ℕ → Bool}
    {x y : ℕ → V} {u : V} (H : Half G S v c1 c2 N s x y u) (u0 : a u 0 ≠ 0) (x0 : ∀ k ≤ N, a (x k) 0 ≠ 0 ∧ a (y k) 0 ≠ 0) {k l : ℕ} (kl : k < l) (hl : l ≤ N) (e : s l = s k) : y l ≠ y k ∧ y l ≠ x k := by
  obtain ⟨i, rfl, i1⟩ := even_of_same (fun k hk => (H.next k hk).1) kl hl e
  have r := C.ratio H u0 x0 k (by omega); have r' := C.ratio H u0 x0 _ hl
  have hb := (H.base k (by omega)).1
  have e1 := C.leaves hb.1 hb.2.1 hb.2.2
  obtain ⟨n1, n2⟩ := x0 k (by omega)
  have ny : a (y k) 2 ≠ 0 := fun h => by rw [h] at e1; exact mul_ne_zero n1 n2 (by linear_combination e1)
  have nx : a (x k) 2 ≠ 0 := fun h => by rw [h] at e1; exact mul_ne_zero n1 n2 (by linear_combination e1)
  rw [(den_add (fun k hk => (H.next k hk).1) k i hl).2, pow_add] at r'
  have l' := pow_lt_pow_left₀ hR (sq_nonneg _) (Nat.one_le_iff_ne_zero.1 i1)
  rw [← pow_mul] at l'
  have D := den_pos q s k
  have K := pow_ne_zero k hP
  constructor <;> intro h <;> rw [h] at r'
  · refine absurd ?_ l'.ne
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ny D.ne') u0) ?_
    linear_combination (1 + q true * q false) ^ (2 * i) * r - r'
  · have g : den q s k * (a u 0) ^ 2 * (den q s k * ((1 + q true ^ 2) * (1 + q false ^ 2)) ^ i) + (1 + q (s k) * q (s k)) * (tr (q (s 0)) (a u) * (1 + q true * q false) ^ k) ^ 2 * (1 + q true * q false) ^ (2 * i) = 0 := by
      refine mul_left_cancel₀ (mul_ne_zero nx ny) ?_
      linear_combination (a (y k) 2 * den q s k * a u 0) * r' + (a (x k) 0 * tr (q (s 0)) (a u) * ((1 + q true * q false) ^ k * (1 + q true * q false) ^ (2 * i))) * r +
        (tr (q (s 0)) (a u) * (1 + q true * q false) ^ k) ^ 2 * (1 + q true * q false) ^ (2 * i) * e1
    have h1 : 0 < ((1 + q true ^ 2) * (1 + q false ^ 2)) ^ i := by positivity
    have h2 : 0 ≤ (1 + q true * q false) ^ (2 * i) := by rw [pow_mul]; positivity
    have h3 : 0 < den q s k * (a u 0) ^ 2 * (den q s k * ((1 + q true ^ 2) * (1 + q false ^ 2)) ^ i) := by positivity
    have h4 : 0 ≤ (1 + q (s k) * q (s k)) * (tr (q (s 0)) (a u) * (1 + q true * q false) ^ k) ^ 2 * (1 + q true * q false) ^ (2 * i) := by
      have : 0 ≤ q (s k) * q (s k) := mul_self_nonneg _
      positivity
    linarith

/-- No met base has both leaves blocked by further members of `S`. -/
def NoDouble (G : SimpleGraph V) (S : Set V) : Prop := ∀ s ∈ S, ∀ y z, Base G s y z → ∀ d ∈ S, ∀ e ∈ S, d ≠ s → e ≠ s → G.Adj y d → ¬G.Adj z e

/-- **The sides of the chain at the axis `i`**: `n` bases at the two blockers; if a further member `d` of `S` is perpendicular to a leaf at the centre `c i s`, then `Ok s d`. -/
def Res (G : SimpleGraph V) (F : Fin 3 → V) (S : Set V) (c : Fin 3 → Bool → V) (i : Fin 3) (n : ℕ) (Ok : Bool → V → Prop) : Prop :=
  ∃ C : Finset (Finset V), n ≤ C.card ∧ ∀ T ∈ C, ∃ s x y, (∀ z, z ∈ T ↔ z = c i s ∨ z = x ∨ z = y) ∧ Base G (c i s) x y ∧ (∀ j, x ≠ F j ∧ y ≠ F j) ∧
    ∀ l, l = x ∨ l = y → ∀ d ∈ S, G.Adj l d → d ≠ c i s → Ok s d

theorem res_of (X : Sit G F S a b c p) (ND : NoDouble G S) (n : ℕ) (Ok : Bool → V → Prop)
    (ok : ∀ {N s0 sN u w}, Ends S a c p N s0 sN u w → Ok s0 u ∧ Ok sN w)
    (len : ∀ {N s0 sN u w}, Ends S a c p N s0 sN u w → u ∈ S → w ∈ S → (N = 1 → ((1 + p 0 true ^ 2) * (1 + p 0 false ^ 2)) * (b u 0 * b w 0) + tr (p 0 s0) (b u) * tr (p 0 (!s0)) (b w) * (1 + pr p 0) = 0) →
      1 ≤ N → n ≤ N + 1) : Res G F S c 0 n Ok := by
  classical
  obtain ⟨hx, eG⟩ := isKS X.two.A X.two.nc
  have sq : OneCut.NoSquare G := eG ▸ square_of_ks hx
  have hB : ∀ s, s ∈ blockers G S (F 0) ↔ s = c 0 true ∨ s = c 0 false := fun s => by
    constructor
    · rintro ⟨hs, h⟩
      obtain ⟨m, hm⟩ := X.all 0 s hs (X.two.A.zero_of h)
      cases m; exacts [Or.inr hm, Or.inl hm]
    · rintro (rfl | rfl) <;> exact ⟨X.mem 0 _, (X.two.A.adjF (X.two.out (X.mem 0 _) 0)).2 (X.zero 0 _)⟩
  have dc : SignField.DeletionColouring G S (F 0) := ⟨X.two.fail.out 0, X.two.fail.indep, fun p q r hb np nq nr => by
    rcases X.two.fail.met p q r hb with k | k | k | k
    · exact Or.inl k
    · exact Or.inr (Or.inl k)
    · exact Or.inr (Or.inr k)
    · rcases k 0 with k | k | k; exacts [absurd k.symm np, absurd k.symm nq, absurd k.symm nr]⟩
  obtain ⟨N, s, x, y, u, w, H, sh⟩ : ∃ N s x y u w, Full G S (F 0) (c 0 true) (c 0 false) N s x y u w ∧ ∀ k ≤ N, ∀ d ∈ S, ¬G.Adj (F 0) d → (G.Adj (x k) d → k = 0) ∧ (G.Adj (y k) d → k = N) := by
    have := exists_short hx (S := S) (v := F 0) (c1 := c 0 true) (c2 := c 0 false) (by rw [eG]; exact dc) (by rw [eG]; exact hB)
    rwa [eG] at this
  have cA : ∀ s, G.Adj (F 0) (c 0 s) := fun s => (X.two.A.adjF (X.two.out (X.mem 0 s) 0)).2 (X.zero 0 s)
  have nS : ∀ {s l}, G.Adj (c 0 s) l → l ∉ S := fun {s l} h hl => X.two.fail.indep _ (X.mem 0 s) l hl h
  have cin : ∀ {m m'}, c 0 m = c 0 m' → m = m' := fun {m m'} h => by
    rcases bool_or m m' with k | k
    · exact k.symm
    · exfalso
      have h1 := X.slope 0 m; have h2 := X.slope 0 m'
      rw [← h] at h2; rw [k] at h2
      exact X.dif 0 m (mul_right_cancel₀ (X.ne1 0 m) (h1.symm.trans h2))
  have lf : ∀ {s l l'}, Base G (c 0 s) l l' → l' ≠ F 0 → ¬G.Adj (F 0) l := fun {s l l'} h n k => n (common sq h.1.ne h.2.1 h.2.2 (cA s).symm k.symm)
  have bs : ∀ k ≤ N, Base G (c 0 (s k)) (x k) (y k) := fun k hk => by rw [X.cen]; exact (H.base k hk).1
  have sw : ∀ {p q r : V}, Base G p q r → Base G p r q := fun h => ⟨h.2.1, h.1, h.2.2.symm⟩
  have nl : ∀ k ≤ N, ¬G.Adj (F 0) (x k) ∧ ¬G.Adj (F 0) (y k) := fun k hk => ⟨lf (bs k hk) (H.base k hk).2.2, lf (sw (bs k hk)) (H.base k hk).2.1⟩
  have n0 : ∀ k ≤ N, a (x k) 0 ≠ 0 ∧ a (y k) 0 ≠ 0 := fun k hk =>
    ⟨fun h => (nl k hk).1 ((X.two.A.adjF (H.base k hk).2.1.symm).2 h), fun h => (nl k hk).2 ((X.two.A.adjF (H.base k hk).2.2.symm).2 h)⟩
  have u0 : a u 0 ≠ 0 := fun h => H.start.2.1 ((X.two.A.adjF (X.two.out H.start.1 0)).2 h)
  have N1 : 1 ≤ N := by
    by_contra k
    obtain rfl : N = 0 := by omega
    exact ND _ (X.mem 0 (s 0)) _ _ (bs 0 le_rfl) u H.start.1 w H.stop.1 (fun h => H.start.2.1 (h ▸ cA _)) (fun h => H.stop.2.1 (h ▸ cA _)) H.start.2.2 H.stop.2.2
  have E := ends_of X H nl
  let T : ℕ → Finset V := fun k => {c 0 (s k), x k, y k}
  have mT : ∀ k z, z ∈ T k ↔ z = c 0 (s k) ∨ z = x k ∨ z = y k := fun k z => by simp only [T, Finset.mem_insert, Finset.mem_singleton]
  have ij : Set.InjOn T (Finset.range (N + 1)) := by
    have lt : ∀ k l, k < l → l ≤ N → T k ≠ T l := fun k l kl hl h => by
      have hk : k ≤ N := by omega
      have h1 : c 0 (s l) ∈ T k := by rw [h, mT]; exact Or.inl rfl
      have h2 : y l ∈ T k := by rw [h, mT]; exact Or.inr (Or.inr rfl)
      rw [mT] at h1 h2
      have e : s l = s k := by
        rcases h1 with h1 | h1 | h1
        exacts [cin h1, absurd (h1 ▸ X.mem 0 _) (nS (bs k hk).1), absurd (h1 ▸ X.mem 0 _) (nS (bs k hk).2.1)]
      obtain ⟨o1, o2⟩ := X.cenA.other (X.big 0 true) (X.pr1 0) H.toHalf u0 n0 kl hl e
      rcases h2 with h2 | h2 | h2
      exacts [nS (bs l hl).2.1 (h2 ▸ X.mem 0 _), o2 h2, o1 h2]
    intro k hk l hl h
    have hk : k < N + 1 := by simpa using hk
    have hl : l < N + 1 := by simpa using hl
    rcases lt_trichotomy k l with g | g | g
    exacts [absurd h (lt k l g (by omega)), g, absurd h.symm (lt l k g (by omega))]
  refine ⟨(Finset.range (N + 1)).image T, by rw [Finset.card_image_of_injOn ij, Finset.card_range]; exact len E.1 H.start.1 H.stop.1 E.2 N1, fun R hR => ?_⟩
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hR
  have hk : k ≤ N := by have := Finset.mem_range.1 hk; omega
  have nF : ∀ {l}, ¬G.Adj (F 0) l → l ≠ F 0 → ∀ j, l ≠ F j := fun {l} h n j e => by
    by_cases j0 : j = 0
    · exact n (j0 ▸ e)
    · exact h (e ▸ X.two.fail.base 0 j (Ne.symm j0))
  refine ⟨s k, x k, y k, mT k, bs k hk, fun j => ⟨nF (nl k hk).1 (H.base k hk).2.1 j, nF (nl k hk).2 (H.base k hk).2.2 j⟩, fun l hl d hd ld dc' => ?_⟩
  have lc : G.Adj (c 0 (s k)) l ∧ l ≠ F 0 := by rcases hl with rfl | rfl; exacts [⟨(bs k hk).1, (H.base k hk).2.1⟩, ⟨(bs k hk).2.1, (H.base k hk).2.2⟩]
  have nd : ¬G.Adj (F 0) d := fun h => lc.2 (common sq (a := c 0 (s k)) (b := d) dc'.symm lc.1 ld.symm (cA _).symm h.symm)
  rcases hl with rfl | rfl
  · obtain rfl := (sh k hk d hd nd).1 ld
    exact (ok (ends_of X { H with start := ⟨hd, nd, ld⟩ } nl).1).1
  · obtain rfl := (sh k hk d hd nd).2 ld
    exact (ok (ends_of X { H with stop := ⟨hd, nd, ld⟩ } nl).1).2

/-! ### The three chains -/

section
variable (X : Sit G F S a b c p)
include X

theorem Sit.c12 (m m' : Bool) : c 1 m ≠ c 2 m' := fun h => X.two.side (X.mem 1 m) (by decide : (1 : Fin 3) ≠ 2) (X.zero 1 m) (h ▸ X.zero 2 m')

theorem Ends.one_iff {N : ℕ} {s0 sN : Bool} {u w : V} (E : Ends S a c p N s0 sN u w) : (∀ m, u = c 1 m → ∃ m', w = c 1 m') ∧ (∀ m, w = c 1 m → ∃ m', u = c 1 m') ∧
    (∀ m, u = c 2 m → ∃ m', w = c 2 m') ∧ ∀ m, w = c 2 m → ∃ m', u = c 2 m' := by
  rcases E.out with ⟨h, h'⟩ | ⟨k, k', h, h'⟩ | ⟨k, k', h, h'⟩
  · exact ⟨fun m e => absurd (X.zero 1 m) (e ▸ h 1), fun m e => absurd (X.zero 1 m) (e ▸ h' 1), fun m e => absurd (X.zero 2 m) (e ▸ h 2), fun m e => absurd (X.zero 2 m) (e ▸ h' 2)⟩
  · exact ⟨fun m e => ⟨k', h'⟩, fun m e => ⟨k, h⟩, fun m e => absurd (h.symm.trans e) (X.c12 _ _), fun m e => absurd (h'.symm.trans e) (X.c12 _ _)⟩
  · exact ⟨fun m e => absurd (e.symm.trans h) (X.c12 _ _), fun m e => absurd (e.symm.trans h') (X.c12 _ _), fun m e => ⟨k', h'⟩, fun m e => ⟨k, h⟩⟩

variable (ND : NoDouble G S)
include ND

/-- The chain at the plane with positive slopes has three sides. -/
theorem resA (pos : ∀ s, 0 < p 0 s) : Res G F S c 0 3 fun s d => (∀ m, d = c 1 m → p 0 s < p 0 (!s)) ∧ ∀ m, d = c 2 m → p 0 (!s) < p 0 s := by
  refine res_of X ND 3 _ (fun {N s0 sN u w} E => ?_) fun {N s0 sN u w} E hu hw Eb N1 => by have := two_steps X pos E hu hw Eb N1; omega
  obtain ⟨i1, i2, i3, i4⟩ := E.one_iff X
  obtain ⟨h1, h2⟩ := endsA X E pos
  refine ⟨⟨fun m e => ?_, fun m e => ?_⟩, fun m e => ?_, fun m e => ?_⟩
  · obtain ⟨m', e'⟩ := i1 m e; exact (h1 m m' e e').2.1
  · obtain ⟨m', e'⟩ := i3 m e; exact (h2 m m' e e').2.1
  · obtain ⟨m', e'⟩ := i2 m e; obtain ⟨g, g', -⟩ := h1 m' m e' e; rw [g]; exact g'
  · obtain ⟨m', e'⟩ := i4 m e; obtain ⟨g, g', -⟩ := h2 m' m e' e; rw [g]; exact g'

theorem resB (pos : ∀ s, 0 < p 2 s) : Res G F S c 0 2 fun _ d => (∀ m, d ≠ c 1 m) ∧ ∀ m, d = c 2 m → p 2 (!m) < p 2 m := by
  refine res_of X ND 2 _ (fun {N s0 sN u w} E => ?_) fun _ _ _ _ N1 => by omega
  obtain ⟨i1, i2, i3, i4⟩ := E.one_iff X
  obtain ⟨h1, h2⟩ := endsB X E pos
  refine ⟨⟨fun m e => ?_, fun m e => ?_⟩, fun m e => ?_, fun m e => ?_⟩
  · obtain ⟨m', e'⟩ := i1 m e; exact h1 m m' e e'
  · obtain ⟨m', e'⟩ := i3 m e; exact (h2 m m' e e').2
  · obtain ⟨m', e'⟩ := i2 m e; exact h1 m' m e' e
  · obtain ⟨m', e'⟩ := i4 m e; obtain ⟨g, g'⟩ := h2 m' m e' e; rw [← g] at g'; exact g'

theorem resC (pos : ∀ s, 0 < p 1 s) : Res G F S c 0 2 fun _ d => (∀ m, d ≠ c 2 m) ∧ ∀ m, d = c 1 m → p 1 m < p 1 (!m) := by
  refine res_of X ND 2 _ (fun {N s0 sN u w} E => ?_) fun _ _ _ _ N1 => by omega
  obtain ⟨i1, i2, i3, i4⟩ := E.one_iff X
  obtain ⟨h1, h2⟩ := endsC X E pos
  refine ⟨⟨fun m e => ?_, fun m e => ?_⟩, fun m e => ?_, fun m e => ?_⟩
  · obtain ⟨m', e'⟩ := i3 m e; exact h1 m m' e e'
  · obtain ⟨m', e'⟩ := i1 m e; exact (h2 m m' e e').2
  · obtain ⟨m', e'⟩ := i4 m e; exact h1 m' m e' e
  · obtain ⟨m', e'⟩ := i2 m e; obtain ⟨g, g'⟩ := h2 m' m e' e; rw [← g] at g'; exact g'

/-- A leaf of a side at the axis `i` with what is known of its other neighbours. -/
theorem three_chains (pos : ∀ s, 0 < p 0 s) : ∃ C : Finset (Finset V), 7 ≤ C.card ∧ (∀ T ∈ C, ∃ i s x y, (∀ z, z ∈ T ↔ z = c i s ∨ z = x ∨ z = y) ∧ Base G (c i s) x y ∧ ∀ j, x ≠ F j ∧ y ≠ F j) ∧
    ∀ T ∈ C, ∀ T' ∈ C, T ≠ T' → ∀ l ∈ T, l ∈ T' → l ∈ S := by
  classical
  obtain ⟨hx, eG⟩ := isKS X.two.A X.two.nc
  have sq : OneCut.NoSquare G := eG ▸ square_of_ks hx
  have t0 := resA X ND pos
  have t1 : Res G F S c 1 2 fun _ d => (∀ m, d ≠ c 2 m) ∧ ∀ m, d = c 0 m → p 0 (!m) < p 0 m := by
    obtain ⟨C, h1, h2⟩ := resB X.cyc ND pos
    refine ⟨C, h1, fun T hT => ?_⟩
    obtain ⟨s, x, y, g1, g2, g3, g4⟩ := h2 T hT
    exact ⟨s, x, y, g1, g2, fun j => by have := g3 (j + 2); simp only [(by decide : ∀ i : Fin 3, i + 2 + 1 = i)] at this; exact this, g4⟩
  have t2 : Res G F S c 2 2 fun _ d => (∀ m, d ≠ c 1 m) ∧ ∀ m, d = c 0 m → p 0 m < p 0 (!m) := by
    obtain ⟨C, h1, h2⟩ := resC X.cyc.cyc ND pos
    refine ⟨C, h1, fun T hT => ?_⟩
    obtain ⟨s, x, y, g1, g2, g3, g4⟩ := h2 T hT
    exact ⟨s, x, y, g1, g2, fun j => by have := g3 (j + 1); simp only [(by decide : ∀ i : Fin 3, i + 1 + 1 + 1 = i)] at this; exact this, g4⟩
  obtain ⟨C0, k0, h0⟩ := t0; obtain ⟨C1, k1, h1⟩ := t1; obtain ⟨C2, k2, h2⟩ := t2
  have cij : ∀ {i j s s'}, i ≠ j → c i s ≠ c j s' := fun {i j s s'} ij h => X.two.side (X.mem i s) ij (X.zero i s) (h ▸ X.zero j s')
  have nS : ∀ {i s l}, G.Adj (c i s) l → l ∉ S := fun {i s l} h hl => X.two.fail.indep _ (X.mem i s) l hl h
  -- a common leaf of sides at different axes
  have com : ∀ {i j s s' x y x' y' l} {T T' : Finset V}, i ≠ j → (∀ z, z ∈ T ↔ z = c i s ∨ z = x ∨ z = y) → (∀ z, z ∈ T' ↔ z = c j s' ∨ z = x' ∨ z = y') → Base G (c i s) x y → Base G (c j s') x' y' → l ∈ T → l ∈ T' →
      (l = x ∨ l = y) ∧ (l = x' ∨ l = y') ∧ G.Adj l (c i s) ∧ G.Adj l (c j s') := by
    intro i j s s' x y x' y' l T T' ij m m' b b' hl hl'
    rw [m] at hl; rw [m'] at hl'
    have g : ∀ {i s x y}, Base G (c i s) x y → l = x ∨ l = y → G.Adj l (c i s) := fun b h => by rcases h with rfl | rfl; exacts [b.1.symm, b.2.1.symm]
    rcases hl with rfl | hl
    · rcases hl' with h | h
      · exact absurd h (cij ij)
      · exact absurd (X.mem i s) (nS (g b' h).symm)
    · rcases hl' with rfl | h
      · exact absurd (X.mem j s') (nS (g b hl).symm)
      · exact ⟨hl, h, g b hl, g b' h⟩
  have D01 : ∀ T ∈ C0, ∀ T' ∈ C1, ∀ l ∈ T, l ∉ T' := fun T hT T' hT' l hl hl' => by
    obtain ⟨s, x, y, m, b, -, o⟩ := h0 T hT; obtain ⟨s', x', y', m', b', -, o'⟩ := h1 T' hT'
    obtain ⟨e, e', ad, ad'⟩ := com (by decide) m m' b b' hl hl'
    have q := (o l e _ (X.mem 1 s') ad' (cij (by decide))).1 s' rfl
    have q' := (o' l e' _ (X.mem 0 s) ad (cij (by decide))).2 s rfl
    exact lt_asymm q q'
  have D02 : ∀ T ∈ C0, ∀ T' ∈ C2, ∀ l ∈ T, l ∉ T' := fun T hT T' hT' l hl hl' => by
    obtain ⟨s, x, y, m, b, -, o⟩ := h0 T hT; obtain ⟨s', x', y', m', b', -, o'⟩ := h2 T' hT'
    obtain ⟨e, e', ad, ad'⟩ := com (by decide) m m' b b' hl hl'
    have q := (o l e _ (X.mem 2 s') ad' (cij (by decide))).2 s' rfl
    have q' := (o' l e' _ (X.mem 0 s) ad (cij (by decide))).2 s rfl
    exact lt_asymm q q'
  have D12 : ∀ T ∈ C1, ∀ T' ∈ C2, ∀ l ∈ T, l ∉ T' := fun T hT T' hT' l hl hl' => by
    obtain ⟨s, x, y, m, b, -, o⟩ := h1 T hT; obtain ⟨s', x', y', m', b', -, o'⟩ := h2 T' hT'
    obtain ⟨e, e', ad, ad'⟩ := com (by decide) m m' b b' hl hl'
    exact (o l e _ (X.mem 2 s') ad' (cij (by decide))).1 s' rfl
  -- a common leaf of two sides at one axis
  have one : ∀ {i s s' x y x' y' l} {T T' : Finset V}, (∀ z, z ∈ T ↔ z = c i s ∨ z = x ∨ z = y) → (∀ z, z ∈ T' ↔ z = c i s' ∨ z = x' ∨ z = y') → Base G (c i s) x y → Base G (c i s') x' y' → (∀ j, x ≠ F j ∧ y ≠ F j) →
      T ≠ T' → l ∈ T → l ∈ T' → l ∈ S := by
    intro i s s' x y x' y' l T T' m m' b b' nF n hl hl'
    by_contra lS
    rw [m] at hl; rw [m'] at hl'
    have hl := hl.resolve_left fun h => lS (h ▸ X.mem i s)
    have hl' := hl'.resolve_left fun h => lS (h ▸ X.mem i s')
    have al : G.Adj (c i s) l := by rcases hl with rfl | rfl; exacts [b.1, b.2.1]
    have al' : G.Adj (c i s') l := by rcases hl' with rfl | rfl; exacts [b'.1, b'.2.1]
    have cF : ∀ s, G.Adj (c i s) (F i) := fun s => ((X.two.A.adjF (X.two.out (X.mem i s) i)).2 (X.zero i s)).symm
    by_cases e : c i s = c i s'
    · refine n (Finset.ext fun z => ?_)
      rw [m, m', ← e]; rw [← e] at b'
      have oth : ∀ {p q p' q' : V}, Base G (c i s) p q → Base G (c i s) p' q' → p = p' → q = q' := fun h h' k => by subst k; exact partner sq h h'
      have sw : ∀ {p q : V}, Base G (c i s) p q → Base G (c i s) q p := fun h => ⟨h.2.1, h.1, h.2.2.symm⟩
      rcases hl with h | h <;> rcases hl' with h' | h'
      · have := oth b b' (h.symm.trans h'); rw [← h, ← h', this]
      · have := oth b (sw b') (h.symm.trans h'); rw [← h, ← h', this]; tauto
      · have := oth (sw b) b' (h.symm.trans h'); rw [← h, ← h', this]; tauto
      · have := oth (sw b) (sw b') (h.symm.trans h'); rw [← h, ← h', this]
    · have := common sq e al al' (cF s) (cF s')
      rcases hl with h | h
      exacts [(nF i).1 (h.symm.trans this), (nF i).2 (h.symm.trans this)]
  have ne : ∀ {C C' : Finset (Finset V)}, (∀ T ∈ C, ∀ T' ∈ C', ∀ l ∈ T, l ∉ T') → (∀ T ∈ C, T.Nonempty) → Disjoint C C' := fun h h' => Finset.disjoint_left.2 fun T hT hT' => by
    obtain ⟨l, hl⟩ := h' T hT; exact h T hT T hT' l hl hl
  have e0 : ∀ T ∈ C0, T.Nonempty := fun T hT => by obtain ⟨s, x, y, m, -⟩ := h0 T hT; exact ⟨_, (m _).2 (Or.inl rfl)⟩
  have e1 : ∀ T ∈ C1, T.Nonempty := fun T hT => by obtain ⟨s, x, y, m, -⟩ := h1 T hT; exact ⟨_, (m _).2 (Or.inl rfl)⟩
  refine ⟨C0 ∪ C1 ∪ C2, ?_, fun T hT => ?_, fun T hT T' hT' n l hl hl' => ?_⟩
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨ne D02 e0, ne D12 e1⟩), Finset.card_union_of_disjoint (ne D01 e0)]; omega
  · rcases Finset.mem_union.1 hT with h | h
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨s, x, y, m, b, f, -⟩ := h0 T h; exact ⟨0, s, x, y, m, b, f⟩
      · obtain ⟨s, x, y, m, b, f, -⟩ := h1 T h; exact ⟨1, s, x, y, m, b, f⟩
    · obtain ⟨s, x, y, m, b, f, -⟩ := h2 T h; exact ⟨2, s, x, y, m, b, f⟩
  · simp only [Finset.mem_union] at hT hT'
    rcases hT with (h | h) | h <;> rcases hT' with (h' | h') | h'
    · obtain ⟨s, x, y, m, b, f, -⟩ := h0 T h; obtain ⟨s', x', y', m', b', -, -⟩ := h0 T' h'; exact one m m' b b' f n hl hl'
    · exact absurd hl' (D01 T h T' h' l hl)
    · exact absurd hl' (D02 T h T' h' l hl)
    · exact absurd hl (D01 T' h' T h l hl')
    · obtain ⟨s, x, y, m, b, f, -⟩ := h1 T h; obtain ⟨s', x', y', m', b', -, -⟩ := h1 T' h'; exact one m m' b b' f n hl hl'
    · exact absurd hl' (D12 T h T' h' l hl)
    · exact absurd hl (D02 T' h' T h l hl')
    · exact absurd hl (D12 T' h' T h l hl')
    · obtain ⟨s, x, y, m, b, f, -⟩ := h2 T h; obtain ⟨s', x', y', m', b', -, -⟩ := h2 T' h'; exact one m m' b b' f n hl hl'

end

end ThreeChains
