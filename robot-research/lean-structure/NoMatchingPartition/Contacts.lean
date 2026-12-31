import NoMatchingPartition.Critical

/-! # The two small bases and the four contacts (072c, end of section 2) -/

open scoped InnerProductSpace
open TriangleRules BowTies FourAngles

namespace NoMatchingPartition

variable {V ι : Type} {x : V → E} {S : Set V} {f g : Fin 3 → V} {p q s t : V}

/-- Two different rays at right angles to the same two different rays do not exist (no four-cycle). -/
theorem no_square (R : IsRays x) {a b c d : V} (ab : a ≠ b) (cd : c ≠ d) (h1 : Orth x c a) (h2 : Orth x c b) (h3 : Orth x d a) (h4 : Orth x d b) :
    False := no_ring_of_four R ab cd (orth_symm h1) h2 (orth_symm h4) h3

theorem two_more : ∀ a : Fin 3, ∃ b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c := by decide
theorem one_more : ∀ a b : Fin 3, ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by decide

namespace ContactPartition

/-- The two bases change places. -/
theorem swap (h : ContactPartition x S f g p q s t) : ContactPartition x S g f s t p q where
  cover v := by rcases h.cover v with h | h | h; exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]
  f_out := h.g_out
  g_out := h.f_out
  f_inj := h.g_inj
  g_inj := h.f_inj
  apart i j e := h.apart j i e.symm
  f_base := h.g_base
  g_base := h.f_base
  one_edge i j := ⟨fun o => ((h.one_edge j i).1 (orth_symm o)).symm, fun e => orth_symm ((h.one_edge j i).2 e.symm)⟩
  x_free := h.y_free
  y_free := h.x_free
  u := h.w
  v := h.z
  w := h.u
  z := h.v

/-- `u` and `v` change places. -/
theorem flip (h : ContactPartition x S f g p q s t) : ContactPartition x S (f ∘ Equiv.swap 1 2) g q p s t where
  cover v := by
    rcases h.cover v with h | ⟨i, rfl⟩ | h
    exacts [Or.inl h, Or.inr (Or.inl ⟨Equiv.swap 1 2 i, by simp⟩), Or.inr (Or.inr h)]
  f_out i := h.f_out _
  g_out := h.g_out
  f_inj := h.f_inj.comp (Equiv.injective _)
  g_inj := h.g_inj
  apart i j := h.apart _ j
  f_base i j hij := h.f_base _ _ fun e => hij ((Equiv.injective _) e)
  g_base := h.g_base
  one_edge i j := by
    have : Equiv.swap (1 : Fin 3) 2 i = 0 ↔ i = 0 := by revert i; decide
    rw [← this]; exact h.one_edge _ j
  x_free := h.x_free
  y_free := h.y_free
  u := h.v
  v := h.u
  w := h.w
  z := h.z

/-- **`p ≠ q` always**: a common neighbour of `u` and `v` lies on the line of `x`. -/
theorem pq (h : ContactPartition x S f g p q s t) (R : IsRays x) : p ≠ q := by
  rintro rfl
  exact no_square R (a := f 1) (b := f 2) (c := f 0) (d := p) (h.f_inj.ne (by decide)) (fun e => h.f_out 0 (e ▸ h.u.1)) (h.f_base 0 1 (by decide))
    (h.f_base 0 2 (by decide)) ((h.u.2 _ h.u.1).2 rfl) ((h.v.2 _ h.u.1).2 rfl)

theorem st (h : ContactPartition x S f g p q s t) (R : IsRays x) : s ≠ t := h.swap.pq R

theorem unique_f (h : ContactPartition x S f g p q s t) : ∀ d ∈ S, ∀ e ∈ S, ∀ i, Orth x (f i) d → Orth x (f i) e → d = e := fun d hd e he i h1 h2 => by
  have h1 := orth_symm h1; have h2 := orth_symm h2
  fin_cases i
  · exact absurd h1 (h.x_free d hd)
  · exact ((h.u.2 d hd).1 h1).trans ((h.u.2 e he).1 h2).symm
  · exact ((h.v.2 d hd).1 h1).trans ((h.v.2 e he).1 h2).symm

/-- Every base lies in the big group or contains `u` or `y`. -/
theorem meets (h : ContactPartition x S f g p q s t) (R : IsRays x) {T : Fin 3 → V} (hT : IsBase x T) :
    (∀ i, T i ∈ S) ∨ ∃ i, T i = f 1 ∨ T i = g 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨a, ha⟩, hno⟩ := hn
  obtain ⟨b, c, ab, ac, bc⟩ := two_more a
  have oab := hT a b ab; have oac := hT a c ac; have obc := hT b c bc
  have nbc : T b ≠ T c := orth_ne R obc
  have n1 := hno a; have n2 := hno b; have n3 := hno c
  have fin1 : ∀ i : Fin 3, f i ≠ f 1 → i = 0 ∨ i = 2 := fun i hi => by fin_cases i; exacts [Or.inl rfl, absurd rfl hi, Or.inr rfl]
  have fin0 : ∀ i : Fin 3, g i ≠ g 0 → i = 1 ∨ i = 2 := fun i hi => by fin_cases i; exacts [absurd rfl hi, Or.inl rfl, Or.inr rfl]
  -- no ray of `S` is orthogonal to both `w` and `z`; none to `x`
  have both : ∀ d ∈ S, Orth x d (g 1) → ¬Orth x d (g 2) := fun d hd h1 h2 => h.st R (((h.w.2 d hd).1 h1).symm.trans ((h.z.2 d hd).1 h2))
  -- the only neighbour in `S` of a ray outside
  have uf := h.unique_f
  have ug := h.swap.unique_f
  have key_f : ∀ i, T a = f i → False := fun i e => by
    rw [e] at oab oac n1
    rcases h.cover (T b) with hb | ⟨j, hb⟩ | ⟨j, hb⟩
    · rcases h.cover (T c) with hc | ⟨k, hc⟩ | ⟨k, hc⟩
      · exact nbc (uf _ hb _ hc i oab oac)
      · rw [hc] at oac obc n3
        have nik : i ≠ k := fun e => orth_ne R oac (by rw [e])
        rcases fin1 i n1.1 with rfl | rfl
        · exact h.x_free _ hb (orth_symm oab)
        · rcases fin1 k n3.1 with rfl | rfl
          · exact h.x_free _ hb obc
          · exact nik rfl
      · rw [hc] at oac n3
        obtain ⟨-, rfl⟩ := (h.one_edge i k).1 oac
        exact n3.2 rfl
    · rw [hb] at oab obc n2
      have nij : i ≠ j := fun e => orth_ne R oab (by rw [e])
      rcases h.cover (T c) with hc | ⟨k, hc⟩ | ⟨k, hc⟩
      · rcases fin1 i n1.1 with rfl | rfl
        · exact h.x_free _ hc (orth_symm oac)
        · rcases fin1 j n2.1 with rfl | rfl
          · exact h.x_free _ hc (orth_symm obc)
          · exact nij rfl
      · rw [hc] at oac obc n3
        have nik : i ≠ k := fun e => orth_ne R oac (by rw [e])
        have njk : j ≠ k := fun e => orth_ne R obc (by rw [e])
        rcases fin1 i n1.1 with rfl | rfl <;> rcases fin1 j n2.1 with rfl | rfl <;> rcases fin1 k n3.1 with rfl | rfl <;> simp_all
      · rw [hc] at oac n3
        obtain ⟨-, rfl⟩ := (h.one_edge i k).1 oac
        exact n3.2 rfl
    · rw [hb] at oab n2
      obtain ⟨-, rfl⟩ := (h.one_edge i j).1 oab
      exact n2.2 rfl
  have key_g : ∀ i, T a = g i → False := fun i e => by
    rw [e] at oab oac n1
    have i0 : i ≠ 0 := fun e => n1.2 (by rw [e])
    have nf : ∀ j, ¬Orth x (g i) (f j) := fun j o => i0 ((h.one_edge j i).1 (orth_symm o)).2
    have pair : ∀ d ∈ S, ∀ j, g j ≠ g 0 → i ≠ j → Orth x (g i) d → Orth x (g j) d → False := fun d hd j j0 hij h1 h2 => by
      have h1 := orth_symm h1; have h2 := orth_symm h2
      rcases fin0 i n1.2 with rfl | rfl <;> rcases fin0 j j0 with rfl | rfl
      exacts [hij rfl, both d hd h1 h2, both d hd h2 h1, hij rfl]
    rcases h.cover (T b) with hb | ⟨j, hb⟩ | ⟨j, hb⟩
    · rcases h.cover (T c) with hc | ⟨k, hc⟩ | ⟨k, hc⟩
      · exact nbc (ug _ hb _ hc i oab oac)
      · rw [hc] at oac; exact nf k oac
      · rw [hc] at oac obc n3
        exact pair _ hb k n3.2 (fun e => orth_ne R oac (by rw [e])) oab (orth_symm obc)
    · rw [hb] at oab; exact nf j oab
    · rw [hb] at oab obc n2
      have nij : i ≠ j := fun e => orth_ne R oab (by rw [e])
      rcases h.cover (T c) with hc | ⟨k, hc⟩ | ⟨k, hc⟩
      · exact pair _ hc j n2.2 nij oac obc
      · rw [hc] at oac; exact nf k oac
      · rw [hc] at oac obc n3
        have nik : i ≠ k := fun e => orth_ne R oac (by rw [e])
        have njk : j ≠ k := fun e => orth_ne R obc (by rw [e])
        rcases fin0 i n1.2 with rfl | rfl <;> rcases fin0 j n2.2 with rfl | rfl <;> rcases fin0 k n3.2 with rfl | rfl <;> simp_all
  rcases h.cover (T a) with h' | ⟨i, h'⟩ | ⟨i, h'⟩
  exacts [ha h', key_f i h', key_g i h']

/-- **The contact `p` is forced** (its difference from `s`, `t` is not used): if `p` is 0 in a colouring of the big group, `u` and `y` can be 1. -/
theorem forced_p (h : ContactPartition x S f g p q s t) (R : IsRays x) (hU : ¬∃ c, IsColouring x Set.univ c) : ForcedOneIn x S p := by
  refine ⟨h.u.1, fun c hc => ?_⟩
  by_contra hp
  have k1 : ∀ a ∈ c, ¬Orth x a (f 1) := fun a ha o => hp ((h.u.2 a (hc.subset ha)).1 o ▸ ha)
  have k2 : ∀ a ∈ c, ¬Orth x a (g 0) := fun a ha => h.y_free a (hc.subset ha)
  have k3 : ¬Orth x (f 1) (g 0) := fun o => absurd ((h.one_edge 1 0).1 o).1 (by decide)
  refine hU ⟨c ∪ {f 1, g 0}, Set.subset_univ _, ?_, fun T hT _ => ?_⟩
  · rintro a (ha | rfl | rfl) b (hb | rfl | rfl) hab o
    exacts [hc.not_orth a ha b hb hab o, k1 a ha o, k2 a ha o, k1 b hb (orth_symm o), hab rfl, k3 o, k2 b hb (orth_symm o), k3 (orth_symm o), hab rfl]
  · rcases h.meets R hT with h' | ⟨i, h' | h'⟩
    · obtain ⟨i, hi⟩ := hc.meets T hT h'; exact ⟨i, Or.inl hi⟩
    · exact ⟨i, Or.inr (Or.inl h')⟩
    · exact ⟨i, Or.inr (Or.inr h')⟩

/-- **All four contacts are forced ones of the big group**, repeated or not. -/
theorem forced_contacts (h : ContactPartition x S f g p q s t) (R : IsRays x) (hU : ¬∃ c, IsColouring x Set.univ c) :
    ForcedOneIn x S p ∧ ForcedOneIn x S q ∧ ForcedOneIn x S s ∧ ForcedOneIn x S t :=
  ⟨h.forced_p R hU, h.flip.forced_p R hU, h.swap.forced_p R hU, h.swap.flip.forced_p R hU⟩

/-- With four different contacts this is the `ExceptionalPartition` of `FourAngles`. -/
theorem exceptional (h : ContactPartition x S f g p q s t) (R : IsRays x) (hU : ¬∃ c, IsColouring x Set.univ c) (d : FourDifferent p q s t) :
    ExceptionalPartition x S f g p q s t where
  cover := h.cover
  f_out := h.f_out
  g_out := h.g_out
  f_inj := h.f_inj
  g_inj := h.g_inj
  apart := h.apart
  forced := h.forced_contacts R hU
  different := d
  bases := ⟨fun _ => R.ne_zero _, fun _ => R.ne_zero _, h.f_base, h.g_base, (h.one_edge 0 0).2 ⟨rfl, rfl⟩, (h.u.2 _ h.u.1).2 rfl,
    (h.v.2 _ h.v.1).2 rfl, (h.w.2 _ h.w.1).2 rfl, (h.z.2 _ h.z.1).2 rfl⟩

end ContactPartition

/-! ### From the groups to the contacts -/

theorem matching_symm {π : V → ι} (M : MatchingPartition x π) {v v' w : V} (h1 : Orth x v w) (h2 : Orth x v' w) (n1 : π v ≠ π w) (n2 : π v' ≠ π w) :
    v = v' := M.one_outside w v v' (orth_symm h1) (orth_symm h2) n1 n2

/-- No base crosses the groups. -/
theorem base_inside {π : V → ι} (R : IsRays x) (M : MatchingPartition x π) {T : Fin 3 → V} (hT : IsBase x T) (a b : Fin 3) : π (T a) = π (T b) := by
  by_contra hn
  have ab : a ≠ b := fun e => hn (by rw [e])
  obtain ⟨c, ac, bc⟩ := one_more a b
  by_cases h : π (T c) = π (T a)
  · exact orth_ne R (hT a c ac) (M.one_outside (T b) (T a) (T c) (hT b a ab.symm) (hT b c bc) hn (by rw [h]; exact hn))
  · exact orth_ne R (hT b c bc) (M.one_outside (T a) (T b) (T c) (hT a b ab) (hT a c ac) (Ne.symm hn) h)

/-- A group of three rays is a base. -/
theorem small_group [Finite V] {π : V → ι} (C : RayCritical x) (M : MatchingPartition x π) {i : ι} (h : {v | π v = i}.ncard = 3) :
    ∃ f : Fin 3 → V, IsBase x f ∧ ∀ v, π v = i ↔ ∃ a, v = f a := by
  obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (by rw [h]; decide : {v | π v = i}.ncard ≠ 0)
  obtain ⟨T, hT, k, hk⟩ := C.in_base v
  have sub : Set.range T ⊆ {v | π v = i} := by
    rintro _ ⟨a, rfl⟩
    show π (T a) = i
    rw [base_inside C.rays M hT a k, hk]; exact hv
  have e := Set.eq_of_subset_of_ncard_le sub (by
    rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ (base_inj C.rays hT), Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
  exact ⟨T, hT, fun v => ⟨fun hv => by
    obtain ⟨a, ha⟩ : v ∈ Set.range T := e ▸ hv
    exact ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => sub ⟨a, ha.symm⟩⟩⟩

/-- **From the sizes to the contacts** (all by hand in 072c): three groups, two of three rays.  Then the two small groups are bases with exactly one
right angle between them, and the other four of their rays have exactly one contact each with the big group, at **four different** rays.
Here, and only here, the matching property gives the difference. -/
theorem contacts_of_sizes [Finite V] {π : V → ι} (C : RayCritical x) (M : MatchingPartition x π) {i j k : ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (cov : ∀ v, π v = i ∨ π v = j ∨ π v = k) (hi : {v | π v = i}.ncard = 3) (hj : {v | π v = j}.ncard = 3) :
    ∃ f g p q s t, ContactPartition x {v | π v = k} f g p q s t ∧ FourDifferent p q s t := by
  obtain ⟨f₀, Bf, hf⟩ := small_group C M hi
  obtain ⟨g₀, Bg, hg⟩ := small_group C M hj
  -- every ray of the small bases has a neighbour outside its group
  have out : ∀ {l : ι} {h : Fin 3 → V}, IsBase x h → (∀ v, π v = l ↔ ∃ a, v = h a) → ∀ a, ∃ w, Orth x (h a) w ∧ π w ≠ l := fun {l h} Bh hh a => by
    obtain ⟨w, h1, h2⟩ := C.third Bh a
    exact ⟨w, h1, fun e => by obtain ⟨b, hb⟩ := (hh w).1 e; exact h2 b hb⟩
  have πf₀ : ∀ a, π (f₀ a) = i := fun a => (hf _).2 ⟨a, rfl⟩
  have πg₀ : ∀ a, π (g₀ a) = j := fun a => (hg _).2 ⟨a, rfl⟩
  -- not all three neighbours of the first base lie in the big group
  obtain ⟨a, b, oab⟩ : ∃ a b, Orth x (f₀ a) (g₀ b) := by
    by_contra hn
    push Not at hn
    choose n h1 h2 using out Bf hf
    have h3 : ∀ a, π (n a) = k := fun a => by
      rcases cov (n a) with h | h | h
      · exact absurd h (h2 a)
      · obtain ⟨b, hb⟩ := (hg _).1 h
        exact absurd (hb ▸ h1 a) (hn a b)
      · exact h
    have sub : Set.range (fun a => (f₀ a, n a)) ⊆ {e : V × V | π e.1 = i ∧ π e.2 = k ∧ Orth x e.1 e.2} := by
      rintro _ ⟨a, rfl⟩; exact ⟨πf₀ a, h3 a, h1 a⟩
    have c := (Set.ncard_le_ncard sub (Set.toFinite _)).trans (M.two_between i k ik)
    rw [← Set.image_univ, Set.ncard_image_of_injective _ (fun a b e => base_inj C.rays Bf (congrArg Prod.fst e)), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin] at c
    omega
  -- number the bases so that this is the pair `0, 0`
  let f := f₀ ∘ Equiv.swap 0 a
  let g := g₀ ∘ Equiv.swap 0 b
  have Bf : IsBase x f := fun c d hcd => Bf _ _ fun e => hcd ((Equiv.injective _) e)
  have Bg : IsBase x g := fun c d hcd => Bg _ _ fun e => hcd ((Equiv.injective _) e)
  have hf : ∀ v, π v = i ↔ ∃ c, v = f c := fun v => (hf v).trans ⟨fun ⟨c, hc⟩ => ⟨Equiv.swap 0 a c, by simp [f, hc]⟩, fun ⟨c, hc⟩ => ⟨_, hc⟩⟩
  have hg : ∀ v, π v = j ↔ ∃ c, v = g c := fun v => (hg v).trans ⟨fun ⟨c, hc⟩ => ⟨Equiv.swap 0 b c, by simp [g, hc]⟩, fun ⟨c, hc⟩ => ⟨_, hc⟩⟩
  have o00 : Orth x (f 0) (g 0) := by simpa [f, g] using oab
  have πf : ∀ a, π (f a) = i := fun a => (hf _).2 ⟨a, rfl⟩
  have πg : ∀ a, π (g a) = j := fun a => (hg _).2 ⟨a, rfl⟩
  have fi := base_inj C.rays Bf
  have gi := base_inj C.rays Bg
  have apart : ∀ a b, f a ≠ g b := fun a b e => ij (by rw [← πf a, e, πg])
  have edge : ∀ a b, Orth x (f a) (g b) ↔ a = 0 ∧ b = 0 := fun a b => by
    refine ⟨fun o => ?_, by rintro ⟨rfl, rfl⟩; exact o00⟩
    by_cases a0 : a = 0
    · subst a0
      exact ⟨rfl, gi (M.one_outside (f 0) _ _ o o00 (by rw [πf, πg]; exact ij.symm) (by rw [πf, πg]; exact ij.symm))⟩
    by_cases b0 : b = 0
    · subst b0
      exact ⟨fi (matching_symm M o o00 (by rw [πf, πg]; exact ij) (by rw [πf, πg]; exact ij)), rfl⟩
    -- a second edge would close a four-cycle
    exact (no_square C.rays (a := f a) (b := g 0) (c := f 0) (d := g b) (apart a 0) (apart 0 b) (Bf 0 a (Ne.symm a0)) o00 (orth_symm o) (Bg b 0 b0)).elim
  -- the other neighbours lie in the big group
  have cf : ∀ a, a ≠ 0 → ∃ n, π n = k ∧ ∀ d, π d = k → (Orth x d (f a) ↔ d = n) := fun a a0 => by
    obtain ⟨n, h1, h2⟩ := out Bf hf a
    have h3 : π n = k := by
      rcases cov n with h | h | h
      · exact absurd h h2
      · obtain ⟨b, hb⟩ := (hg _).1 h
        exact absurd ((edge a b).1 (hb ▸ h1)).1 a0
      · exact h
    exact ⟨n, h3, fun d hd => ⟨fun o => M.one_outside (f a) d n (orth_symm o) h1 (by rw [πf, hd]; exact ik.symm) (by rw [πf, h3]; exact ik.symm),
      fun e => e ▸ orth_symm h1⟩⟩
  have cg : ∀ a, a ≠ 0 → ∃ n, π n = k ∧ ∀ d, π d = k → (Orth x d (g a) ↔ d = n) := fun a a0 => by
    obtain ⟨n, h1, h2⟩ := out Bg hg a
    have h3 : π n = k := by
      rcases cov n with h | h | h
      · obtain ⟨b, hb⟩ := (hf _).1 h
        exact absurd ((edge b a).1 (orth_symm (hb ▸ h1))).2 a0
      · exact absurd h h2
      · exact h
    exact ⟨n, h3, fun d hd => ⟨fun o => M.one_outside (g a) d n (orth_symm o) h1 (by rw [πg, hd]; exact jk.symm) (by rw [πg, h3]; exact jk.symm),
      fun e => e ▸ orth_symm h1⟩⟩
  obtain ⟨p, p1, p2⟩ := cf 1 (by decide)
  obtain ⟨q, q1, q2⟩ := cf 2 (by decide)
  obtain ⟨s, s1, s2⟩ := cg 1 (by decide)
  obtain ⟨t, t1, t2⟩ := cg 2 (by decide)
  refine ⟨f, g, p, q, s, t, ⟨fun v => ?_, fun a h => ik ((πf a).symm.trans h), fun a h => jk ((πg a).symm.trans h), fi, gi, apart, Bf, Bg, edge,
    fun d hd o => ?_, fun d hd o => ?_, ⟨p1, p2⟩, ⟨q1, q2⟩, ⟨s1, s2⟩, ⟨t1, t2⟩⟩, ?_⟩
  · rcases cov v with h | h | h
    exacts [Or.inr (Or.inl ((hf v).1 h)), Or.inr (Or.inr ((hg v).1 h)), Or.inl h]
  · have hd : π d = k := hd
    have := M.one_outside (f 0) d (g 0) (orth_symm o) o00 (by rw [πf, hd]; exact ik.symm) (by rw [πf, πg]; exact ij.symm)
    exact jk (by rw [← hd, this, πg])
  · have hd : π d = k := hd
    have := M.one_outside (g 0) d (f 0) (orth_symm o) (orth_symm o00) (by rw [πg, hd]; exact jk.symm) (by rw [πf, πg]; exact ij)
    exact ik (by rw [← hd, this, πf])
  · -- a repeated contact would have two neighbours outside its group
    have two : ∀ {n a b : V}, π n = k → Orth x n a → Orth x n b → π a ≠ k → π b ≠ k → a = b := fun hn h1 h2 h3 h4 =>
      M.one_outside _ _ _ h1 h2 (by rw [hn]; exact h3) (by rw [hn]; exact h4)
    have kf : ∀ a, π (f a) ≠ k := fun a => by rw [πf]; exact ik
    have kg : ∀ a, π (g a) ≠ k := fun a => by rw [πg]; exact jk
    have ep := (p2 p p1).2 rfl; have eq := (q2 q q1).2 rfl; have es := (s2 s s1).2 rfl; have et := (t2 t t1).2 rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact absurd (fi (two p1 ep eq (kf 1) (kf 2))) (by decide)
    · exact apart 1 1 (two p1 ep es (kf 1) (kg 1))
    · exact apart 1 2 (two p1 ep et (kf 1) (kg 2))
    · exact apart 2 1 (two q1 eq es (kf 2) (kg 1))
    · exact apart 2 2 (two q1 eq et (kf 2) (kg 2))
    · exact absurd (gi (two s1 es et (kg 1) (kg 2))) (by decide)

end NoMatchingPartition
