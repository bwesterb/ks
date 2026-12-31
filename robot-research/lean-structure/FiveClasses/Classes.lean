import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! # Square classes as a group, and uncolourable relations -/

namespace FiveClasses

/-! ### The group `ℚ* / ℚ*²` -/

abbrev G : Type := ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range

noncomputable def cls (q : ℚ) : G := if h : q = 0 then 1 else QuotientGroup.mk (Units.mk0 q h)

theorem cls_of {q : ℚ} (h : q ≠ 0) : cls q = QuotientGroup.mk (Units.mk0 q h) := dif_neg h

theorem cls_mul {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : cls (a * b) = cls a * cls b := by
  rw [cls_of ha, cls_of hb, cls_of (mul_ne_zero ha hb), ← QuotientGroup.mk_mul, Units.mk0_mul]

theorem cls_eq_one {a : ℚ} (ha : a ≠ 0) : cls a = 1 ↔ ∃ r : ℚ, a = r ^ 2 := by
  rw [cls_of ha, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, by have := congrArg Units.val hu; simpa using this.symm⟩
  · rintro ⟨r, hr⟩
    have : r ≠ 0 := by rintro rfl; exact ha (by simpa using hr)
    exact ⟨Units.mk0 r this, Units.ext (by simpa using hr.symm)⟩

theorem cls_sq (r : ℚ) : cls (r ^ 2) = 1 := by
  by_cases h : r = 0
  · subst h; simp [cls]
  · exact (cls_eq_one (pow_ne_zero 2 h)).2 ⟨r, rfl⟩

theorem cls_one : cls 1 = 1 := by simpa using cls_sq 1

theorem self_mul (g : G) : g * g = 1 := by
  induction g using QuotientGroup.induction_on with
  | H u => rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]; exact ⟨u, by simp [sq]⟩

theorem mul_cancel (g h : G) : g * (g * h) = h := by rw [← mul_assoc, self_mul, one_mul]

theorem eq_of_mul {g h : G} (e : g * h = 1) : g = h := by
  have := mul_cancel g h; rwa [e, mul_one] at this

theorem mul_eq_iff {g h k : G} : g * h = k ↔ h = g * k :=
  ⟨fun e => by rw [← e, mul_cancel], fun e => by rw [e, mul_cancel]⟩

theorem cls_eq {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : cls a = cls b ↔ ∃ r : ℚ, a * b = r ^ 2 := by
  rw [← cls_eq_one (mul_ne_zero ha hb), cls_mul ha hb]
  exact ⟨fun e => by rw [e, self_mul], eq_of_mul⟩

theorem cls_mul_sq {a r : ℚ} (hr : r ≠ 0) : cls (a * r ^ 2) = cls a := by
  by_cases ha : a = 0
  · rw [ha, zero_mul]
  · rw [cls_mul ha (pow_ne_zero 2 hr), cls_sq, mul_one]

/-- Every nonzero whole number is squarefree times a square. -/
theorem exists_squarefree {a : ℚ} (ha : 0 < a) : ∃ s : ℕ, Squarefree s ∧ ∃ r : ℚ, r ≠ 0 ∧ a = s * r ^ 2 := by
  obtain ⟨s, t, h, hs⟩ := Nat.sq_mul_squarefree (a.num.toNat * a.den)
  have hn : (0 : ℤ) < a.num := Rat.num_pos.2 ha
  have h1 : ((a.num.toNat : ℕ) : ℚ) = a.num := by exact_mod_cast Int.toNat_of_nonneg hn.le
  have hd : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have h2 : (t : ℚ) ^ 2 * s = a.num * a.den := by rw [← h1]; exact_mod_cast h
  have h3 : (a.num : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
  have ht : (t : ℚ) ≠ 0 := by
    intro e
    rw [e, h3] at h2
    have : a * a.den * a.den ≠ 0 := by positivity
    exact this (by rw [← h2]; ring)
  refine ⟨s, hs, t / a.den, div_ne_zero ht hd, ?_⟩
  rw [h3] at h2
  field_simp
  linear_combination -h2

/-- A class has only one squarefree representative. -/
theorem sqf_inj {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) (h : cls a = cls b) : a = b := by
  obtain ⟨r, hr⟩ := (cls_eq (by exact_mod_cast ha.ne_zero) (by exact_mod_cast hb.ne_zero)).1 h
  have : IsSquare ((a * b : ℕ) : ℚ) := ⟨r, by push_cast; rw [hr, sq]⟩
  obtain ⟨k, hk⟩ := Rat.isSquare_natCast_iff.1 this
  rw [← sq] at hk
  have key : ∀ a b : ℕ, Squarefree a → Squarefree b → a * b = k ^ 2 → b ∣ a := by
    intro a b ha hb h
    have d1 : a ∣ k := (ha.dvd_pow_iff_dvd two_ne_zero).1 ⟨b, h.symm⟩
    obtain ⟨m, rfl⟩ := d1
    have e : b = a * m ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha.ne_zero); rw [h]; ring
    have u : IsUnit m := hb m ⟨a, by rw [e]; ring⟩
    rw [e, Nat.isUnit_iff.1 u]; simp
  exact Nat.dvd_antisymm (key b a hb ha (by rw [mul_comm]; exact hk)) (key a b ha hb hk)

/-! ### Colourings for a relation `R` ("at a right angle") -/

variable {V : Type}

/-- No set without two related members meets every three pairwise related elements. -/
def NoCol (R : V → V → Prop) : Prop := ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, ¬R v w) →
  ∃ u v w, R u v ∧ R u w ∧ R v w ∧ u ∉ c ∧ v ∉ c ∧ w ∉ c

/-- What we use of a system in which no ray can be left out. -/
structure Tight (R : V → V → Prop) : Prop where
  nocol : NoCol R
  base : ∀ v, ∃ y z, R v y ∧ R v z ∧ R y z
  turn : ∀ v, ∃ y z, R v y ∧ R v z ∧ y ≠ z ∧ ¬R y z

/-- A finite uncolourable family has a tight part.  `uniq`: a common neighbour of two related elements is unique. -/
theorem exists_tight {R : V → V → Prop} (symm : ∀ v w, R v w → R w v) (irr : ∀ v, ¬R v v)
    (uniq : ∀ v p q n, R v p → R v q → R p q → R v n → R p n → n = q)
    (s₀ : Finset V) (h₀ : NoCol fun v w : s₀ => R v w) :
    ∃ s : Finset V, Tight fun v w : s => R v w := by
  classical
  obtain ⟨s, hs, hmin⟩ := WellFounded.has_min (r := fun a b : Finset V => a < b) wellFounded_lt
    {s | NoCol fun v w : s => R v w} ⟨s₀, h₀⟩
  suffices h : (∀ v : s, ∃ y z : s, R v y ∧ R v z ∧ R y z) ∧ ∀ v : s, ∃ y z : s, R v y ∧ R v z ∧ y ≠ z ∧ ¬R y z from
    ⟨s, hs, h.1, h.2⟩
  -- a colouring of `s` without `v`
  have key : ∀ v : s, ∃ c : Set V, (∀ a ∈ c, a ∈ s ∧ a ≠ v) ∧ (∀ a ∈ c, ∀ b ∈ c, ¬R a b) ∧
      ∀ a ∈ s, ∀ b ∈ s, ∀ d ∈ s, a ≠ v → b ≠ v → d ≠ v → R a b → R a d → R b d → a ∈ c ∨ b ∈ c ∨ d ∈ c := by
    intro v
    have h := hmin (s.erase v)
    by_contra hc
    refine h ?_ (Finset.erase_ssubset v.2)
    intro c hc'
    by_contra hn
    push Not at hn
    refine hc ⟨Subtype.val '' c, ?_, ?_, ?_⟩
    · rintro _ ⟨a, -, rfl⟩
      exact ⟨Finset.mem_of_mem_erase a.2, Finset.ne_of_mem_erase a.2⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact hc' a ha b hb
    · intro a ha b hb d hd av bv dv h1 h2 h3
      by_contra hh
      push Not at hh
      have m := hn ⟨a, Finset.mem_erase.2 ⟨av, ha⟩⟩ ⟨b, Finset.mem_erase.2 ⟨bv, hb⟩⟩
        ⟨d, Finset.mem_erase.2 ⟨dv, hd⟩⟩ h1 h2 h3 (fun i => hh.1 ⟨_, i, rfl⟩) (fun i => hh.2.1 ⟨_, i, rfl⟩)
      exact hh.2.2 ⟨_, m, rfl⟩
  have base : ∀ v : s, ∃ y z : s, R v y ∧ R v z ∧ R y z := by
    intro v
    by_contra hno
    obtain ⟨c, h1, h2, h3⟩ := key v
    obtain ⟨a, b, d, ab, ad, bd, ha, hb, hd⟩ := hs {a | (a : V) ∈ c} (fun a ha b hb => h2 a ha b hb)
    have av : (a : V) ≠ v := fun e => hno ⟨b, d, by rw [← e]; exact ab, by rw [← e]; exact ad, bd⟩
    have bv : (b : V) ≠ v := fun e => hno ⟨a, d, by rw [← e]; exact symm _ _ ab, by rw [← e]; exact bd, ad⟩
    have dv : (d : V) ≠ v := fun e => hno ⟨a, b, by rw [← e]; exact symm _ _ ad, by rw [← e]; exact symm _ _ bd, ab⟩
    rcases h3 a a.2 b b.2 d d.2 av bv dv ab ad bd with h | h | h
    exacts [ha h, hb h, hd h]
  refine ⟨base, fun v => ?_⟩
  obtain ⟨y, z, vy, vz, yz⟩ := base v
  by_contra hno
  push Not at hno
  have nb : ∀ n : s, R v n → n = y ∨ n = z := by
    intro n hn
    by_cases e : n = y
    · exact Or.inl e
    · exact Or.inr (Subtype.ext (uniq v y z n vy vz yz hn (symm _ _ (hno n y hn vy e))))
  obtain ⟨c, h1, h2, h3⟩ := key v
  by_cases hyz : (y : V) ∈ c ∨ (z : V) ∈ c
  · obtain ⟨a, b, d, ab, ad, bd, ha, hb, hd⟩ := hs {a | (a : V) ∈ c} (fun a ha b hb => h2 a ha b hb)
    have go : ∀ b d : s, R v b → R v d → R b d → b.1 ∉ c → d.1 ∉ c → False := by
      intro b d vb vd bd hb hd
      rcases nb b vb with rfl | rfl <;> rcases nb d vd with rfl | rfl
      · exact irr _ bd
      · exact hyz.elim hb hd
      · exact hyz.elim hd hb
      · exact irr _ bd
    have av : (a : V) ≠ v := fun e => go b d (by rw [← e]; exact ab) (by rw [← e]; exact ad) bd hb hd
    have bv : (b : V) ≠ v := fun e => go a d (by rw [← e]; exact symm _ _ ab) (by rw [← e]; exact bd) ad ha hd
    have dv : (d : V) ≠ v := fun e => go a b (by rw [← e]; exact symm _ _ ad) (by rw [← e]; exact symm _ _ bd) ab ha hb
    rcases h3 a a.2 b b.2 d d.2 av bv dv ab ad bd with h | h | h
    exacts [ha h, hb h, hd h]
  · push Not at hyz
    obtain ⟨a, b, d, ab, ad, bd, ha, hb, hd⟩ := hs {a | (a : V) ∈ c ∨ a = v} (by
      rintro a (ha | rfl) b (hb | rfl) h
      · exact h2 a ha b hb h
      · rcases nb a (symm _ _ h) with rfl | rfl
        exacts [hyz.1 ha, hyz.2 ha]
      · rcases nb b h with rfl | rfl
        exacts [hyz.1 hb, hyz.2 hb]
      · exact irr _ h)
    simp only [Set.mem_ofPred_eq, not_or] at ha hb hd
    have ne : ∀ a : s, a ≠ v → (a : V) ≠ v := fun a h e => h (Subtype.ext e)
    rcases h3 a a.2 b b.2 d d.2 (ne a ha.2) (ne b hb.2) (ne d hd.2) ab ad bd with h | h | h
    exacts [ha.1 h, hb.1 h, hd.1 h]

end FiveClasses
