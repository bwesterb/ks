/- Copied from the library SwitchCycles (M175, math-model 051m); only the namespace and the imports are changed. -/
import WindingNumber.Switch.Flow

/-! Covers of a demand by simple cycles, with return loops of cost one: strong and weak duality. -/

open Classical
attribute [-instance] Sum.instBEq instDecidableEqSum
set_option linter.unusedSectionVars false

namespace WindingNumber

variable {G A : Type} [Fintype G] [Fintype A] {s t : A → G} {ℓ : A → ℤ} {c : G → ℕ}

theorem sum_count {B : Type} (q : G → ℤ) (r : B → G) (l : List B) : ∑ g, ((l.map r).count g : ℤ) * q g = (l.map fun b => q (r b)).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.count_cons, List.sum_cons, ← ih, beq_iff_eq]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib]
    rw [add_comm]; congr 1; simp

theorem sum_visits {B : Type} (q : G → ℤ) (r : B → G) (L : List (List B)) :
    ∑ g, (visits r L g : ℤ) * q g = (L.map fun l => (l.map fun b => q (r b)).sum).sum := by
  unfold visits
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib, sum_count]
    rw [ih]

/-- **Weak duality**: every cover costs at least `∑ c z`. -/
theorem weak {L : List (List (A ⊕ G))} (hL : IsCover (src s) (tgt t) c L) {h z : G → ℤ} (hd : IsDual s t ℓ h z) :
    ∑ g, (c g : ℤ) * z g ≤ totalCost (price ℓ) L := by
  calc ∑ g, (c g : ℤ) * z g ≤ ∑ g, (visits (src s) L g : ℤ) * z g :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hL.2 g) (hd.zero_le g)
    _ = (L.map fun l => (l.map fun b => z (src s b)).sum).sum := sum_visits z _ L
    _ ≤ totalCost (price ℓ) L := by
        refine List.sum_le_sum fun l hl => ?_
        obtain ⟨-, -, u, hw⟩ := hL.1 l hl
        have h1 := walk_sum (fun g => h g + z g) hw
        rw [sub_self] at h1
        have h2 : (l.map fun b => z (src s b) + ((h (tgt t b) + z (tgt t b)) - (h (src s b) + z (src s b)))).sum ≤
            (l.map (price ℓ)).sum := by
          refine List.sum_le_sum fun b _ => ?_
          rcases b with a | g
          · have := hd.arrow a
            simp only [src, tgt, price, Sum.elim_inl]; linarith
          · have := hd.le_one g
            simp only [src, tgt, price, Sum.elim_inr, id]; linarith
        rw [List.sum_map_add, h1, add_zero] at h2
        exact h2

/-- Sources and targets after every vertex is split into an inlet `inl g` and an outlet `inr g`. -/
def splitS (s : A → G) : G ⊕ (A ⊕ G) → G ⊕ G := Sum.elim Sum.inl fun e => Sum.inr (src s e)
def splitT (t : A → G) : G ⊕ (A ⊕ G) → G ⊕ G := Sum.elim Sum.inr fun e => Sum.inl (tgt t e)

theorem split_out (f : G ⊕ (A ⊕ G) → ℤ) (g : G) : (∑ a with splitS s a = Sum.inl g, f a) = f (Sum.inl g) ∧
    (∑ a with splitT t a = Sum.inr g, f a) = f (Sum.inl g) ∧
    (∑ a with splitS s a = Sum.inr g, f a) = ∑ e with src s e = g, f (Sum.inr e) ∧
    (∑ a with splitT t a = Sum.inl g, f a) = ∑ e with tgt t e = g, f (Sum.inr e) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Finset.sum_filter, Fintype.sum_sum_type] <;>
    simp [splitS, splitT, Finset.sum_filter]

theorem loops (r : A → G) (c : G → ℕ) (g : G) :
    ∑ e with (Sum.elim r id : A ⊕ G → G) e = g, (Sum.elim (fun _ => 0) (fun g => (c g : ℤ)) : A ⊕ G → ℤ) e = c g := by
  refine (Finset.sum_eq_single (Sum.inr g) ?_ ?_).trans rfl
  · rintro (a | b) hb n
    · rfl
    · exact absurd (congrArg Sum.inr (by simpa using hb : b = g)) n
  · intro h; exact absurd (by simp) h

/-- **Strong duality.**  For costs `≥ 0` and any demand `c` there are a cover by simple cycles (of arrows and return loops)
and a dual `h`, `z` with the same value.  So the cover is as cheap as possible. -/
theorem strong (s t : A → G) (ℓ : A → ℤ) (c : G → ℕ) (hℓ : ∀ a, 0 ≤ ℓ a) :
    ∃ L h z, IsCover (src s) (tgt t) c L ∧ IsDual s t ℓ h z ∧ totalCost (price ℓ) L = ∑ g, (c g : ℤ) * z g := by
  let low : G ⊕ (A ⊕ G) → ℤ := Sum.elim (fun g => (c g : ℤ)) fun _ => 0
  let q : G ⊕ (A ⊕ G) → ℤ := Sum.elim (fun _ => 0) (price ℓ)
  have start : IsCirculation (splitS s) (splitT t) low (Sum.elim (fun g => (c g : ℤ)) (Sum.elim (fun _ => 0) fun g => (c g : ℤ))) := by
    constructor
    · rintro (g | a | g) <;> simp [low]
    · rintro (g | g)
      · obtain ⟨h1, -, -, h4⟩ := split_out (s := s) (t := t) (Sum.elim (fun g => (c g : ℤ)) (Sum.elim (fun _ => 0) fun g => (c g : ℤ))) g
        rw [h1, h4]; exact loops t c g
      · obtain ⟨-, h2, h3, -⟩ := split_out (s := s) (t := t) (Sum.elim (fun g => (c g : ℤ)) (Sum.elim (fun _ => 0) fun g => (c g : ℤ))) g
        rw [h2, h3]; exact (loops s c g).symm
  obtain ⟨f, hf, d, h1, h2⟩ := optimum q (by rintro (g | a | g) <;> simp [q, price, hℓ]) (by rintro (g | a | g) <;> simp [low]) ⟨_, start⟩
  have hs := slack hf h2
  have io : ∀ g, f (Sum.inl g) = ∑ e with src s e = g, f (Sum.inr e) := fun g => by
    have := hf.conserved (Sum.inr g)
    rwa [(split_out (s := s) (t := t) f g).2.1, (split_out (s := s) (t := t) f g).2.2.1] at this
  have ii : ∀ g, ∑ e with tgt t e = g, f (Sum.inr e) = f (Sum.inl g) := fun g => by
    have := hf.conserved (Sum.inl g)
    rwa [(split_out (s := s) (t := t) f g).1, (split_out (s := s) (t := t) f g).2.2.2] at this
  have hf' : IsCirculation (src s) (tgt t) 0 fun e => f (Sum.inr e) :=
    ⟨fun e => hf.low_le (Sum.inr e), fun g => by rw [ii, io]⟩
  obtain ⟨L, k1, k2⟩ := decompose _ _ hf' (Int.self_le_toNat _)
  have vis : ∀ g, (visits (src s) L g : ℤ) = f (Sum.inl g) := by
    intro g
    have k := sum_visits (fun g' => if g' = g then (1 : ℤ) else 0) (src s) L
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at k
    rw [k, io g, Finset.sum_filter]
    have e := sum_visits (fun e => if src s e = g then (1 : ℤ) else 0) (id : A ⊕ G → A ⊕ G) L
    simp only [id] at e
    rw [← e]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [k2 a]; simp [visits]
  refine ⟨L, fun g => d (Sum.inr g), fun g => d (Sum.inl g) - d (Sum.inr g), ⟨k1, fun g => ?_⟩, ⟨fun g => ?_, fun g => ?_, fun a => ?_⟩, ?_⟩
  · have := hf.low_le (Sum.inl g)
    rw [← vis] at this
    have h : (c g : ℤ) ≤ visits (src s) L g := this
    exact_mod_cast h
  · have := h1 (Sum.inl g)
    simp only [splitS, splitT, q, Sum.elim_inl, add_zero] at this; linarith
  · have := h1 (Sum.inr (Sum.inr g))
    simp only [splitS, splitT, q, src, tgt, price, Sum.elim_inr, id] at this; linarith
  · have := h1 (Sum.inr (Sum.inl a))
    simp only [splitS, splitT, q, src, tgt, price, Sum.elim_inr, Sum.elim_inl] at this; linarith
  · have e := sum_visits (price ℓ) (id : A ⊕ G → A ⊕ G) L
    simp only [id] at e
    unfold totalCost cost
    rw [← e]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type (fun a => low a * _)] at hs
    simp only [q, low, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add, zero_mul, add_zero, splitS, splitT] at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [k2 a]; simp [visits]

end WindingNumber
