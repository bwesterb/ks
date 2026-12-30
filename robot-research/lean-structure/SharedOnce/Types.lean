import OddCycles.Rings

/-!
# Four odd rings: every type is rare

Four odd rings give every ray a type in `{0,1}⁴`.  Every linear function `≠ 0` of the types has the value 1 on at least five rays.
If `s ≠ 0` is a type, then at least eleven rays have another type: three different odd rings among the sums of the four rings avoid
exactly the rays of type `s`, and three odd rings need eleven rays (045b, `OddCycles.no_net`).
-/

open scoped InnerProductSpace
open TriangleRules
open OddCycles

namespace SharedOnce

/-- Types: on which of the four rings. -/
abbrev F := Bool × Q

def plus (s t : F) : F := (s.1 ^^ t.1, add s.2 t.2)
def zero : F := (false, o)
def full : F := (true, true, true, true)

/-- The linear functions. -/
def dot (a t : F) : Bool := (a.1 && t.1) ^^ ((a.2.1 && t.2.1) ^^ ((a.2.2.1 && t.2.2.1) ^^ (a.2.2.2 && t.2.2.2)))

/-- `true` for a sum of an odd number of rings. -/
def wt (a : F) : Bool := dot a full

/-- `a`, `b`, `c` are different odd sums of rings, and `s` is the only type `≠ 0` that they avoid. -/
def Avoids (s a b c : F) : Prop := (wt a = true ∧ wt b = true ∧ wt c = true) ∧ (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
  ∀ t : F, ((dot a t, dot b t, dot c t) : Q) = o ↔ t = zero ∨ t = s

instance (s a b c : F) : Decidable (Avoids s a b c) := by unfold Avoids; infer_instance

/-- For every type, three odd sums of rings that avoid only this type. -/
lemma avoid : ∀ s : F, s ≠ zero → s ≠ full → ∃ a b c : F, Avoids s a b c := by decide +kernel

lemma dot_plus : ∀ a s t : F, dot a (plus s t) = (dot a s ^^ dot a t) := by decide +kernel

lemma dot_add : ∀ a b t : F, (dot a t ^^ dot b t) = dot (plus a b) t := by decide +kernel

lemma plus_left : ∀ s t : F, plus s (plus zero t) = zero → t = s := by decide +kernel

lemma plus_right : ∀ s t : F, plus s (plus t zero) = zero → t = s := by decide +kernel

lemma plus_ne : ∀ a b : F, a ≠ b → plus a b ≠ zero := by decide +kernel

/-- The seven sums of an even number of rings. -/
lemma even_count' : ∀ t : F, (Finset.univ.filter fun a : F => (a ≠ zero ∧ wt a = false) ∧ dot a t = true).card =
    if t = zero ∨ t = full then 0 else 4 := by decide +kernel

lemma even_card' : (Finset.univ.filter fun a : F => a ≠ zero ∧ wt a = false).card = 7 := by decide +kernel

open Classical

lemma even_count (t : F) : (Finset.univ.filter fun a : F => (a ≠ zero ∧ wt a = false) ∧ dot a t = true).card =
    if t = zero ∨ t = full then 0 else 4 := by convert even_count' t

lemma even_card : (Finset.univ.filter fun a : F => a ≠ zero ∧ wt a = false).card = 7 := by convert even_card'

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- As `OddCycles.Net`, with four rings. -/
structure Web (T : Finset (Finset V)) (U : Finset V) (q : V → F) : Prop where
  mem : ∀ v, v ∈ U ↔ q v ≠ zero
  two : ∀ v ∈ U, (linked T v).card = 2
  par : ∀ v ∈ U, ∀ A ∈ linked T v, ∀ u ∈ A, ∀ w ∈ A, v ≠ u → v ≠ w → u ≠ w → plus (q v) (plus (q u) (q w)) = zero

lemma parity (U : Finset V) (f g : V → Bool) : decide (Odd (U.filter fun v => (f v ^^ g v) = true).card) =
    (decide (Odd (U.filter fun v => f v = true).card) ^^ decide (Odd (U.filter fun v => g v = true).card)) := by
  have e : (U.filter fun v => (f v ^^ g v) = true).card + 2 * (U.filter fun v => f v = true ∧ g v = true).card =
      (U.filter fun v => f v = true).card + (U.filter fun v => g v = true).card := by
    simp only [Finset.card_filter, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases f v <;> cases g v <;> simp
  by_cases h1 : Odd (U.filter fun v => f v = true).card <;> by_cases h2 : Odd (U.filter fun v => g v = true).card <;>
    simp only [h1, h2, decide_true, decide_false, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false, decide_eq_true_eq,
      decide_eq_false_iff_not] <;> rw [Nat.odd_iff] at * <;> omega

/-- The rays with value 1 of a linear function. -/
noncomputable def on (U : Finset V) (q : V → F) (a : F) : Finset V := U.filter fun v => dot a (q v) = true

section
variable (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {U : Finset V} {q : V → F} (hN : Web T U q)
include hx hT hN

omit hx hT in
/-- Three linear functions give a net. -/
lemma net (a b c : F) : Net T (U.filter fun v => ((dot a (q v), dot b (q v), dot c (q v)) : Q) ≠ o)
    (fun v => (dot a (q v), dot b (q v), dot c (q v))) := by
  refine ⟨fun v => ?_, fun v hv => hN.two v (Finset.mem_filter.1 hv).1, fun v hv A hA u hu w hw h1 h2 h3 => ?_⟩
  · rw [Finset.mem_filter, and_iff_right_of_imp]
    intro h
    refine (hN.mem v).2 fun e => h ?_
    rw [e]
    simp [dot, zero, o]
  · have p := hN.par v (Finset.mem_filter.1 hv).1 A hA u hu w hw h1 h2 h3
    have g : ∀ d : F, (dot d (q v) ^^ (dot d (q u) ^^ dot d (q w))) = false := fun d => by
      rw [← dot_plus, ← dot_plus, p]; simp [dot, zero, o]
    exact Prod.ext (g a) (Prod.ext (g b) (g c))

/-- Each function `≠ 0` that is 1 somewhere is 1 on five rays. -/
lemma on_five (a : F) (h : (on U q a).Nonempty) : 5 ≤ (on U q a).card := by
  have N := net hN a zero zero
  have e : on U q a = (U.filter fun v => ((dot a (q v), dot zero (q v), dot zero (q v)) : Q) ≠ o).filter
      fun v => (fun s : Q => s.1) (dot a (q v), dot zero (q v), dot zero (q v)) = true := by
    ext v; simp only [on, Finset.mem_filter, o, ne_eq, Prod.mk.injEq, not_and]
    exact ⟨fun h => ⟨⟨h.1, fun e => by rw [h.2] at e; exact absurd e (by simp)⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [e] at h ⊢
  exact N.count hx hT (fun s => s.1) rfl (fun _ _ => rfl) (Finset.card_pos.2 h).ne'

/-- **Every type is missed by eleven rays.** -/
theorem rare (ne : ∀ a, a ≠ zero → (on U q a).Nonempty) (od : ∀ a, wt a = true → Odd (on U q a).card)
    (ev : ∀ a, wt a = false → Even (on U q a).card) {s : F} (hs : s ≠ zero) : (U.filter fun v => q v = s).card + 11 ≤ U.card := by
  have U0 : ∀ v ∈ U, q v ≠ zero := fun v hv => (hN.mem v).1 hv
  have cp := Finset.card_filter_add_card_filter_not (s := U) (fun v => q v = s)
  suffices h : 11 ≤ (U.filter fun v => ¬q v = s).card by omega
  by_cases hf : s = full
  · subst hf
    have c : ∑ a : F with a ≠ zero ∧ wt a = false, (on U q a).card = ∑ v ∈ U, if ¬q v = full then 4 else 0 := by
      have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Finset.univ.filter fun a : F => a ≠ zero ∧ wt a = false) (t := U)
        (fun a v => dot a (q v) = true)
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (this.trans (Finset.sum_congr rfl fun v hv => ?_))
      · rfl
      · rw [Finset.bipartiteBelow, Finset.filter_filter, even_count]
        have := U0 v hv
        by_cases h : q v = full <;> simp [h, this]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at c
    have := Finset.card_nsmul_le_sum (Finset.univ.filter fun a : F => a ≠ zero ∧ wt a = false) (fun a => (on U q a).card) 6 fun a ha => by
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ha
      have := on_five hx hT hN a (ne a h1)
      obtain ⟨k, hk⟩ := ev a h2
      omega
    rw [even_card, smul_eq_mul] at this
    omega
  · obtain ⟨a, b, c, ⟨wa, wb, wc⟩, ⟨ab, ac, bc⟩, k⟩ := avoid s hs hf
    have e : (U.filter fun v => ¬q v = s) = U.filter fun v => ((dot a (q v), dot b (q v), dot c (q v)) : Q) ≠ o :=
      Finset.filter_congr fun v hv => by rw [ne_eq, k, or_iff_right (U0 v hv)]
    rw [e]
    by_contra lt
    have N := net hN a b c
    have r : ∀ (f : Q → Bool) (d : F), f o = false → (∀ v, f (dot a (q v), dot b (q v), dot c (q v)) = dot d (q v)) →
        ((U.filter fun v => ((dot a (q v), dot b (q v), dot c (q v)) : Q) ≠ o).filter
          fun v => f (dot a (q v), dot b (q v), dot c (q v)) = true) = on U q d := by
      intro f d h0 h
      ext v
      rw [Finset.mem_filter, Finset.mem_filter, h, on, Finset.mem_filter]
      exact ⟨fun g => ⟨g.1.1, g.2⟩, fun g => ⟨⟨g.1, fun e => by rw [← h, e, h0] at g; exact absurd g.2 (by simp)⟩, g.2⟩⟩
    have nz : ∀ d, d ≠ zero → (on U q d).card ≠ 0 := fun d hd => (Finset.card_pos.2 (ne d hd)).ne'
    refine no_net hx hT N (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [r (fun s => s.1) a rfl fun _ => rfl]; exact od a wa
    · rw [r (fun s => s.2.1) b rfl fun _ => rfl]; exact od b wb
    · rw [r (fun s => s.2.2) c rfl fun _ => rfl]; exact od c wc
    · rw [r (fun s => s.1 ^^ s.2.1) (plus a b) rfl fun _ => dot_add _ _ _]; exact nz _ (plus_ne _ _ ab)
    · rw [r (fun s => s.1 ^^ s.2.2) (plus a c) rfl fun _ => dot_add _ _ _]; exact nz _ (plus_ne _ _ ac)
    · rw [r (fun s => s.2.1 ^^ s.2.2) (plus b c) rfl fun _ => dot_add _ _ _]; exact nz _ (plus_ne _ _ bc)

end

end SharedOnce
