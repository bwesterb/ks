import ActiveProblem.Statement
import CommonMate.Private

/-!
# From a system to a form (056ba section 1, 056bd section 1)

`Names x o B ι`: the labels `L` are names `ι` for the rays of the nine bases that miss `o`, and `B` is the list of these bases in terms of the labels.
* `Names.unc`: with all extra pairs between active rays every choice is blocked (prescribing `X` at one leaves an impossible problem);
* `Names.exists_minimal`: a minimal set of retained pairs;
* `load_pair`: inequality (2) of 056bd, for rays;
* `Names.form`: the form;  `Names.card_slots`: the number of slots is `k(X)`.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate HeightSupports
open QuadrantSwitches (ks_cannotBeZero)

namespace ActiveProblem

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {x : V → E} {o : V}

local notation "𝔾" => orthGraph x

/-! ### Inequality (2) for rays -/

/-- **Inequality (2) of 056bd in general**: any Kochen-Specker system with any number `T` of bases, any pole `o`.  Let `{v, h, w}` be a base, `h` at a right
angle to `o`, `v` not.  If `v` attains the bound `r(v) + k_F(v) ≤ T - 4 - r(o) + 1` of `HeightSupports.reduced_bound`, then `k_F(w) ≤ r(v) + r'(h)`,
where `r'(h)` is the number of bases through `h` that miss `o`. -/
theorem load_pair_general (hK : IsKS x) (F : SimpleGraph V) {v h w : V} (hB : {v, h, w} ∈ bases 𝔾) (ho : (𝔾).Adj o h)
    (av : Act 𝔾 o v) (e : mul 𝔾 v + loadF 𝔾 o F v + mul 𝔾 o + 4 = (bases 𝔾).card + 1) : loadF 𝔾 o F w ≤ mul 𝔾 v + mulAway 𝔾 o h := by
  obtain ⟨vh, vw, hw⟩ := triad hB
  have hx := (ks_cannotBeZero hK v).1
  have a := act_symm av
  have t : Together 𝔾 v h := tog hB (by simp) (by simp)
  have tw : Together 𝔾 w h := tog hB (by simp) (by simp)
  have b := (both_eq hx a).2 h vh ho
  have s := second_inequality hK a
  have m := le_max_left (load 𝔾 v) (load 𝔾 o)
  have l := @loadF_le V _ 𝔾 o F v
  rw [ite_eq_left t] at b
  have key : Tight 𝔾 v o := by
    refine (tight_iff hx).2 ?_
    by_cases th : Together 𝔾 o h
    · have d := (mate_case hK F a ⟨vh, t⟩ ⟨ho, th⟩).2.1
      rw [ite_eq_left th] at b
      omega
    · rw [ite_eq_right th] at b
      omega
  have h1 : 1 ≤ mulAway 𝔾 o h := by
    unfold mulAway away
    refine Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hB, fun q => av.2 ?_⟩, by simp⟩⟩
    exact (mem_bases.1 hB).1 o q v (by simp) av.1.symm
  have c := (equality_loads hx (ks_cannotBeZero hK v).2 a hB ho key).2
  have v1 := together_mul (together_symm t)
  have h2 := @mulAway_le V _ 𝔾 o h
  have dr : loadF 𝔾 o F w + (mul 𝔾 h - mulAway 𝔾 o h) ≤ load 𝔾 w :=
    loadF_drop F hw.symm (by unfold TwoThreefold.cost; rw [ite_eq_left tw, ite_eq_left tw]; omega)
  omega

/-- **Inequality (2) of 056bd**, for a base `{v, h, w}` with `h` at a right angle to `X`, `v` and `w` not, `h` in one of the bases that miss `X`:
`r(v) + k_F(v) = 6` implies `k_F(w) ≤ r(v) + 1`.  `h` may be private or an ordinary mate of `X`. -/
theorem load_pair (S : Setting x o) (F : SimpleGraph V) {v h w : V} (hB : {v, h, w} ∈ bases 𝔾) (ho : (𝔾).Adj o h)
    (av : Act 𝔾 o v) (h1 : mulAway 𝔾 o h = 1) (e : mul 𝔾 v + loadF 𝔾 o F v = 6) : loadF 𝔾 o F w ≤ mul 𝔾 v + 1 :=
  h1 ▸ load_pair_general S.ks F hB ho av (by rw [S.twelve, S.three]; omega)

/-! ### Names for the rays of the nine bases -/

/-- `ι` names the rays of the bases that miss `o`, `B` lists these bases. -/
structure Names {L : Type} (x : V → E) (o : V) (B : Finset (Finset L)) (ι : L → V) : Prop where
  inj : Function.Injective ι
  bases : ∀ t, t ∈ away (orthGraph x) o ↔ ∃ s ∈ B, s.image ι = t
  cover : ∀ a, ∃ s ∈ B, a ∈ s

lemma mem_away {t : Finset V} : t ∈ away 𝔾 o ↔ t ∈ bases 𝔾 ∧ o ∉ t := by unfold away; exact Finset.mem_filter

namespace Names
variable {L : Type} [Fintype L] {B : Finset (Finset L)} {ι : L → V}

section
variable (N : Names x o B ι)
include N

lemma mem_image {s : Finset L} {a : L} : ι a ∈ s.image ι ↔ a ∈ s := N.inj.mem_finset_image

lemma base {s : Finset L} (hs : s ∈ B) : s.image ι ∈ away 𝔾 o := (N.bases _).2 ⟨s, hs, rfl⟩

lemma times_eq (a : L) : times B a = mulAway 𝔾 o (ι a) := by
  unfold times mulAway
  refine Finset.card_bij (fun s _ => s.image ι) (fun s hs => ?_) (fun s _ s' _ e => Finset.image_injective N.inj e) fun t ht => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨N.base h1, N.mem_image.2 h2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    obtain ⟨s, h3, rfl⟩ := (N.bases t).1 h1
    exact ⟨s, Finset.mem_filter.2 ⟨h3, N.mem_image.1 h2⟩, rfl⟩

lemma ne_pole (a : L) : ι a ≠ o := fun e => by
  obtain ⟨s, hs, h⟩ := N.cover a
  exact (mem_away.1 (N.base hs)).2 (e ▸ N.mem_image.2 h)

lemma times_pos (a : L) : 1 ≤ times B a := by
  obtain ⟨s, hs, h⟩ := N.cover a
  exact Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, h⟩⟩

lemma mates_adj {a b : L} (h : Mates B a b) : (𝔾).Adj (ι a) (ι b) ∧ Together 𝔾 (ι a) (ι b) := by
  obtain ⟨n, s, hs, h1, h2⟩ := h
  have hb := (mem_away.1 (N.base hs)).1
  exact ⟨(mem_bases.1 hb).1 _ (N.mem_image.2 h1) _ (N.mem_image.2 h2) (N.inj.ne n), _, hb, N.mem_image.2 h1, N.mem_image.2 h2⟩

/-- An active ray has all its bases among the nine. -/
lemma mates_of {a b : L} (n : ¬(𝔾).Adj o (ι a)) (hab : a ≠ b) (h : Together 𝔾 (ι a) (ι b)) : Mates B a b := by
  obtain ⟨t, ht, h1, h2⟩ := h
  have ot : o ∉ t := fun h => n ((mem_bases.1 ht).1 _ h _ h1 (N.ne_pole a).symm)
  obtain ⟨s, hs, rfl⟩ := (N.bases t).1 (mem_away.2 ⟨ht, ot⟩)
  exact ⟨hab, s, hs, N.mem_image.1 h1, N.mem_image.1 h2⟩

/-- A ray of one of the nine bases has a name. -/
lemma name {v : V} (h : 1 ≤ mulAway 𝔾 o v) : ∃ a, ι a = v := by
  obtain ⟨t, ht⟩ := Finset.card_pos.1 h
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
  obtain ⟨s, -, rfl⟩ := (N.bases t).1 h1
  obtain ⟨a, -, e⟩ := Finset.mem_image.1 h2
  exact ⟨a, e⟩

end

lemma map_iff {F : SimpleGraph L} (h : Function.Injective ι) {a b : L} : (F.map ι).Adj (ι a) (ι b) ↔ F.Adj a b := by
  rw [SimpleGraph.map_adj']
  constructor
  · rintro ⟨-, a', b', h1, h2, h3⟩
    rwa [← h h2, ← h h3]
  · intro h1; exact ⟨h.ne h1.ne, a, b, h1, rfl, rfl⟩

/-- The slots: the neighbours of `X`. -/
noncomputable def slots (x : V → E) (o : V) (ι : L → V) : Finset L := Finset.univ.filter fun a => (orthGraph x).Adj o (ι a)

lemma mem_slots {a : L} : a ∈ slots x o ι ↔ (𝔾).Adj o (ι a) := by unfold slots; simp

/-- All extra pairs between active rays. -/
def extras (x : V → E) (o : V) (ι : L → V) : SimpleGraph L where
  Adj a b := Extra (orthGraph x) (ι a) (ι b) ∧ ¬(orthGraph x).Adj o (ι a) ∧ ¬(orthGraph x).Adj o (ι b)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.1.ne rfl⟩

/-- "Every choice contains a pair of `F`." -/
def Blocked (B : Finset (Finset L)) (P : Finset L) (F : SimpleGraph L) : Prop := ∀ c, Choice B P c → ∃ a ∈ c, ∃ b ∈ c, F.Adj a b

/-- **"This problem is impossible, since otherwise the chosen rays and `X` would give a colouring."** -/
theorem unc (S : Setting x o) (N : Names x o B ι) : Blocked B (slots x o ι) (extras x o ι) := by
  intro c ⟨h1, h2⟩
  by_contra hcon
  push Not at hcon
  have act : ∀ a ∈ c, ¬(𝔾).Adj o (ι a) := fun a ha h => h1 a ha (mem_slots.2 h)
  refine no_colouring S.ks (c := insert o (ι '' c)) ?_ fun t ht => ?_
  · rintro u (rfl | ⟨a, ha, rfl⟩) w (rfl | ⟨b, hb, rfl⟩) h
    · exact h.ne rfl
    · exact act b hb h
    · exact act a ha h.symm
    · by_cases t : Together 𝔾 (ι a) (ι b)
      · obtain ⟨n, s, hs, s1, s2⟩ := N.mates_of (act a ha) (fun e => h.ne (congrArg ι e)) t
        exact n ((h2 s hs).unique ⟨s1, ha⟩ ⟨s2, hb⟩)
      · exact hcon a ha b hb ⟨⟨h, t⟩, act a ha, act b hb⟩
  · by_cases ho : o ∈ t
    · exact ⟨o, ho, Set.mem_insert _ _⟩
    · obtain ⟨s, hs, rfl⟩ := (N.bases t).1 (mem_away.2 ⟨ht, ho⟩)
      obtain ⟨a, ⟨a1, a2⟩, -⟩ := h2 s hs
      exact ⟨ι a, N.mem_image.2 a1, Or.inr ⟨a, a2, rfl⟩⟩

/-- **An inclusion-minimal set of retained pairs.** -/
theorem exists_minimal {P : Finset L} {X : SimpleGraph L} (h : Blocked B P X) : ∃ F ≤ X, Blocked B P F ∧
    ∀ a b, F.Adj a b → ∃ c, Choice B P c ∧ a ∈ c ∧ b ∈ c ∧ ∀ a' ∈ c, ∀ b' ∈ c, F.Adj a' b' → s(a', b') = s(a, b) := by
  obtain ⟨F, h0, h1⟩ := (Set.toFinite {F : SimpleGraph L | Blocked B P F}).exists_le_minimal h
  refine ⟨F, h0, h1.prop, fun a b hab => ?_⟩
  have h2 : ¬Blocked B P (F.deleteEdges {s(a, b)}) := fun h3 => by
    have := h1.le_of_le h3 (F.deleteEdges_le _) hab
    rw [SimpleGraph.deleteEdges_adj] at this
    exact this.2 rfl
  unfold Blocked at h2
  push Not at h2
  obtain ⟨c, hc, h3⟩ := h2
  have key : ∀ a' ∈ c, ∀ b' ∈ c, F.Adj a' b' → s(a', b') = s(a, b) := fun a' ha b' hb h => by
    by_contra n
    exact h3 a' ha b' hb (SimpleGraph.deleteEdges_adj.2 ⟨h, n⟩)
  obtain ⟨a', ha, b', hb, h4⟩ := h1.prop c hc
  have e := key a' ha b' hb h4
  refine ⟨c, hc, ?_, ?_, key⟩ <;> rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption

section
variable (S : Setting x o) (N : Names x o B ι)
include S N

lemma times_two (a : L) : times B a = 1 ∨ times B a = 2 := by
  have h1 := N.times_pos a
  have h2 := N.times_eq a
  have h3 := @mulAway_le V _ 𝔾 o (ι a)
  rcases S.low _ (N.ne_pole a) with h | h <;> omega

lemma slot_once {p : L} (hp : p ∈ slots x o ι) : times B p = 1 := by
  have := S.once _ (mem_slots.1 hp)
  have := N.times_pos p
  have := N.times_eq p
  omega

/-- `r` of an active ray is its number of bases among the nine. -/
lemma times_mul {a : L} (h : ¬(𝔾).Adj o (ι a)) : times B a = mul 𝔾 (ι a) := by
  rw [N.times_eq]
  unfold mulAway mul SixResidual.times away
  congr 1; ext t
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun h3 => h ((mem_bases.1 h1).1 _ h3 _ h2 (N.ne_pole a).symm)⟩, h2⟩⟩

omit S in
lemma act {a : L} (h : a ∉ slots x o ι) : Act 𝔾 o (ι a) := ⟨N.ne_pole a, fun h' => h (mem_slots.2 h')⟩

/-- The two definitions of `k_F` agree. -/
lemma count_eq {F : SimpleGraph L} (hF : F ≤ extras x o ι) {a : L} (h : ¬(𝔾).Adj o (ι a)) :
    count B F a = loadF 𝔾 o (F.map ι) (ι a) := by
  have h1 : loadF 𝔾 o (F.map ι) (ι a) = ∑ b, if (𝔾).Adj (ι a) (ι b) then
      (if Together 𝔾 (ι a) (ι b) then mulAway 𝔾 o (ι b) - 1 else if F.Adj a b then mulAway 𝔾 o (ι b) else 0) else 0 := by
    unfold loadF
    rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)), Finset.sum_image fun a _ b _ e => N.inj e]
    · refine Finset.sum_congr rfl fun b _ => ?_
      have : (F.map ι).Adj (ι a) (ι b) ↔ F.Adj a b := map_iff N.inj
      simp only [this]
    · intro y _ hy
      have : mulAway 𝔾 o y = 0 := by
        by_contra n
        obtain ⟨b, rfl⟩ := N.name (Nat.pos_of_ne_zero n)
        exact hy (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [this]; split_ifs <;> rfl
  rw [h1, count, Finset.card_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← N.times_eq]
  by_cases m : Mates B a b
  · obtain ⟨m1, m2⟩ := N.mates_adj m
    have nf : ¬F.Adj a b := fun f => (hF f).1.2 m2
    rw [ite_eq_left m1, ite_eq_left m2, ite_eq_right nf]
    rcases N.times_two S b with e | e <;> simp [e, m]
  · by_cases f : F.Adj a b
    · obtain ⟨f1, f2⟩ := (hF f).1
      rw [ite_eq_left f1, ite_eq_right f2, ite_eq_left f]; simp [m]
    · simp only [m, f, false_and, ite_false, add_zero]
      by_cases g : (𝔾).Adj (ι a) (ι b)
      · have : ¬Together 𝔾 (ι a) (ι b) := fun t => m (N.mates_of h (fun e => g.ne (congrArg ι e)) t)
        simp [this]
      · simp [g]

omit S in
/-- The rays with the pole. -/
lemma realises {F : SimpleGraph L} (hF : F ≤ extras x o ι) (hx : Cutting.IsRays x) :
    Realises (retained B (slots x o ι) F) {a | ¬(retained B (slots x o ι) F).Adj none a} (lift B) (fun p => p.elim (x o) (x ∘ ι)) (x o) := by
  have ex : ∀ p : Option L, p.elim (x o) (x ∘ ι) = x (p.elim o ι) := by rintro (_ | a) <;> rfl
  have inj : Function.Injective fun p : Option L => p.elim o ι := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd h.symm (N.ne_pole b)
    · exact absurd h (N.ne_pole a)
    · exact congrArg some (N.inj h)
  have pairs : ∀ p q, (retained B (slots x o ι) F).Adj p q → (𝔾).Adj (p.elim o ι) (q.elim o ι) := by
    rintro (_ | a) (_ | b) h
    · exact h.elim
    · exact (mem_slots (a := b)).1 h
    · exact ((mem_slots (a := a)).1 h).symm
    · exact h.elim (fun h => (N.mates_adj h).1) fun h => (hF h).1.1
  refine ⟨?_, hx.ne_zero o, fun t ht => ?_, fun p q h => ?_, ?_⟩
  · simp only [ex]
    exact ⟨fun p => hx.ne_zero _, fun p q h r => hx.not_parallel _ _ (inj.ne h) r⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
    have hb := (mem_away.1 (N.base hs)).1
    have c : s.card = 3 := by rw [← Finset.card_image_of_injective s N.inj]; exact (mem_bases.1 hb).2
    refine ⟨fun p hp q hq n => ?_, by rw [← c]; exact Finset.card_map _⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
    obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hq
    exact ⟨n, ((mem_bases.1 hb).1 _ (N.mem_image.2 ha) _ (N.mem_image.2 hb') (N.inj.ne fun e => n (congrArg some e))).2⟩
  · simp only [ex]; exact (pairs p q h).2
  · intro p hp h
    apply hp
    simp only [ex]; exact (pairs _ _ h).2

end
end Names
end ActiveProblem
