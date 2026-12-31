import OneFailure.Reach
import TenDetermine.Main

/-!
# A selection with one failure recovers the whole system: main theorems (math-model 064)

The first two theorems hold for a system of any order.  From `recover` on, four hypotheses rest on computer searches; they are exactly those of 059c
(`TenDetermine`) and are written where they are used: `NineSearch` (059c), `NoSigns 14` (059b), `NoPlacement` (059), `ForcedZeroRule` (051e).

Elsewhere: `compulsory` (Pairs: section 1), `four_interiors` (Reach: the pairs are different and use at least four interiors, reached from `S` alone),
`exact_product`, `two_inside`, `four_selected` (Product: section 2), `reached_iff` (Reach: which components are unreached), `start_set` (Reach).
-/

open TriangleRules OneCut SevenPairs LinearRelations EightPairs TenDetermine

namespace OneFailure

variable {V : Type} {S : Set V} {F : Fin 3 → V} {x : V → E}

/-! ### Bases through an unreached ray -/

section
variable (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F)
include hx h

omit hx in
/-- A base through `v ∉ S` other than `F` contains a blocker of `v`. -/
theorem blocker_in_base [DecidableEq V] {v : V} (hv : v ∉ S) {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) (hvt : v ∈ t) (hF : t ≠ Finset.univ.image F) :
    ∃ s ∈ t, s ∈ blockers (orthGraph x) S v := by
  obtain ⟨a, b, h1, h2, h3, e⟩ := tri_mem ht hvt
  have ma : a ∈ t := by rw [e]; simp
  have mb : b ∈ t := by rw [e]; simp
  rcases h.met v a b ⟨h1, h2, h3⟩ with m | m | m | m
  · exact absurd m hv
  · exact ⟨a, ma, m, h1⟩
  · exact ⟨b, mb, m, h2⟩
  · refine absurd (Finset.eq_of_subset_of_card_le ?_ ?_).symm hF
    · intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      rcases m i with e' | e' | e' <;> rw [e'] <;> assumption
    · rw [ht.card_eq, Finset.card_image_of_injective _ fun i j e => by by_contra hij; exact (h.base i j hij).ne e]; simp

omit h in
/-- Through `v` and one blocker there is at most one base. -/
theorem base_unique {v s : V} (a : (orthGraph x).Adj v s) {t t' : Finset V} (ht : (orthGraph x).IsNClique 3 t) (ht' : (orthGraph x).IsNClique 3 t')
    (h1 : v ∈ t ∧ s ∈ t) (h2 : v ∈ t' ∧ s ∈ t') : t = t' := by
  classical
  obtain ⟨p, p1, p2, rfl⟩ := TakeOver.third ht h1.1 h1.2 a.ne
  obtain ⟨q, q1, q2, rfl⟩ := TakeOver.third ht' h2.1 h2.2 a.ne
  have : p = q := by
    by_contra ne
    exact square_of_ks hx p v q s ne a.ne p1.symm q1 q2.symm p2
  rw [this]

/-- A ray outside `S` with only one blocker lies in at most one base besides `F`. -/
theorem mult_le {v s : V} (hv : v ∉ S) (hs : ∀ a ∈ blockers (orthGraph x) S v, a = s) :
    mult (orthGraph x) v ≤ 2 ∧ ((∀ i, v ≠ F i) → mult (orthGraph x) v ≤ 1) := by
  classical
  have one : ∀ t t', ((orthGraph x).IsNClique 3 t ∧ v ∈ t) → ((orthGraph x).IsNClique 3 t' ∧ v ∈ t') → t ≠ Finset.univ.image F → t' ≠ Finset.univ.image F → t = t' := by
    rintro t t' ⟨h1, h2⟩ ⟨h3, h4⟩ h5 h6
    obtain ⟨a, ha, ba⟩ := blocker_in_base h hv h1 h2 h5
    obtain ⟨b, hb, bb⟩ := blocker_in_base h hv h3 h4 h6
    obtain rfl := (hs a ba).trans (hs b bb).symm
    exact base_unique hx ba.2 h1 h3 ⟨h2, ha⟩ ⟨h4, hb⟩
  constructor
  · by_cases c : ∃ t, ((orthGraph x).IsNClique 3 t ∧ v ∈ t) ∧ t ≠ Finset.univ.image F
    · obtain ⟨t, ht, hF⟩ := c
      refine (Set.ncard_le_ncard (t := {t, Finset.univ.image F}) (fun t' ht' => ?_) (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))
      by_cases e : t' = Finset.univ.image F
      · exact Or.inr e
      · exact Or.inl (one t' t ht' ht e hF)
    · push Not at c
      refine (Set.ncard_le_ncard (t := {Finset.univ.image F}) (fun t' ht' => c t' ht') (Set.toFinite _)).trans ?_
      rw [Set.ncard_singleton]; norm_num
  · intro hF
    have nF : ∀ t, v ∈ t → t ≠ Finset.univ.image F := fun t ht e => by
      rw [e] at ht
      obtain ⟨i, -, e⟩ := Finset.mem_image.1 ht
      exact hF i e.symm
    have sub : {t : Finset V | (orthGraph x).IsNClique 3 t ∧ v ∈ t}.Subsingleton := fun t ht t' ht' => one t t' ht ht' (nF t ht.2) (nF t' ht'.2)
    exact (Set.ncard_le_one sub.finite).2 fun t ht t' ht' => sub ht ht'

/-- **The only possible obstacle to `S` alone, at any order**: if `S` with some axis `F i` generates and every ray is in a base, then `S` alone generates, or what it
does not reach is a single connected component that contains `F`, in which every ray has exactly one blocker, each axis is in at most two bases and
every other ray in just one. -/
theorem obstacle (hb : ∀ v, InBase (orthGraph x) v) {i : Fin 3} (gen : reached x (insert (F i) S) = Set.univ) :
    reached x S = Set.univ ∨ Obstacle x S F := by
  have bl : ∀ v ∉ S, (blockers (orthGraph x) S v).Nonempty := fun v hv => blocker_of_base hx h hv (hb v)
  by_cases hF : ∃ j, F j ∈ reached x S
  · obtain ⟨j, hj⟩ := hF
    left
    refine Set.eq_univ_of_univ_subset (gen ▸ reached_mono fun v hv => ?_)
    rcases hv with rfl | hv
    · exact axes_reached hx h subset_reached hj i
    · exact subset_reached hv
  push Not at hF
  have one : ∀ v ∉ reached x S, ∃! s, s ∈ blockers (orthGraph x) S v := fun v hv => by
    obtain ⟨s, hs⟩ := bl v fun m => hv (subset_reached m)
    refine ⟨s, hs, fun t ht => ?_⟩
    by_contra ne
    exact hv (.perp v t s (subset_reached ht.1) (subset_reached hs.1) ne ht.2 hs.2)
  have out : ∀ v ∉ reached x S, v ∉ S := fun v hv m => hv (subset_reached m)
  refine Or.inr ⟨hF, fun j => Set.Subset.antisymm ?_ fun v hv m => hF j (spread bl subset_rfl m (component_symm hv)), one, fun j => ?_, fun v hv nF => ?_⟩
  · -- everything is reached from `S` and the component of `F i`, which contains `F j`
    have cj : F j ∈ component x S (F i) := by
      by_cases hij : i = j
      · exact hij ▸ component_self (h.out i)
      · exact component_adj (h.out i) (h.out j) (h.base i j hij)
    intro v hv
    have : reached x (insert (F i) S) ⊆ reached x S ∪ component x S (F i) := by
      refine reached_least ?_ fun v a ha b hb hab h1 h2 => ?_
      · rintro v (rfl | hv)
        exacts [Or.inr (component_self (h.out i)), Or.inl (subset_reached hv)]
      · by_cases hv : v ∈ reached x S
        · exact Or.inl hv
        rcases ha with ha | ha
        · rcases hb with hb | hb
          · exact Or.inl (.perp v a b ha hb hab h1 h2)
          · exact Or.inr (component_trans hb (component_adj (component_sub hb) (out v hv) h2.symm))
        · exact Or.inr (component_trans ha (component_adj (component_sub ha) (out v hv) h1.symm))
    have hv' := (this (gen ▸ Set.mem_univ v)).resolve_left hv
    exact component_trans (component_symm cj) hv'
  · obtain ⟨s, -, hs⟩ := one _ (hF j)
    exact (mult_le hx h (h.out j) hs).1
  · obtain ⟨s, -, hs⟩ := one v hv
    refine le_antisymm ((mult_le hx h (out v hv) hs).2 nF) ?_
    classical
    obtain ⟨a, b, h1, h2, h3⟩ := hb v
    have ht : ({v, a, b} : Finset V) ∈ {t : Finset V | (orthGraph x).IsNClique 3 t ∧ v ∈ t} := ⟨SimpleGraph.is3Clique_iff.2 ⟨v, a, b, h1, h2, h3, rfl⟩, by simp⟩
    have hs' : {t : Finset V | (orthGraph x).IsNClique 3 t ∧ v ∈ t}.Finite := by
      by_contra hinf
      -- at most one element, so finite
      exact hinf (Set.Subsingleton.finite fun t ht t' ht' => by
        have nF' : ∀ t, v ∈ t → t ≠ Finset.univ.image F := fun t ht e => by
          rw [e] at ht
          obtain ⟨i, -, e⟩ := Finset.mem_image.1 ht
          exact nF i e.symm
        obtain ⟨a, ha, ba⟩ := blocker_in_base h (out v hv) ht.1 ht.2 (nF' t ht.2)
        obtain ⟨b, hb, bb⟩ := blocker_in_base h (out v hv) ht'.1 ht'.2 (nF' t' ht'.2)
        obtain rfl := (hs a ba).trans (hs b bb).symm
        exact base_unique hx ba.2 ht.1 ht'.1 ⟨ht.2, ha⟩ ⟨ht'.2, hb⟩)
    exact (Set.ncard_pos hs').2 ⟨_, ht⟩

end

theorem inBase_of_critical [Fintype V] (hx : RayCritical x) (v : V) : InBase (orthGraph x) v :=
  Critical.in_triangle ⟨hx.ks.uncol, hx.needed⟩ v

/-! ### At most thirty rays -/

section
variable [Fintype V] (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (h9 : NineSearch) (hx : RayCritical x) (hn : Fintype.card V ≤ 30)
  (h : IsOneFailure (orthGraph x) S F)
include hR h7 h8 h9 hx hn h

/-- **The theorem.**  A ray-critical system of at most thirty rays, `S` an independent set that meets every base except `F`.  Then `S` and **any one** ray of `F`
generate all rays by common perpendiculars. -/
theorem recover (i : Fin 3) : reached x (insert (F i) S) = Set.univ := by
  obtain ⟨Y, h1, h2, -, h3⟩ := start_set hx.ks h i
  exact Set.eq_univ_of_univ_subset (recover_nineteen hR h7 h8 h9 hx hn h2 (by omega) ▸ reached_mono h1)

/-- **`S` alone, or the one obstacle.** -/
theorem alone_or_obstacle : reached x S = Set.univ ∨ Obstacle x S F :=
  obstacle hx.ks h (inBase_of_critical hx) (recover hR h7 h8 h9 hx hn h 0)

/-- **One axis with two blockers, or in at least three bases, suffices for `S` alone.** -/
theorem alone (hc : ∃ i, (∃ a ∈ blockers (orthGraph x) S (F i), ∃ b ∈ blockers (orthGraph x) S (F i), a ≠ b) ∨ 3 ≤ mult (orthGraph x) (F i)) :
    reached x S = Set.univ := by
  refine (alone_or_obstacle hR h7 h8 h9 hx hn h).resolve_right fun o => ?_
  obtain ⟨i, ⟨a, ha, b, hb, hab⟩ | hm⟩ := hc
  · exact hab ((o.one _ (o.axes i)).unique ha hb)
  · have := o.mult_axis i; omega

/-- More generally one ray outside `S` with two blockers in the component of `F` suffices. -/
theorem alone_iff : reached x S = Set.univ ↔ ∃ w ∈ component x S (F 0), ∃ a ∈ blockers (orthGraph x) S w, ∃ b ∈ blockers (orthGraph x) S w, a ≠ b := by
  rw [← reached_iff (fun v hv => blocker_of_base hx.ks h hv (inBase_of_critical hx v)) (h.out 0)]
  exact ⟨fun e => e ▸ Set.mem_univ _, fun e => (alone_or_obstacle hR h7 h8 h9 hx hn h).resolve_right fun o => o.axes 0 e⟩

end

/-! ### The representation at the end of section 3 -/

/-- The rays reached in at most `n` rounds. -/
def rounds (x : V → E) (Y : Set V) : ℕ → Set V
  | 0 => Y
  | n + 1 => {v | v ∈ rounds x Y n ∨ ∃ a ∈ rounds x Y n, ∃ b ∈ rounds x Y n, a ≠ b ∧ (orthGraph x).Adj v a ∧ (orthGraph x).Adj v b}

theorem rounds_mono (x : V → E) (Y : Set V) {m n : ℕ} (h : m ≤ n) : rounds x Y m ⊆ rounds x Y n := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact fun v hv => Or.inl (ih hv)

theorem exists_round {Y : Set V} {v : V} (h : v ∈ reached x Y) : ∃ n, v ∈ rounds x Y n := by
  induction h with
  | start v h => exact ⟨0, h⟩
  | perp v a b _ _ hab h1 h2 iha ihb =>
    obtain ⟨m, hm⟩ := iha
    obtain ⟨n, hn⟩ := ihb
    exact ⟨max m n + 1, Or.inr ⟨a, rounds_mono x Y (le_max_left m n) hm, b, rounds_mono x Y (le_max_right m n) hn, hab, h1, h2⟩⟩

/-- **The representation by one blocker per ray and rooted trees** (any order, any `S` for which every ray outside has a blocker, any `Y ⊇ S` that generates; for the
text `Y = S` or `Y = S ∪ {F i}`).  Each ray outside `S` gets a blocker; a ray outside `Y` has a second blocker (a root) or a parent outside `S`, nearer to a root,
at a right angle to it; so it is the common perpendicular of its blocker and the second blocker or parent. -/
theorem trees {Y : Set V} (bl : ∀ v ∉ S, (blockers (orthGraph x) S v).Nonempty) (gen : reached x Y = Set.univ) :
    ∃ (block parent : V → V) (d : V → ℕ), (∀ v ∉ S, block v ∈ blockers (orthGraph x) S v) ∧ ∀ v ∉ S, v ∉ Y →
      (∃ b ∈ blockers (orthGraph x) S v, b ≠ block v) ∨ (parent v ∉ S ∧ (orthGraph x).Adj v (parent v) ∧ d (parent v) < d v) := by
  classical
  have ex : ∀ v, ∃ n, v ∈ rounds x Y n := fun v => exists_round (gen ▸ Set.mem_univ v)
  let d : V → ℕ := fun v => Nat.find (ex v)
  have hblock : ∀ v, ∃ b, v ∉ S → b ∈ blockers (orthGraph x) S v := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨v, fun h => absurd hv h⟩
    · obtain ⟨b, hb⟩ := bl v hv; exact ⟨b, fun _ => hb⟩
  choose block hblock using hblock
  have hpar : ∀ v, ∃ p, v ∉ S → v ∉ Y → (∃ b ∈ blockers (orthGraph x) S v, b ≠ block v) ∨ (p ∉ S ∧ (orthGraph x).Adj v p ∧ d p < d v) := fun v => by
    by_cases hv : v ∈ S ∨ v ∈ Y
    · exact ⟨v, fun h1 h2 => absurd hv (by tauto)⟩
    push Not at hv
    have h1 : v ∈ rounds x Y (d v) := Nat.find_spec (ex v)
    obtain ⟨n, hn⟩ : ∃ n, d v = n + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by rw [e] at h1; exact hv.2 h1
    rw [hn] at h1
    obtain ⟨a, ha, b, hb, hab, va, vb⟩ := h1.resolve_left fun m => by
      have : d v ≤ n := Nat.find_min' (ex v) m
      omega
    have da : d a < d v := by have : d a ≤ n := Nat.find_min' (ex a) ha; omega
    have db : d b < d v := by have : d b ≤ n := Nat.find_min' (ex b) hb; omega
    by_cases sa : a ∈ S
    · by_cases sb : b ∈ S
      · refine ⟨v, fun _ _ => Or.inl ?_⟩
        by_cases e : a = block v
        · exact ⟨b, ⟨sb, vb⟩, fun e' => hab (e.trans e'.symm)⟩
        · exact ⟨a, ⟨sa, va⟩, e⟩
      · exact ⟨b, fun _ _ => Or.inr ⟨sb, vb, db⟩⟩
    · exact ⟨a, fun _ _ => Or.inr ⟨sa, va, da⟩⟩
  choose parent hpar using hpar
  exact ⟨block, parent, d, fun v hv => hblock v hv, fun v hv hY => hpar v hv hY⟩

end OneFailure
