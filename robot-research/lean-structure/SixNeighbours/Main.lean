import SixNeighbours.Common

/-!
# Six neighbours when the repeated rays occur together: main theorems (math-model 051q)

`x` is a finite set of different rays of ℝ³, `v` one of them that cannot be zero.  Exactly five bases contain neither `v` nor a neighbour of `v`,
they consist of thirteen different rays, and two of these that occur twice lie in a common one of the five bases.

The text: at most 31 rays ⟹ at least six neighbours.  Here: **at most 35 rays**.  For any number of rays: with five neighbours, the unpaired
one is not perpendicular to a ray of the base that contains both repeated rays (`fifth_elsewhere`).

Section 2 in general (any number of rays, roots and horizontals): `forced_completion`, `shortest`, `Shortest.count` in `Paths.lean`;
the products with their number of projections: `Shortest.products` in `Words.lean`.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches FifthNeighbour

namespace SixNeighbours

/-- **For any pole `p ≠ 0` and any list `T` of bases**: no choice of 1s off the line of `p` meets `T`; the bases of `T` without a ray perpendicular to
`p` are five, two rays occur twice and lie in a common one of them; at most five rays are perpendicular to `p`; one of them, `s`, is perpendicular to no
other one, is perpendicular to at most one ray in the five bases, and has a pair `c`, `w` outside them.  Then there are at least 17 rays
besides those in the five bases and any set `N` of rays that are perpendicular to `p` or on its line. -/
theorem five_horizontals_many {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p : E} (hx : IsRays x) (hT : Bases x T)
    (hp : p ≠ 0) (hB : Blocks x T p) (h5 : (untouched x T p).card = 5)
    (hn : (Finset.univ.filter fun h => Horizontal x p h).card ≤ 5) {u w : V} (n : u ≠ w) (hu : mult x T p u = 2) (hw : mult x T p w = 2)
    {t : Finset V} (ht : t ∈ untouched x T p) (ut : u ∈ t) (wt : w ∈ t) {s : V} (alone : ∀ g, Horizontal x p g → ¬Orth x s g)
    (one : ∀ z ∈ usedRays x T p, ∀ z' ∈ usedRays x T p, Orth x s z → Orth x s z' → z = z') {c c' : V} (P : Pair x p ∅ s c c')
    (hc : c ∉ usedRays x T p) (hc' : c' ∉ usedRays x T p) {N : Finset V} (hN : ∀ y ∈ N, ¬Active x p y) :
    N.card + (usedRays x T p).card + 17 ≤ Fintype.card V := by
  obtain ⟨a, b, h, h', k, k', X, Y, O, I, A, D, F⟩ := exists_fig hx hT hp hB h5 hn P.hor alone n hu hw ht ut wt
  exact F.many hx hT hp hB one hN P hc hc'

variable {V : Type} [Fintype V] {x : V → E} {v : V}

/-- **Five neighbours need 36 rays**: if `v` cannot be zero, exactly five bases contain neither `v` nor a neighbour of `v`, these consist of thirteen
different rays, the repeated rays occur together, and `v` has at most five neighbours, then there are at least 36 rays. -/
theorem thirty_six_rays (hx : IsRays x) (hv : CannotBeZero x v) (h5 : (untouched x (allBases x) (x v)).card = 5)
    (h13 : (usedRays x (allBases x) (x v)).card = 13) (hr : RepeatedTogether x v) (hn : (neighbours x v).card ≤ 5) : 36 ≤ Fintype.card V := by
  have h5' := fifth_neighbour hx hv h5 h13
  have hn' : (neighbours x v).card = 5 := le_antisymm hn h5'
  obtain ⟨⟨s, sN, alone, y, hy, oy, my, only, c, w, hb, cw, cy, wy, ac, aw, uc, uw⟩, -⟩ := exactly_five hx hv h5 h13 hn'
  obtain ⟨u, z, n, hu, hz, t, ht, ut, zt⟩ := hr
  have B := allBases_bases x _ hb
  have hs : Horizontal x (x v) s := (mem_neighbours hx).1 sN
  have sc : s ≠ c := fun e => ac.1 (e ▸ hs)
  have sw : s ≠ w := fun e => aw.1 (e ▸ hs)
  have P : Pair x (x v) ∅ s c w := ⟨hs, by simp, ac, aw, base_orth B (by simp) (by simp) sc, base_orth B (by simp) (by simp) sw,
    base_orth B (by simp) (by simp) cw⟩
  have hN : (insert v (neighbours x v)).card = 6 := by
    rw [Finset.card_insert_of_notMem, hn']
    intro q
    exact orth_ne hx (u := v) ((mem_neighbours hx).1 q) rfl
  have key := five_horizontals_many hx (allBases_bases x) (hx.ne_zero v) hv.blocks h5
    (by
      rw [← hn']
      exact Finset.card_le_card fun h hh => (mem_neighbours hx).2 (Finset.mem_filter.1 hh).2)
    n hu hz ht ut zt (fun g hg => alone g ((mem_neighbours hx).2 hg)) (fun z hz z' hz' o o' => (only z hz o).trans (only z' hz' o').symm)
    P uc uw (N := insert v (neighbours x v)) (by
      intro g hg q
      rcases Finset.mem_insert.1 hg with rfl | hg
      · exact q.2 1 (one_smul ℝ _).symm
      · exact q.1 ((mem_neighbours hx).1 hg))
  rw [hN, h13] at key
  omega

/-- **Any number of rays**: if `v` has exactly five neighbours, the neighbour `s` of `v` that is perpendicular to no other neighbour of `v` is
perpendicular to no ray of a base with two repeated rays. -/
theorem fifth_elsewhere (hx : IsRays x) (hv : CannotBeZero x v) (h5 : (untouched x (allBases x) (x v)).card = 5)
    (h13 : (usedRays x (allBases x) (x v)).card = 13) (hn : (neighbours x v).card = 5) {u w : V} (n : u ≠ w)
    (hu : mult x (allBases x) (x v) u = 2) (hw : mult x (allBases x) (x v) w = 2) {t : Finset V} (ht : t ∈ untouched x (allBases x) (x v))
    (ut : u ∈ t) (wt : w ∈ t) {s : V} (hs : s ∈ neighbours x v) (alone : ∀ g ∈ neighbours x v, ¬Orth x s g) : ∀ y ∈ t, ¬Orth x s y := by
  have hs' := (mem_neighbours hx).1 hs
  have al : ∀ g, Horizontal x (x v) g → ¬Orth x s g := fun g hg => alone g ((mem_neighbours hx).2 hg)
  obtain ⟨a, b, h, h', k, k', X, Y, O, I, A, D, F⟩ := exists_fig hx (allBases_bases x) (hx.ne_zero v) hv.blocks h5
    (by
      rw [← hn]
      exact Finset.card_le_card fun h hh => (mem_neighbours hx).2 (Finset.mem_filter.1 hh).2) hs' al n hu hw ht ut wt
  -- `s` is the fifth neighbour of 051p: it meets one of the thirteen rays
  obtain ⟨⟨s', sN, alone', z, hz, oz, -, only, -⟩, -⟩ := exactly_five hx hv h5 h13 hn
  have e : s' = s := by
    have hs'' := (mem_neighbours hx).1 sN
    rcases F.only s' hs'' with e | e | e | e | e
    · exact absurd (e ▸ F.mate.1) (alone' _ ((mem_neighbours hx).2 F.hor.2.1))
    · exact absurd (e ▸ osymm F.mate.1) (alone' _ ((mem_neighbours hx).2 F.hor.1))
    · exact absurd (e ▸ F.mate.2) (alone' _ ((mem_neighbours hx).2 F.hor.2.2.2))
    · exact absurd (e ▸ osymm F.mate.2) (alone' _ ((mem_neighbours hx).2 F.hor.2.2.1))
    · exact e
  subst e
  exact fun y hy => F.common hx (allBases_bases x) (hx.ne_zero v) hv.blocks
    (fun z hz z' hz' o o' => (only z hz o).trans (only z' hz' o').symm) ht n ut wt hu hw hy

/-- **The theorem, for at most 35 rays** (the text has 31): then `v` has at least six neighbours. -/
theorem six_neighbours (hx : IsRays x) (h35 : Fintype.card V ≤ 35) (hv : CannotBeZero x v) (h5 : (untouched x (allBases x) (x v)).card = 5)
    (h13 : (usedRays x (allBases x) (x v)).card = 13) (hr : RepeatedTogether x v) : 6 ≤ (neighbours x v).card := by
  by_contra! c
  have := thirty_six_rays hx hv h5 h13 hr (by omega)
  omega

/-- **The theorem of the text.** -/
theorem six_neighbours_31 (hx : IsRays x) (h31 : Fintype.card V ≤ 31) (hv : CannotBeZero x v) (h5 : (untouched x (allBases x) (x v)).card = 5)
    (h13 : (usedRays x (allBases x) (x v)).card = 13) (hr : RepeatedTogether x v) : 6 ≤ (neighbours x v).card :=
  six_neighbours hx (by omega) hv h5 h13 hr

/-- The same for every ray of a Kochen-Specker system on at most 35 rays. -/
theorem ks_six_neighbours (h : IsKS x) (h35 : Fintype.card V ≤ 35) (v : V) (h5 : (untouched x (allBases x) (x v)).card = 5)
    (h13 : (usedRays x (allBases x) (x v)).card = 13) (hr : RepeatedTogether x v) : 6 ≤ (neighbours x v).card :=
  six_neighbours (ks_cannotBeZero h v).1 h35 (ks_cannotBeZero h v).2 h5 h13 hr

end SixNeighbours
