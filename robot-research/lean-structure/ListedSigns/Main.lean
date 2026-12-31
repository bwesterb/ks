import ListedSigns.Statement
import EvenBases.High
import PathSigns.Sound

/-!
# Complete lists of refuted graphs prove the hypothesis `NoFourfold`

`found_refutes` is general: rays whose right angles contain a refuted graph do not exist.
`highFamily`: the even families left by section 1 of 057zzap are of the kind that is listed.
`noFourfold`: with complete lists, `EvenBases.NoFourfold` holds.  `through31`: then rows and lists
leave only families in which every ray is in exactly two bases.
-/

open scoped InnerProductSpace
open TriangleRules
open SevenAndThree (RealRays)

namespace ListedSigns

open EvenBases PathSigns

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)}

/-- **General**: a refuted graph is found among the right angles of no real rays. -/
theorem found_refutes {n m : ℕ} (hn : n ≤ 62) {L : List (List ℕ)} (small : ∀ l ∈ L, ∀ b ∈ l, b < 64 ^ m)
    (no : AllRefuted n m L) (hx : RealRays x) {G : SimpleGraph V} (le : G ≤ orthGraph x) : ¬Found n m L G := by
  rintro ⟨l, hl, b, hb, f, inj, adj⟩
  refine (notEmbeddable_iff hn (small l hl b hb)).1 (no l hl b hb) ⟨fun i => x (f i), fun i => hx.1 _, fun i j ij r => hx.2 _ _ (fun e => ij (inj e)) r, fun i j a => ?_⟩
  exact (le (adj i j a)).2

theorem frame_le (h : EvenFamily x T) : frameGraph T ≤ orthGraph x := fun v w a => by
  obtain ⟨ne, t, ht, hv, hw⟩ := a
  exact (h.base t ht).isClique hv hw ne

/-- **Real even families with 22 bases are of the listed kind.** -/
theorem highFamily (hx : RealRays x) (h : EvenFamily x T) (two : ∀ v ∈ used T, mult T v = 2 ∨ mult T v = 4) (c : T.card = 22) :
    HighFamily (used T).card (numFour T) T := by
  obtain ⟨y, u, e⟩ := unit_of hx h
  refine ⟨fun t ht => (h.base t ht).card_eq, c, rfl, two, rfl, fun t ht v hv w hw vw => ?_, fun a b p q ab pq => ?_⟩
  · rintro ⟨mv, mw⟩
    have uv : v ∈ used T := mem_used.2 ⟨t, ht, hv⟩
    have le := le_card u two uv
    rw [outer_eq u two v, mv, c] at le
    have : 0 < fourMates T v := Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨mem_mates.2 ⟨t, ht, hv, hw, vw.symm⟩, mw⟩⟩
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    have L := frame_le h
    have o : ∀ {v w}, (frameGraph T).Adj v w → (orthGraph y).Adj v w := fun k => e ▸ L k
    exact pq (u.sq a b p q ab (o h1) (o h2) (o h3) (o h4))

/-- **The search hypothesis of `EvenBases` from two complete lists of refuted graphs.** -/
theorem noFourfold {m₁ m₂ : ℕ} {L₁ L₂ : List (List ℕ)} (s₁ : ∀ l ∈ L₁, ∀ b ∈ l, b < 64 ^ m₁) (s₂ : ∀ l ∈ L₂, ∀ b ∈ l, b < 64 ^ m₂)
    (n₁ : AllRefuted 30 m₁ L₁) (n₂ : AllRefuted 31 m₂ L₂) (c₁ : Complete 30 3 m₁ L₁) (c₂ : Complete 31 2 m₂ L₂) : NoFourfold := by
  intro V _ x T hx h two c
  have H := highFamily hx h two c
  rintro (⟨a, b⟩ | ⟨a, b⟩) <;> rw [a, b] at H
  · exact found_refutes (by norm_num) s₂ n₂ hx (frame_le h) (c₂ V T H)
  · exact found_refutes (by norm_num) s₁ n₁ hx (frame_le h) (c₁ V T H)

/-- **057zzap, sections 1 to 3**: through 31 rays, every ray of an even family is in exactly two of its bases. -/
theorem always_twice (no : NoFourfold) (hx : RealRays x) (h : EvenFamily x T) (n : (used T).card ≤ 31) : ∀ v ∈ used T, mult T v = 2 := fun v hv => by
  obtain ⟨a, b⟩ := rowsThrough31 V x T hx h n
  have q0 : numFour T = 0 := by
    rcases b with b | ⟨c, d⟩
    · exact b
    · exact absurd d (no V x T hx h a c)
  refine (a v hv).resolve_right fun k => ?_
  exact Finset.notMem_empty v (Finset.card_eq_zero.1 q0 ▸ Finset.mem_filter.2 ⟨hv, k⟩)

end ListedSigns
