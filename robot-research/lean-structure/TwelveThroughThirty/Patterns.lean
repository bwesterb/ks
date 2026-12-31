import TwelveThroughThirty.Eight
import LastPattern.Main
import SevenApart30.Main
import ElevenThrough28.Main

/-!
# The reduction of 056x: exactly eleven bases, exactly 30 rays, four patterns

* `eleven_or_twelve`: an uncolourable family with fewer than twelve bases has exactly eleven, and so has the subfamily of the rays that lie in a base;
* `centres_of`: 30 rays covered by eleven bases: three rays lie in two bases, all others in one;
* `patterns`: the four patterns;
* `no_triangle`, `not_29`: the first pattern and the case of 29 rays, from the earlier searches;
* `twelve_of`: the theorem from the three exclusions `NoPath`, `NoEdge`, `NoThree`.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TwelveThroughThirty

open EndPrices
open TwoMoreLines (Covered11 ContactBound centreGraph)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

theorem Joined.symm {a b : V} (h : Joined x a b) : Joined x b a := h.imp fun _ k => ⟨k.1, k.2.2, k.2.1⟩

/-- Thirty rays covered by eleven bases: three of them lie in two bases. -/
theorem centres_of (S : Covered11 x) (h30 : Fintype.card V = 30) : ∃ a b d, Centres x a b d := by
  obtain ⟨h1, h2⟩ := counts S.flat
  rw [S.eleven] at h2
  have h3 : ({v | IsShared 𝔾 v} : Finset V).card = 3 := by
    have : numShared 𝔾 = 3 := by omega
    rw [← this]; unfold numShared; congr
  obtain ⟨a, b, d, ab, ad, bd, h⟩ := Finset.card_eq_three.1 h3
  refine ⟨a, b, d, S, h30, ab, ad, bd, fun u => ?_⟩
  have := Finset.ext_iff.1 h u
  simpa using this

namespace Centres
variable {a b d : V}

theorem perm₁ (C : Centres x a b d) : Centres x b a d :=
  ⟨C.covered, C.rays, C.ab.symm, C.bd, C.ad, fun u => by rw [C.shared]; tauto⟩

theorem perm₂ (C : Centres x a b d) : Centres x a d b :=
  ⟨C.covered, C.rays, C.ad, C.ab, C.bd.symm, fun u => by rw [C.shared]; tauto⟩

end Centres

/-- **The four patterns** (table of 056x). -/
theorem patterns {a b d : V} (C : Centres x a b d) :
    ∃ a b d, Centres x a b d ∧ (
      (Joined x a b ∧ Joined x a d ∧ Joined x b d) ∨ (Joined x a b ∧ Joined x b d ∧ ¬Joined x a d) ∨
      (Joined x a b ∧ ¬Joined x a d ∧ ¬Joined x b d) ∨ (¬Joined x a b ∧ ¬Joined x a d ∧ ¬Joined x b d)) := by
  by_cases h1 : Joined x a b <;> by_cases h2 : Joined x a d <;> by_cases h3 : Joined x b d
  · exact ⟨a, b, d, C, by tauto⟩
  · exact ⟨b, a, d, C.perm₁, by have := h1.symm; tauto⟩
  · exact ⟨a, b, d, C, by tauto⟩
  · exact ⟨a, b, d, C, by tauto⟩
  · exact ⟨a, d, b, C.perm₂, by have := h3.symm; tauto⟩
  · exact ⟨a, d, b, C.perm₂, by have := fun h : Joined x d b => h3 h.symm; tauto⟩
  · exact ⟨b, d, a, C.perm₁.perm₂, by
      have := fun h : Joined x b a => h1 h.symm
      have := fun h : Joined x d a => h2 h.symm
      tauto⟩
  · exact ⟨a, b, d, C, by tauto⟩

/-! ### The earlier results -/

theorem eleven_of (S : Covered11 x) (h29 : 29 ≤ Fintype.card V) : SevenApart30.Eleven x :=
  ⟨S.ks, S.eleven, S.covered, h29⟩

/-- **056f and 056g**: no base consists of three centres. -/
theorem shared_free (S₁ : SevenApart30.StarSearch30) (S₂ : SevenApart30.StarSearch29) (S : Covered11 x) (h29 : 29 ≤ Fintype.card V) {t : Finset V}
    (ht : t ∈ bases 𝔾) : ∃ v ∈ t, ¬IsShared 𝔾 v := by
  obtain ⟨v, hv, h1⟩ := SevenApart30.private_ray S₁ S₂ (eleven_of S h29) ht
  refine ⟨v, hv, fun hs => ?_⟩
  have h2 : 2 ≤ numBases 𝔾 v := hs
  have h1 : numBases 𝔾 v = 1 := h1
  omega

/-- Three centres, pairwise in a common base, form a base. -/
theorem base_of_joined {a b d : V} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) (h1 : Joined x a b) (h2 : Joined x a d) (h3 : Joined x b d) :
    ({a, b, d} : Finset V) ∈ bases 𝔾 := by
  have key : ∀ {u v : V}, u ≠ v → Joined x u v → (𝔾).Adj u v := fun huv ⟨_, ht, hu, hv⟩ => adj_of ht hu hv huv
  exact base_of (key ab h1) (key ad h2) (key bd h3)

/-- **The first pattern** (056f). -/
theorem no_triangle (S₁ : SevenApart30.StarSearch30) (S₂ : SevenApart30.StarSearch29) {a b d : V} (C : Centres x a b d) :
    ¬(Joined x a b ∧ Joined x a d ∧ Joined x b d) := by
  rintro ⟨h1, h2, h3⟩
  obtain ⟨v, hv, h⟩ := shared_free S₁ S₂ C.covered (by rw [C.rays]; norm_num) (base_of_joined C.ab C.ad C.bd h1 h2 h3)
  exact h ((C.shared v).2 (by simpa using hv))

/-- **056j, 056g** and the lines before them: not 29 rays. -/
theorem not_29 (H : Earlier) (S : Covered11 x) : Fintype.card V ≠ 29 := fun h29 => by
  obtain ⟨u, v, w, uv, uw, vw⟩ := LastPattern.triangle_of_centres H.nine H.eight H.last H.lineSix H.lineSeven S h29
  obtain ⟨z, hz, h⟩ := shared_free H.star30 H.star29 S h29.ge (base_of_joined (fun e => uv.1 (Subtype.ext e)) (fun e => uw.1 (Subtype.ext e))
    (fun e => vw.1 (Subtype.ext e)) uv.2 uw.2 vw.2)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  exacts [h u.2, h v.2, h w.2]

/-- The limits that 056p uses. -/
theorem Earlier.limits (H : Earlier) : ElevenThrough28.ContactLimits := ⟨H.seven, H.sevenOne,
  fun _ h h11 _ hR c hd hT => eight_untouched H.eight h (by omega) hR c hd hT, H.nine⟩

/-- **The reduction of 056x**: fewer than twelve bases and at most 30 rays give exactly eleven bases on exactly 30 rays, each in a base, in one of
the three patterns that remain. -/
theorem reduction (H : Earlier) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (h12 : (bases 𝔾).card < 12) :
    ∃ (W : Type) (_ : Fintype W) (y : W → E) (a b d : W), Centres y a b d ∧
      ((Joined y a b ∧ Joined y b d ∧ ¬Joined y a d) ∨ (Joined y a b ∧ ¬Joined y a d ∧ ¬Joined y b d) ∨
        (¬Joined y a b ∧ ¬Joined y a d ∧ ¬Joined y b d)) := by
  have S := ElevenThrough28.cov_covered h (by omega)
  have c1 := ElevenThrough28.covered_card H.limits S
  have c2 : Fintype.card (ElevenThrough28.Cov x) ≤ Fintype.card V := Fintype.card_subtype_le _
  have c3 := not_29 H S
  obtain ⟨a, b, d, C⟩ := centres_of S (by omega)
  obtain ⟨a, b, d, C, hp⟩ := patterns C
  exact ⟨_, _, _, a, b, d, C, hp.resolve_left (no_triangle H.star30 H.star29 C)⟩

/-- **056x from the three exclusions.** -/
theorem twelve_of (H : Earlier) (h1 : NoPath) (h2 : NoEdge) (h3 : NoThree) : TwelveBases := by
  intro V _ x h h30
  by_contra hn
  obtain ⟨W, _, y, a, b, d, C, k | k | k⟩ := reduction H h h30 (by omega)
  exacts [h1 y C k.1 k.2.1 k.2.2, h2 y C k.1 k.2.1 k.2.2, h3 y C k.1 k.2.1 k.2.2]

end TwelveThroughThirty
