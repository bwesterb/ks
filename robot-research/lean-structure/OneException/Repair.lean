import OneException.Matching
import SharedDegree.Main

/-!
# Colourings and matchings (math-model 041b, section 1)

* `repair`: the shared rays of a matching together with the rays of a colouring outside the matched bases.
* `extend`: a colouring that meets all **exposed** bases can be changed into one that meets all bases.
* `exposed_marked`, `exposed_unmarked`, `eight_free`.
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree
open scoped InnerProductSpace

namespace OneException
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {h : V}

/-- No two members orthogonal, as edges. -/
abbrev Ind (x : V → E) (c : Set V) : Prop := ∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b

theorem ind_iff {c : Set V} : Ind x c ↔ NoRightAngle x c :=
  ⟨fun H a ha b hb n e => H a ha b hb ⟨n, e⟩, fun H a ha b hb e => H a ha b hb e.1 e.2⟩

theorem mem_rays {F : Finset (Finset V)} {v : V} : v ∈ Partial.raysOf F ↔ ∃ A ∈ F, v ∈ A := by simp [Partial.raysOf]

theorem mem_marked {A : Finset V} : A ∈ marked T h ↔ A ∈ T ∧ h ∈ A := by simp [marked]
theorem mem_unmarked {A : Finset V} : A ∈ unmarked T h ↔ A ∈ T ∧ h ∉ A := by simp [unmarked]
theorem unmarked_sub : unmarked T h ⊆ T := Finset.filter_subset _ _

namespace Setup
variable (S : Setup x T h)
include S

theorem adj {A : Finset V} (hA : A ∈ T) {u v : V} (hu : u ∈ A) (hv : v ∈ A) (n : u ≠ v) : (orthGraph x).Adj u v :=
  (S.base A hA).1 hu hv n

theorem three {A : Finset V} (hA : A ∈ T) : A.card = 3 := (S.base A hA).2

theorem sq : NoFourfold.NoSquare (orthGraph x) := square S.rays

/-- A ray outside a base is orthogonal to at most one ray of the base. -/
theorem hit {A : Finset V} (hA : A ∈ T) {p u v : V} (hp : p ∉ A) (hu : u ∈ A) (hv : v ∈ A) (h1 : (orthGraph x).Adj p u)
    (h2 : (orthGraph x).Adj p v) : u = v :=
  hit_le S.sq (S.three hA) (fun _ ha _ hb n => S.adj hA ha hb n) hp hu hv h1 h2

/-- Two different bases share at most one ray. -/
theorem share {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (hne : A ≠ B) {u v : V} (h1 : u ∈ A) (h2 : v ∈ A) (h3 : u ∈ B)
    (h4 : v ∈ B) : u = v := by
  by_contra huv
  obtain ⟨w, hw, hwu, hwv, hall⟩ := third (S.three hA) h1 h2 huv
  by_cases hwB : w ∈ B
  · refine hne (Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [S.three hA, S.three hB]))
    rcases hall z hz with rfl | rfl | rfl <;> assumption
  · exact huv (S.hit hB hwB h3 h4 (S.adj hA hw h1 hwu) (S.adj hA hw h2 hwv))

/-- An ordinary ray lies in no three bases. -/
theorem two {A B C : Finset V} (hA : A ∈ T) (hB : B ∈ T) (hC : C ∈ T) {v : V} (hv : v ≠ h) (h1 : v ∈ A) (h2 : v ∈ B)
    (h3 : v ∈ C) : A = B ∨ A = C ∨ B = C := by
  by_contra! hcon
  obtain ⟨w, hw, hwv⟩ : ∃ w ∈ C, w ≠ v := Finset.exists_mem_ne (by rw [S.three hC]; norm_num) v
  rcases S.only A hA B hB hcon.1 v hv h1 h2 C hC w hw (S.adj hC h3 hw hwv.symm).2 with e | e
  · exact hwv (S.share hA hC hcon.2.1 e h1 hw h3)
  · exact hwv (S.share hB hC hcon.2.2 e h2 hw h3)

theorem nbr {A B C : Finset V} (hA : A ∈ T) (hB : B ∈ T) (hne : A ≠ B) (hC : C ∈ T) {v w : V} (hv : v ≠ h) (h1 : v ∈ A)
    (h2 : v ∈ B) (hw : w ∈ C) (e : (orthGraph x).Adj v w) : w ∈ A ∨ w ∈ B :=
  S.only A hA B hB hne v hv h1 h2 C hC w hw e.2

theorem nocol {c : Set V} (hc : Ind x c) : ∃ A ∈ T, ∀ v ∈ A, v ∉ c := S.minimal.1 c (ind_iff.1 hc)

/-- **Selecting the edge rays of a matching** `M`: the rays of `c` outside the matched bases stay. -/
theorem repair {U M : Finset (Finset V)} (hU : U ⊆ T) (hMU : M ⊆ U) (hM : Matchable (ordGraph h) M) {c : Set V} (hc : Ind x c)
    (hh : h ∈ c → ∀ A ∈ U, h ∉ A) (hr : ∀ A ∈ U, A ∉ M → ∃ v ∈ A, v ∈ c ∧ ∀ C ∈ M, v ∉ C) :
    ∃ c', Ind x c' ∧ (∀ A ∈ U, ∃ v ∈ A, v ∈ c') ∧ (h ∈ c → ∀ A ∈ T, h ∈ A → ∃ v ∈ A, v ∈ c') := by
  obtain ⟨m, hm⟩ := hM
  have MT : ∀ {A}, A ∈ M → A ∈ T := fun hA => hU (hMU hA)
  have key : ∀ A ∈ M, ∀ v, v ≠ h → v ∈ A → v ∈ m A → ∀ C ∈ T, ∀ w ∈ C, (orthGraph x).Adj v w → w ∈ A ∨ w ∈ m A :=
    fun A hA v hv h1 h2 C hC w hw e => S.nbr (MT hA) (MT (hm A hA).1) (hm A hA).2.1.1 hC hv h1 h2 hw e
  refine ⟨{v | (∃ A ∈ M, v ≠ h ∧ v ∈ A ∧ v ∈ m A) ∨ v ∈ c ∧ (∃ A ∈ T, v ∈ A) ∧ ∀ A ∈ M, v ∉ A}, ?_, fun A hA => ?_,
    fun hhc A hA hhA => ⟨h, hhA, Or.inr ⟨hhc, ⟨A, hA, hhA⟩, fun C hC => hh hhc C (hMU hC)⟩⟩⟩
  · rintro v (⟨A, hA, v0, v1, v2⟩ | ⟨v0, ⟨A, hA, v1⟩, v2⟩) w (⟨B, hB, w0, w1, w2⟩ | ⟨w0, ⟨B, hB, w1⟩, w2⟩) e
    · have hm' := hm B hB
      have : v ∈ B ∧ v ∈ m B := by
        rcases key A hA v v0 v1 v2 B (MT hB) w w1 e with h3 | h3
        · rcases S.two (MT hA) (MT hB) (MT hm'.1) w0 h3 w1 w2 with e1 | e1 | e1
          · exact ⟨e1 ▸ v1, e1 ▸ v2⟩
          · rw [e1, hm'.2.2] at v2; exact ⟨v2, e1 ▸ v1⟩
          · exact absurd e1 hm'.2.1.1
        · rcases S.two (MT (hm A hA).1) (MT hB) (MT hm'.1) w0 h3 w1 w2 with e1 | e1 | e1
          · have := (hm A hA).2.2
            rw [e1] at this
            exact ⟨e1 ▸ v2, this ▸ v1⟩
          · have := (hm A hA).2.2
            rw [e1, hm'.2.2] at this
            exact ⟨this ▸ v1, e1 ▸ v2⟩
          · exact absurd e1 hm'.2.1.1
      exact e.ne (S.share (MT hB) (MT hm'.1) hm'.2.1.1 this.1 w1 this.2 w2)
    · rcases key A hA v v0 v1 v2 B hB w w1 e with h3 | h3
      · exact w2 _ hA h3
      · exact w2 _ (hm A hA).1 h3
    · rcases key B hB w w0 w1 w2 A hA v v1 e.symm with h3 | h3
      · exact v2 _ hB h3
      · exact v2 _ (hm B hB).1 h3
    · exact hc v v0 w w0 e
  · by_cases hAM : A ∈ M
    · obtain ⟨h1, ⟨-, v, h2, h3, h4⟩, -⟩ := hm A hAM
      exact ⟨v, h3, Or.inl ⟨A, hAM, h2, h3, h4⟩⟩
    · obtain ⟨v, h1, h2, h3⟩ := hr A hA hAM
      exact ⟨v, h1, Or.inr ⟨h2, ⟨A, hU hA, h1⟩, h3⟩⟩

/-- **Only exposed bases matter.**  A colouring that meets every exposed base of `U` can be changed into one that meets all of
`U`. -/
theorem extend {U : Finset (Finset V)} (hU : U ⊆ T) {c : Set V} (hc : Ind x c) (hh : h ∈ c → ∀ A ∈ U, h ∉ A)
    (hr : ∀ A, Exposed (ordGraph h) U A → ∃ v ∈ A, v ∈ c) :
    ∃ c', Ind x c' ∧ (∀ A ∈ U, ∃ v ∈ A, v ∈ c') ∧ (h ∈ c → ∀ A ∈ T, h ∈ A → ∃ v ∈ A, v ∈ c') := by
  let P : Finset V → V → Finset V → Prop := fun A v B => v ∈ A ∧ v ∈ c ∧ B ∈ U ∧ B ≠ A ∧ v ∈ B
  set M₀ := U.filter fun A => ∃ v B, P A v B with hM₀
  have ex : ∀ A, ∃ v B, A ∈ M₀ → P A v B := fun A => by
    by_cases e : A ∈ M₀
    · obtain ⟨v, B, h1⟩ := (Finset.mem_filter.1 e).2; exact ⟨v, B, fun _ => h1⟩
    · exact ⟨h, A, fun h1 => absurd h1 e⟩
  choose v m hvm using ex
  have MU : ∀ {A}, A ∈ M₀ → A ∈ U := fun hA => (Finset.mem_filter.1 hA).1
  have hmat : Matchable (ordGraph h) M₀ := ⟨m, fun A hA => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hvm A hA
    have hvh : v A ≠ h := fun e => hh (e ▸ h2) A (MU hA) (e ▸ h1)
    have hm : m A ∈ M₀ := Finset.mem_filter.2 ⟨h3, v A, A, h5, h2, MU hA, h4.symm, h1⟩
    refine ⟨hm, ⟨h4.symm, v A, hvh, h1, h5⟩, ?_⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := hvm _ hm
    have e : v (m A) = v A := by
      by_contra n; exact hc _ g2 _ h2 (S.adj (hU h3) g1 h5 n)
    rw [e] at g5
    rcases S.two (hU g3) (hU h3) (hU (MU hA)) hvh g5 h5 h1 with e1 | e1 | e1
    · exact absurd e1 g4
    · exact e1
    · exact absurd e1 h4⟩
  obtain ⟨M, h1, h2⟩ := exists_max_superset (fun A hA => MU hA) hmat
  refine S.repair hU h2.1 h2.2.1 hc hh fun A hA hAM => ?_
  obtain ⟨w, hw, hwc⟩ := hr A ⟨hA, M, h2, hAM⟩
  exact ⟨w, hw, hwc, fun C hC hwC => hAM (h1 (Finset.mem_filter.2 ⟨hA, w, C, hw, hwc, h2.1 hC, fun e => hAM (e ▸ hC), hwC⟩))⟩

/-- A colouring of all bases but `B`. -/
theorem without {B : Finset V} (hB : B ∈ T) : ∃ c, Ind x c ∧ (∀ v ∈ B, v ∉ c) ∧ ∀ A ∈ T, A ≠ B → ∃ v ∈ A, v ∈ c := by
  have h1 := S.minimal.2 B hB
  unfold SevenCaps.Uncolourable at h1
  push Not at h1
  obtain ⟨c, hc, h2⟩ := h1
  have h3 : ∀ A ∈ T, A ≠ B → ∃ v ∈ A, v ∈ c := fun A hA n => h2 A (Finset.mem_erase.2 ⟨n, hA⟩)
  refine ⟨c, ind_iff.2 hc, ?_, h3⟩
  obtain ⟨A, hA, h4⟩ := S.nocol (ind_iff.2 hc)
  by_cases e : A = B
  · exact e ▸ h4
  · obtain ⟨v, hv, hvc⟩ := h3 A hA e
    exact absurd hvc (h4 v hv)

theorem exposed_marked {A : Finset V} (hA : A ∈ T) (hh : h ∈ A) : Exposed (ordGraph h) T A := by
  by_contra hno
  obtain ⟨c, hc, h1, h2⟩ := S.without hA
  obtain ⟨c', hc', h3, -⟩ := S.extend subset_rfl hc (fun e => absurd e (h1 h hh)) fun B hB => h2 B hB.1 fun e => hno (e ▸ hB)
  obtain ⟨B, hB, h4⟩ := S.nocol hc'
  obtain ⟨v, hv, hvc⟩ := h3 B hB
  exact h4 v hv hvc

/-- A colouring with `h` for all bases that miss `h` and are exposed in `G'` gives a colouring of the whole list. -/
theorem no_free {c : Set V} (hc : Ind x c) (hh : h ∈ c) (h1 : ∀ A ∈ free T h, ∃ v ∈ A, v ∈ c) : False := by
  obtain ⟨c', hc', h3, h4⟩ := S.extend (U := unmarked T h) unmarked_sub hc (fun _ A hA => (mem_unmarked.1 hA).2) fun A hA =>
    h1 A (Finset.mem_filter.2 ⟨unmarked_sub hA.1, hA⟩)
  obtain ⟨B, hB, h5⟩ := S.nocol hc'
  obtain ⟨v, hv, hvc⟩ : ∃ v ∈ B, v ∈ c' := by
    by_cases e : h ∈ B
    · exact h4 hh B hB e
    · exact h3 B (mem_unmarked.2 ⟨hB, e⟩)
  exact h5 v hv hvc

theorem exposed_unmarked {A : Finset V} (hA : A ∈ T) (_ : h ∉ A) :
    Exposed (ordGraph h) T A ∨ Exposed (ordGraph h) (unmarked T h) A := by
  by_contra! hno
  obtain ⟨c, hc, h1, h2⟩ := S.without hA
  by_cases hhc : h ∈ c
  · exact S.no_free hc hhc fun B hB => h2 B (Finset.mem_filter.1 hB).1 fun e => hno.2 (e ▸ (Finset.mem_filter.1 hB).2)
  · obtain ⟨c', hc', h3, -⟩ := S.extend subset_rfl hc (fun e => absurd e hhc) fun B hB => h2 B hB.1 fun e => hno.1 (e ▸ hB)
    obtain ⟨B, hB, h4⟩ := S.nocol hc'
    obtain ⟨v, hv, hvc⟩ := h3 B hB
    exact h4 v hv hvc

/-- At least eight bases are exposed in `G'` (math-model 025b).  No independence is needed. -/
theorem eight_free : 8 ≤ (free T h).card := by
  by_contra hlt
  obtain ⟨c, hc, hhc, h1⟩ := fixed S.rays S.base (free T h) (Finset.filter_subset _ _) h
    (fun A hA => (mem_unmarked.1 (Finset.mem_filter.1 hA).2.1).2) (by omega)
  exact S.no_free hc hhc h1

/-- A base that misses `h` does not share exactly one ray: no leaf in `G` without `h`. -/
theorem no_leaf {B C : Finset V} (hB : B ∈ T) (hhB : h ∉ B) (hC : C ∈ T) (hBC : (ordGraph h).Adj B C) :
    ∃ D ∈ T, D ≠ C ∧ (ordGraph h).Adj B D := by
  by_contra! hno
  obtain ⟨n, u, hu, uB, uC⟩ := hBC
  obtain ⟨c, hc, h1, h2⟩ := S.without hC
  have priv : ∀ D ∈ T, D ≠ B → D ≠ C → ∀ v ∈ D, v ∉ B := fun D hD n1 n2 v hv hvB =>
    hno D hD n2 ⟨n1.symm, v, fun e => hhB (e ▸ hvB), hvB, hv⟩
  obtain ⟨A, hA, h3⟩ := S.nocol (c := insert u {v | v ∈ c ∧ v ∉ B ∧ ∃ A ∈ T, v ∈ A}) (by
    have key : ∀ w, w ∈ c → w ∉ B → (∃ A ∈ T, w ∈ A) → ¬(orthGraph x).Adj u w := fun w h4 h5 ⟨A, hA, h6⟩ e => by
      rcases S.nbr hB hC n hA hu uB uC h6 e with h7 | h7
      · exact h5 h7
      · exact h1 w h7 h4
    rintro a (rfl | ⟨a1, a2, a3⟩) b (rfl | ⟨b1, b2, b3⟩) e
    · exact e.ne rfl
    · exact key b b1 b2 b3 e
    · exact key a a1 a2 a3 e.symm
    · exact hc a a1 b b1 e)
  by_cases e1 : A = B
  · subst e1; exact h3 u uB (by simp)
  by_cases e2 : A = C
  · subst e2; exact h3 u uC (by simp)
  obtain ⟨v, hv, hvc⟩ := h2 A hA e2
  exact h3 v hv (Or.inr ⟨hvc, priv A hA e1 e2 v hv, A, hA, hv⟩)

end Setup

/-- **Section 1.** -/
theorem basesMatter : BasesMatter := fun _ _ _ S => ⟨fun _ h1 h2 => S.exposed_marked h1 h2, fun _ h1 h2 => S.exposed_unmarked h1 h2⟩

end OneException
