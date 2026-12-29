import StarBases.Main

/-!
# Controls

* `fake30`: a graph on 30 vertices without a 4-cycle, with exactly 11 triangles, four through the
  vertex 21 and seven loose ones, that has no colouring.  So "seven" cannot be raised for graphs,
  and the structure "30 rays, 11 bases, a ray in four bases" is not excluded by the graph alone.
* `apart_of_not_mem`: the hypothesis of the general form holds for every system `S` and every
  `z` in no base; so that form is not empty.
* `needs_ks`: without `IsKS` the statement is false.
-/

open scoped InnerProductSpace

namespace StarBases

open TenBases

/-- The neighbours of each vertex, as bits. -/
def nbr : List ℕ := [3145734, 36869, 1043, 2105392, 65580, 1049368, 2097536, 526656, 16608, 33561632, 268700164, 8423040, 536896002, 151560, 8663296, 16975874, 4358160, 269590528, 135808000, 538181760, 917537, 1069547593, 10551296, 6309888, 35684352, 18874880, 136314880, 69468160, 539100160, 271060992]

/-- `a` and `b` are joined (as a `Bool`). -/
def jn (a b : ℕ) : Bool := (nbr.getD a 0).testBit b

/-- The graph. -/
def fake30 : SimpleGraph (Fin 30) where
  Adj a b := jn a b = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

/-- No 4-cycle: two vertices have at most one common neighbour. -/
theorem fake30_square_free : ∀ a b c d : Fin 30, a ≠ b → c ≠ d →
    ¬(fake30.Adj a c ∧ fake30.Adj a d ∧ fake30.Adj b c ∧ fake30.Adj b d) := by
  have h : ∀ a b : Fin 30, a ≠ b → ∀ c : Fin 30, jn a c = true → jn b c = true →
      ∀ d : Fin 30, jn a d = true → jn b d = true → c = d := by decide +kernel
  rintro a b c d hab hcd ⟨h1, h2, h3, h4⟩
  exact hcd (h a b hab c h1 h3 d h2 h4)

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The triangles: seven loose ones `{3b, 3b+1, 3b+2}` and the four `{21, 22+2i, 23+2i}`. -/
theorem fake30_triangles : ∀ a b c : Fin 30, a < b → b < c →
    ((fake30.Adj a b ∧ fake30.Adj a c ∧ fake30.Adj b c) ↔
      (c.val < 21 ∧ a.val % 3 = 0 ∧ b.val = a.val + 1 ∧ c.val = a.val + 2) ∨
      (a.val = 21 ∧ b.val % 2 = 0 ∧ c.val = b.val + 1)) := by
  have h : ∀ a b c : Fin 30, a < b → b < c →
    ((jn a b = true ∧ jn a c = true ∧ jn b c = true) ↔
      (c.val < 21 ∧ a.val % 3 = 0 ∧ b.val = a.val + 1 ∧ c.val = a.val + 2) ∨
      (a.val = 21 ∧ b.val % 2 = 0 ∧ c.val = b.val + 1)) := by decide +kernel
  exact h

/-- One vertex `l b` in each loose triangle: two of them are joined, or one is joined to 21 and
for some `i` both `22+2i` and `23+2i` are joined to one. -/
def stopped (l : List ℕ) : Bool :=
  l.any (fun a => l.any fun b => jn a b) ||
  (l.any (fun a => jn a 21) &&
    [22, 24, 26, 28].any fun x => l.any (fun a => jn a x) && l.any fun a => jn a (x + 1))

theorem all_stopped : ∀ r0 r1 r2 r3 r4 r5 r6 : Fin 3,
    stopped [r0, 3 + r1, 6 + r2, 9 + r3, 12 + r4, 15 + r5, 18 + r6] = true := by decide +kernel

/-- **The graph has no colouring**: no set of vertices without two joined ones meets every
triangle. -/
theorem fake30_uncolourable (c : Set (Fin 30)) (hc : ∀ v ∈ c, ∀ w ∈ c, ¬fake30.Adj v w) :
    ∃ u v w, fake30.Adj u v ∧ fake30.Adj u w ∧ fake30.Adj v w ∧ u ∉ c ∧ v ∉ c ∧ w ∉ c := by
  by_contra hno
  have hit : ∀ u v w, fake30.Adj u v → fake30.Adj u w → fake30.Adj v w → u ∈ c ∨ v ∈ c ∨ w ∈ c := by
    intro u v w h1 h2 h3
    by_contra h
    push Not at h
    exact hno ⟨u, v, w, h1, h2, h3, h.1, h.2.1, h.2.2⟩
  have hc' : ∀ a b : ℕ, (∃ h : a < 30, (⟨a, h⟩ : Fin 30) ∈ c) → (∃ h : b < 30, (⟨b, h⟩ : Fin 30) ∈ c) →
      jn a b = false := by
    rintro a b ⟨ha, hac⟩ ⟨hb, hbc⟩
    exact Bool.eq_false_iff.mpr (hc _ hac _ hbc)
  have loose : ∀ b : ℕ, b < 7 → ∃ r : Fin 3, ∃ h : 3 * b + r.val < 30, (⟨3 * b + r, h⟩ : Fin 30) ∈ c := by
    intro b hb
    have t : ∀ b : Fin 7, jn (3 * b) (3 * b + 1) = true ∧ jn (3 * b) (3 * b + 2) = true ∧
      jn (3 * b + 1) (3 * b + 2) = true := by decide +kernel
    obtain ⟨t1, t2, t3⟩ := t ⟨b, hb⟩
    rcases hit ⟨3 * b, by omega⟩ ⟨3 * b + 1, by omega⟩ ⟨3 * b + 2, by omega⟩ t1 t2 t3 with h | h | h
    · exact ⟨0, by simp; omega, h⟩
    · exact ⟨1, by simp; omega, h⟩
    · exact ⟨2, by simp; omega, h⟩
  choose! r hr using loose
  have hs := all_stopped (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6)
  set l : List ℕ := [↑(r 0), 3 + ↑(r 1), 6 + ↑(r 2), 9 + ↑(r 3), 12 + ↑(r 4), 15 + ↑(r 5), 18 + ↑(r 6)]
    with hl
  have hlc : ∀ a ∈ l, ∃ h : a < 30, (⟨a, h⟩ : Fin 30) ∈ c := by
    intro a ha
    simp only [hl, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using hr 0 (by norm_num)
    · simpa using hr 1 (by norm_num)
    · simpa using hr 2 (by norm_num)
    · simpa using hr 3 (by norm_num)
    · simpa using hr 4 (by norm_num)
    · simpa using hr 5 (by norm_num)
    · simpa using hr 6 (by norm_num)
  -- a vertex joined to a member of `l` is not in `c`
  have key : ∀ x : ℕ, (l.any fun a => jn a x) = true → ¬∃ h : x < 30, (⟨x, h⟩ : Fin 30) ∈ c := by
    intro x hx hxc
    obtain ⟨a, ha, hax⟩ := List.any_eq_true.mp hx
    rw [hc' a x (hlc a ha) hxc] at hax
    exact absurd hax (by simp)
  unfold stopped at hs
  rcases Bool.or_eq_true_iff.mp hs with h | h
  · obtain ⟨a, ha, h⟩ := List.any_eq_true.mp h
    obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp h
    rw [hc' a b (hlc a ha) (hlc b hb)] at hab
    exact absurd hab (by simp)
  · obtain ⟨hz, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨x, hx, h⟩ := List.any_eq_true.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have t : ∀ x ∈ [22, 24, 26, 28], x + 1 < 30 ∧ jn 21 x = true ∧ jn 21 (x + 1) = true ∧
        jn x (x + 1) = true := by decide +kernel
    obtain ⟨t0, t1, t2, t3⟩ := t x hx
    rcases hit ⟨21, by norm_num⟩ ⟨x, by omega⟩ ⟨x + 1, t0⟩ t1 t2 t3 with h | h | h
    · exact key 21 hz ⟨_, h⟩
    · exact key x h1 ⟨_, h⟩
    · exact key (x + 1) h2 ⟨_, h⟩

/-- The hypothesis of `star_component` holds when `z` is in no base. -/
theorem apart_of_not_mem {S : Finset E} {z : E} (h : ∀ b ∈ bases S, z ∉ b) : StarApart S z :=
  fun _ _ _ b' hb' hz => absurd hz (h b' hb')

open scoped Classical in
/-- Without `IsKS` Theorem S is false: an orthonormal base alone has no base off its first ray. -/
theorem needs_ks : ∃ (S : Finset E) (z : E), (bases S).card = 1 ∧ z ∈ S ∧
    (∀ b ∈ bases S, z ∉ b → IsLoose S b) ∧ (basesOff S z).card = 0 := by
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  have hinj : Function.Injective B := B.orthonormal.linearIndependent.injective
  set S : Finset E := Finset.univ.image B with hS
  have hc : S.card = 3 := by rw [hS, Finset.card_image_of_injective _ hinj]; simp
  have ho : Orth S := by
    intro v hv w hw hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
    exact B.orthonormal.2 fun h => hne (by rw [h])
  have hb : bases S = {S} := by
    ext b
    rw [mem_bases, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact Finset.eq_of_subset_of_card_le h1 (by rw [hc, h2])
    · rintro rfl
      exact ⟨subset_rfl, hc, ho⟩
  have hz : B 0 ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨S, B 0, by rw [hb]; simp, hz, ?_, ?_⟩
  · intro b hbb hzb
    rw [hb, Finset.mem_singleton] at hbb
    exact absurd (hbb ▸ hz) hzb
  · rw [Finset.card_eq_zero, basesOff, Finset.filter_eq_empty_iff, hb]
    intro b hbb
    rw [Finset.mem_singleton] at hbb
    rw [hbb]; exact not_not.mpr hz

end StarBases
