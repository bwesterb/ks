import ThreeColours.Eighteen
import ThreeColours.Field

/-! The 31 rows with the poles: coordinates, and the 35 graphs are different. -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace ThreeColours

/-! ### Kernel checks -/

/-- The rows with the poles. -/
def full : List ℕ := kept.filter fun h => h ∉ four

theorem mem_full {h : ℕ} : h ∈ full ↔ h ∈ kept ∧ h ∉ four := by simp [full]

/-- The places of the poles. -/
def poleAt (h : ℕ) (i : Fin 13) : Fin 18 := Fin.ofNat 18 ((poles18.getD h []).getD i 0)

/-- The steps. -/
def stepAt (h : ℕ) : List (Fin 18 × Fin 18 × Fin 18) := (steps18.getD h []).map fun s => (Fin.ofNat 18 s.1, Fin.ofNat 18 s.2.1, Fin.ofNat 18 s.2.2)

/-- The places of the poles as a list. -/
def poleList (h : ℕ) : List (Fin 18) := (List.finRange 13).map (poleAt h)

/-- The quotient of the parallel integer vectors `u` and `v`. -/
def quot (u v : Fin 3 → ℤ) : ℤ := dotZ u v / dotZ v v

set_option maxRecDepth 100000 in
theorem coord_adj : ∀ h ∈ full, ∀ i j : Fin 18, i ≠ j → (dotZ (coord h i) (coord h j) = 0 ↔ adjb (row h) i j = true) := by decide +kernel

set_option maxRecDepth 100000 in
theorem coord_cr : ∀ h ∈ full, ∀ i j : Fin 18, i ≠ j → crZ (coord h i) (coord h j) ≠ 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem coord_ne : ∀ h ∈ full, ∀ i : Fin 18, coord h i ≠ 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem pole_places : ∀ h ∈ full, (∀ i j : Fin 13, i ≠ j → poleAt h i ≠ poleAt h j) ∧ (∀ i, coord h (poleAt h i) = poles i) ∧
    ∀ i j : Fin 13, i ≠ j → dotZ (poles i) (poles j) = 0 → adjb (row h) (poleAt h i) (poleAt h j) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem step_chain : ∀ h ∈ full, chainOk (row h) (stepAt h) (poleList h) = true := by decide +kernel

/-- The integer condition for a step. -/
def stepZ (h : ℕ) (s : Fin 18 × Fin 18 × Fin 18) : Bool :=
  let u := crZ (coord h s.2.1) (coord h s.2.2)
  let w := coord h s.1
  let q := quot u w
  u 0 == q * w 0 && u 1 == q * w 1 && u 2 == q * w 2

set_option maxRecDepth 100000 in
theorem step_int : ∀ h ∈ full, (stepAt h).all (stepZ h) = true := by decide +kernel

theorem step_ok (h : ℕ) (hh : h ∈ full) : chainOk (row h) (stepAt h) (poleList h) = true ∧ ∀ s ∈ stepAt h, crZ (coord h s.2.1) (coord h s.2.2) = quot (crZ (coord h s.2.1) (coord h s.2.2)) (coord h s.1) • coord h s.1 := by
  refine ⟨step_chain h hh, fun s hs => ?_⟩
  have := List.all_eq_true.1 (step_int h hh) s hs
  simp only [stepZ, Bool.and_eq_true, beq_iff_eq] at this
  funext i; fin_cases i
  · exact this.1.1
  · exact this.1.2
  · exact this.2

set_option maxRecDepth 100000 in
theorem all_found : ∀ h ∈ full, ∀ i : Fin 18, (i ∈ poleList h ∨ i ∈ (stepAt h).map Prod.fst) ∨ h ∈ turning ∧ (i = 16 ∨ i = 17) := by decide +kernel

/-- A good order of the poles for the search. -/
def order13 : Fin 13 → Fin 13 := ![0, 2, 8, 1, 3, 5, 11, 4, 9, 10, 7, 6, 12]

/-- The masks of the poles in this order. -/
def orderMask : List ℕ := [102, 1285, 27, 4244, 2572, 4673, 2209, 328, 1666, 304, 6402, 1104, 1064]

theorem order_ok : Function.Injective order13 ∧ ∀ i j, (maskGraph 13 orderMask).Adj i j → (maskGraph 13 poleMask).Adj (order13 i) (order13 j) := by decide +kernel

set_option maxRecDepth 100000 in
theorem four_noEmb : ∀ h ∈ four, noEmb orderMask (row h) 18 13 0 [] = true := by decide +kernel

/-! ### Coordinates -/

theorem vec_one (z : Fin 3 → ℤ) : vec 1 1 (fun j => (z j : ℝ)) = rv z := by
  ext i; fin_cases i <;> simp [vec, rv]

theorem found {h : ℕ} (hh : h ∈ full) {V : Type} {x : V → E} (hx : RealRays x) (e : maskGraph 18 (row h) ≃g orthGraph x) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, i ∈ poleList h ∨ i ∈ (stepAt h).map Prod.fst → ∃ r : ℝ, x (e i) = r • U (rv (coord h i)) := by
  obtain ⟨p1, p2, p3⟩ := pole_places h hh
  obtain ⟨s1, s2⟩ := step_ok h hh
  have hf : Function.Injective fun i : Fin 13 => e (poleAt h i) := fun i j hij => by
    by_contra hne
    exact p1 i j hne (e.injective hij)
  obtain ⟨U, hU⟩ := missingPair (x ∘ fun i : Fin 13 => e (poleAt h i)) (realRays_comp hx hf) fun i j _ _ ha => by
    obtain ⟨hne, hd⟩ := orthZ.1 ha
    exact (e.map_rel_iff'.2 (⟨p1 i j hne, p3 i j hne hd⟩ : (maskGraph 18 (row h)).Adj _ _)).2
  have := chain hx e one_pos one_pos (U := U) (P := fun i j => (coord h i j : ℝ)) (stepAt h) (poleList h) (fun s hs => ⟨(quot (crZ (coord h s.2.1) (coord h s.2.2)) (coord h s.1) : ℝ), ?_⟩) s1 (fun i hi => ?_)
  · exact ⟨U, fun i hi => by obtain ⟨r, hr⟩ := this i hi; exact ⟨r, by rw [← vec_one]; exact hr⟩⟩
  · have := s2 s hs
    funext j
    have := congrFun this j
    have := congrArg (Int.cast : ℤ → ℝ) this
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    push_cast at this
    rw [← this]
    fin_cases j <;> simp [qc, crZ]
  · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hi
    obtain ⟨r, hr⟩ := hU k
    exact ⟨r, by rw [vec_one, p2]; exact hr⟩

theorem coord_graph {h : ℕ} (hh : h ∈ full) : RealRays (fun i => rv (coord h i)) ∧ orthGraph (fun i => rv (coord h i)) = maskGraph 18 (row h) := by
  refine ⟨realRays_rv (coord_ne h hh) (coord_cr h hh), ?_⟩
  ext i j
  exact orthZ.trans (and_congr_right fun hij => coord_adj h hh i j hij)

/-! ### Different graphs -/

/-- Walks of length `k` from `v`. -/
def walks {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → V → ℕ
  | 0, _ => 1
  | k + 1, v => ∑ w, if G.Adj v w then walks G k w else 0

theorem walks_iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) : ∀ k v, walks H k (e v) = walks G k v
  | 0, _ => rfl
  | k + 1, v => by
    rw [walks, walks, ← e.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun w _ => ?_
    change (if H.Adj (e v) (e w) then walks H k (e w) else 0) = _
    have a : H.Adj (e v) (e w) ↔ G.Adj v w := e.map_rel_iff'
    rw [walks_iso e k w]; simp only [a]

/-- The table of walks. -/
def walkAt (h k : ℕ) (v : Fin 18) : ℕ := if k = 0 then 1 else ((walks18.getD h []).getD (k - 1) []).getD v 0

set_option maxRecDepth 100000 in
theorem walk_ok : ∀ h ∈ kept, ∀ k < 3, ∀ v : Fin 18, (∑ w, if (maskGraph 18 (row h)).Adj v w then walkAt h k w else 0) = walkAt h (k + 1) v := by decide +kernel

theorem walks_eq {h : ℕ} (hh : h ∈ kept) : ∀ k ≤ 3, ∀ v, walks (maskGraph 18 (row h)) k v = walkAt h k v
  | 0, _, _ => rfl
  | k + 1, hk, v => by
    rw [walks, ← walk_ok h hh k (by omega)]
    simp only [walks_eq hh k (by omega)]

/-- The number of walks of length six. -/
def six6 (h : ℕ) : ℕ := ∑ v, walkAt h 3 v ^ 2

set_option maxRecDepth 100000 in
theorem six6_inj : (kept.map six6).Nodup := by decide +kernel

theorem rows_differ {h h' : ℕ} (hh : h ∈ kept) (hh' : h' ∈ kept) (e : maskGraph 18 (row h) ≃g maskGraph 18 (row h')) : h = h' := by
  have : six6 h = six6 h' := by
    unfold six6
    simp only [← walks_eq hh 3 le_rfl, ← walks_eq hh' 3 le_rfl]
    symm
    rw [← e.toEquiv.sum_comp]
    exact Finset.sum_congr rfl fun v _ => congrArg (· ^ 2) (walks_iso e 3 v)
  exact List.inj_on_of_nodup_map six6_inj hh hh' this

theorem four_kept : ∀ h ∈ four, h ∈ kept := by decide

theorem thirtyFive : ThirtyFive := by
  refine ⟨by decide, by decide, fun h hh h' hh' ⟨e⟩ => rows_differ hh hh' e, fun h hh => ?_⟩
  by_cases h4 : h ∈ four
  · exact four_exist h h4
  · obtain ⟨h1, h2⟩ := coord_graph (mem_full.2 ⟨hh, h4⟩)
    exact ⟨_, h1, h2⟩

theorem withPoles : WithPoles := by
  refine ⟨four_kept, fun h hh V x hx ⟨e⟩ => ⟨fun ⟨f, U, hf, hU⟩ h4 => ?_, fun h4 => ?_⟩⟩
  · refine no_embedding (four_noEmb h h4) (fun i => e.symm (f (order13 i))) (e.symm.injective.comp (hf.comp order_ok.1)) fun i j ha => ?_
    replace ha := order_ok.2 i j ha
    rw [← pole_graph] at ha
    obtain ⟨hne, hd⟩ := ha
    obtain ⟨r, hr⟩ := hU (order13 i)
    obtain ⟨s, hs⟩ := hU (order13 j)
    exact e.symm.map_rel_iff'.2 ⟨hf.ne hne, (orth_smul hr hs (hx.1 _) (hx.1 _)).2 hd⟩
  · have hh' := mem_full.2 ⟨hh, h4⟩
    obtain ⟨U, hU⟩ := found hh' hx e
    obtain ⟨p1, p2, _⟩ := pole_places h hh'
    refine ⟨fun i => e (poleAt h i), U, fun i j hij => ?_, fun i => ?_⟩
    · by_contra hne
      exact p1 i j hne (e.injective hij)
    · obtain ⟨r, hr⟩ := hU (poleAt h i) (.inl (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))
      exact ⟨r, by rw [← p2]; exact hr⟩

/-! ### The table -/

set_option maxRecDepth 100000 in
theorem types24 : ∀ h ∈ full, h ∉ turning → countType h [0, 0, 1] = 3 ∧ countType h [0, 1, 1] = 6 ∧ countType h [1, 1, 1] = 4 ∧
      (countType h [1, 1, 2] = 5 ∨ countType h [1, 1, 2] = 3 ∧ countType h [1, 2, 3] = 1 ∧ countType h [1, 4, 5] = 1) := by decide +kernel

set_option maxRecDepth 100000 in
theorem counts24 : (kept.filter fun h => h ∉ four ∧ h ∉ turning ∧ countType h [1, 1, 2] = 5).length = 15 ∧ (kept.filter fun h => h ∉ four ∧ h ∉ turning ∧ countType h [1, 1, 2] = 3).length = 9 := by decide +kernel

theorem twentyFour : TwentyFour := by
  refine ⟨fun h hh h4 ht => ⟨fun V x hx ⟨e⟩ => ?_, types24 h (mem_full.2 ⟨hh, h4⟩) ht⟩, counts24⟩
  have hh' := mem_full.2 ⟨hh, h4⟩
  obtain ⟨U, hU⟩ := found hh' hx e
  exact ⟨e.toEquiv, U, fun i => hU i ((all_found h hh' i).resolve_right fun h => ht h.1)⟩

set_option maxRecDepth 100000 in
theorem turning_ok : ∀ h ∈ turning, h ∈ kept ∧ h ∉ four ∧ ∃ b : Fin 18, (∀ v, (maskGraph 18 (row h)).Adj 16 v ↔ v = 17 ∨ v = b) ∧ (∀ v, (maskGraph 18 (row h)).Adj 17 v ↔ v = 16 ∨ v = b) ∧
  absSorted (coord h b) = [1, 1, 1] ∧ (Finset.univ.filter fun i : Fin 18 => i ≠ 16 ∧ i ≠ 17 ∧ absSorted (coord h i) = [0, 0, 1]).card = 3 ∧ (Finset.univ.filter fun i : Fin 18 => i ≠ 16 ∧ i ≠ 17 ∧ absSorted (coord h i) = [0, 1, 1]).card = 6 ∧
  (Finset.univ.filter fun i : Fin 18 => i ≠ 16 ∧ i ≠ 17 ∧ absSorted (coord h i) = [1, 1, 1]).card = 4 ∧ (Finset.univ.filter fun i : Fin 18 => i ≠ 16 ∧ i ≠ 17 ∧ absSorted (coord h i) = [1, 1, 2]).card = 3 := by decide +kernel

theorem sevenTurning : SevenTurning := by
  refine ⟨by decide, fun h ht => ?_⟩
  obtain ⟨h1, h2, b, h3, h4, h5, h6, h7, h8, h9⟩ := turning_ok h ht
  refine ⟨h1, h2, 16, 17, b, by decide, h3, h4, h5, h6, h7, h8, h9, fun V x hx e => ?_⟩
  have hh' := mem_full.2 ⟨h1, h2⟩
  obtain ⟨U, hU⟩ := found hh' hx e
  exact ⟨U, fun i hp hq => hU i ((all_found h hh' i).resolve_right fun h => h.2.elim hp hq)⟩

end ThreeColours
