import ThreeCentres.Counts

/-! # Reading an example: from its table of right angles to the statements about it -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting ThreeTerminals

namespace ThreeCentres

section
variable {n : ℕ} {x : Fin n → E} {rows : List ℕ} {B : List (ℕ × ℕ × ℕ)} {P : List (ℕ × ℕ)}

theorem mem_bases {V : Type} [Fintype V] {x : V → E} {t : Finset V} : t ∈ bases x ↔ IsBase x t := by
  classical
  simp [bases]

/-- The bases are the triples of the list. -/
theorem base_triple (h : HasPicture x B P) {t : Finset (Fin n)} (ht : IsBase x t) :
    ∃ i j k : Fin n, t = {i, j, k} ∧ ((i : ℕ), (j : ℕ), (k : ℕ)) ∈ B := by
  classical
  have hl : (t.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort, ht.card_eq]
  have hs := Finset.pairwise_sort t (· ≤ ·)
  have hd := Finset.sort_nodup t (· ≤ ·)
  have hm : ∀ a, a ∈ t.sort (· ≤ ·) ↔ a ∈ t := fun a => Finset.mem_sort _
  match e : t.sort (· ≤ ·), hl with
  | [i, j, k], _ =>
    rw [e] at hs hd hm
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_cons, not_or] at hs hd
    have ij : i < j := lt_of_le_of_ne (hs.1 j (Or.inl rfl)) hd.1.1
    have jk : j < k := lt_of_le_of_ne (hs.2.1 k rfl) hd.2.1
    have mi := (hm i).1 (by simp)
    have mj := (hm j).1 (by simp)
    have mk := (hm k).1 (by simp)
    refine ⟨i, j, k, ?_, (h.2.1 i j k ij jk).1 ⟨StarsApart.base_orth ht mi mj ij.ne, StarsApart.base_orth ht mi mk (ij.trans jk).ne, StarsApart.base_orth ht mj mk jk.ne⟩⟩
    ext a; rw [← hm a]; simp

/-- At most the listed extra pairs. -/
theorem extras_le (h : HasPicture x B P) (hB : ∀ t ∈ B, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n) (D : Set (Fin n)) : (extras x (bases x) D).ncard ≤ P.length := by
  classical
  have inj : Function.Injective (Sym2.map (Fin.val : Fin n → ℕ)) := Sym2.map.injective Fin.val_injective
  rw [← Set.ncard_image_of_injective _ inj]
  have sub : Sym2.map (Fin.val : Fin n → ℕ) '' extras x (bases x) D ⊆ ((P.map fun p => s(p.1, p.2)).toFinset : Finset (Sym2 ℕ)) := by
    rintro _ ⟨_, ⟨a, -, b, -, -, -, ab, o, no, rfl⟩, rfl⟩
    have key : ∀ a b : Fin n, a < b → ⟪x a, x b⟫_ℝ = 0 → (∀ t ∈ bases x, ¬(a ∈ t ∧ b ∈ t)) → ((a : ℕ), (b : ℕ)) ∈ P := by
      intro a b ab o no
      refine ((h.1 a b ab).1 o).resolve_left ?_
      rintro ⟨⟨i, j, k⟩, ht, ha, hb⟩
      obtain ⟨h1, h2, h3⟩ := hB _ ht
      simp only at h1 h2 h3 ha hb
      obtain ⟨o1, o2, o3⟩ := (h.2.1 ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, h3⟩ h1 h2).2 ht
      refine no {⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, h3⟩} (mem_bases.2 (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ⟨fun e => ?_, o1⟩, ⟨fun e => ?_, o2⟩, ⟨fun e => ?_, o3⟩, rfl⟩)) ⟨?_, ?_⟩
      · have := congrArg Fin.val e; simp only at this; omega
      · have := congrArg Fin.val e; simp only at this; omega
      · have := congrArg Fin.val e; simp only at this; omega
      · simpa [Fin.ext_iff] using ha
      · simpa [Fin.ext_iff] using hb
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    rcases lt_or_gt_of_ne ab with l | l
    · exact ⟨_, key a b l o no, rfl⟩
    · exact ⟨_, key b a l (StarsApart.sy o) fun t ht k => no t ht k.symm, by rw [Sym2.map_mk]; exact Sym2.eq_swap⟩
  refine (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact (List.toFinset_card_le _).trans (by rw [List.length_map])

theorem not_allZero {V : Type} [Fintype V] {x : V → E} {m : Fin 3 → V} (h : s000 ∉ typ x m) : ¬AllZero x (bases x) (m 0) (m 1) (m 2) := by
  rintro ⟨c, h1, h2, h3, h4, h5⟩
  refine h ⟨c, isColouring_of (Set.subset_univ _) h1 fun t ht _ => h5 t (mem_bases.2 ht), fun i => ?_⟩
  fin_cases i <;> simp [s000, str, h2, h3, h4]

/-! ### Every base and every extra pair is needed -/

/-- `O` has no right angle except possibly `p`, contains no mark, and meets every base except possibly `b`. -/
def looseMask (rows : List ℕ) (n : ℕ) (B : List (ℕ × ℕ × ℕ)) (m : List ℕ) (b : ℕ × ℕ × ℕ) (p : ℕ × ℕ) (O : ℕ) : Bool :=
  ((List.range n).all fun j => (List.range j).all fun i => !(O.testBit i && O.testBit j && bit rows i j) || (Nat.beq i p.1 && Nat.beq j p.2)) &&
    (m.all fun i => !O.testBit i) && B.all fun t => (Nat.beq t.1 b.1 && Nat.beq t.2.1 b.2.1 && Nat.beq t.2.2 b.2.2) || O.testBit t.1 || O.testBit t.2.1 || O.testBit t.2.2

theorem looseMask_sound (hx : IsTable rows x) (h : HasPicture x B P) {m : List ℕ} {b : ℕ × ℕ × ℕ} {p : ℕ × ℕ} {O : ℕ} (hO : looseMask rows n B m b p O = true) :
    ∃ c : Set (Fin n), (∀ i j : Fin n, i ∈ c → j ∈ c → i < j → ⟪x i, x j⟫_ℝ = 0 → ((i : ℕ), (j : ℕ)) = p) ∧ (∀ i : Fin n, (i : ℕ) ∈ m → i ∉ c) ∧
      ∀ t ∈ bases x, (∃ i j k : Fin n, t = {i, j, k} ∧ ((i : ℕ), (j : ℕ), (k : ℕ)) = b) ∨ ∃ a ∈ t, a ∈ c := by
  simp only [looseMask, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at hO
  obtain ⟨⟨h1, h2⟩, h3⟩ := hO
  refine ⟨{i | O.testBit i = true}, fun i j hi hj ij o => ?_, fun i hi => ?_, fun t ht => ?_⟩
  · have hi : O.testBit i = true := hi
    have hj : O.testBit j = true := hj
    rcases h1 j j.2 i ij with k | k
    · rw [hi, hj, (hx i j).1 o] at k; cases k
    · exact Prod.ext k.1 k.2
  · change ¬O.testBit i = true
    rw [h2 i hi]; exact Bool.false_ne_true
  · obtain ⟨i, j, k, rfl, hb⟩ := base_triple h (mem_bases.1 ht)
    rcases h3 _ hb with ((⟨⟨e1, e2⟩, e3⟩ | e) | e) | e
    · exact Or.inl ⟨i, j, k, rfl, Prod.ext e1 (Prod.ext e2 e3)⟩
    · exact Or.inr ⟨i, by simp, e⟩
    · exact Or.inr ⟨j, by simp, e⟩
    · exact Or.inr ⟨k, by simp, e⟩

/-- Tests for all bases and all extra pairs, with masks as witnesses. -/
def needOK (rows : List ℕ) (n : ℕ) (B : List (ℕ × ℕ × ℕ)) (P : List (ℕ × ℕ)) (m : List ℕ) (ws : List ℕ) : Bool :=
  (B.all fun b => ws.any fun O => looseMask rows n B m b (n, n) O) && P.all fun p => ws.any fun O => looseMask rows n B m (n, n, n) p O

/-- **Every base is needed**: without it the marks can all be 0.  **Every extra pair is needed**: some choice with the marks 0 meets every base and has only this
right angle. -/
theorem need_of (hx : IsTable rows x) (h : HasPicture x B P) {m : Fin 3 → Fin n} {ws : List ℕ} (hn : needOK rows n B P [(m 0 : ℕ), (m 1 : ℕ), (m 2 : ℕ)] ws = true) :
    (∀ t ∈ bases x, AllZero x ((bases x).erase t) (m 0) (m 1) (m 2)) ∧
    ∀ p ∈ P, ∃ c : Set (Fin n), (∀ i j : Fin n, i ∈ c → j ∈ c → i < j → ⟪x i, x j⟫_ℝ = 0 → ((i : ℕ), (j : ℕ)) = p) ∧ (∀ i, m i ∉ c) ∧
      ∀ t ∈ bases x, ∃ a ∈ t, a ∈ c := by
  simp only [needOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hn
  constructor
  · intro t ht
    obtain ⟨i, j, k, rfl, hb⟩ := base_triple h (mem_bases.1 ht)
    obtain ⟨O, -, hO⟩ := hn.1 _ hb
    obtain ⟨c, h1, h2, h3⟩ := looseMask_sound hx h hO
    refine ⟨c, fun a ha b hb n' o => ?_, h2 _ (by simp), h2 _ (by simp), h2 _ (by simp), fun s hs => ?_⟩
    · rcases lt_or_gt_of_ne n' with l | l
      · have := congrArg Prod.fst (h1 a b ha hb l o); have := a.2; simp only at *; omega
      · have := congrArg Prod.fst (h1 b a hb ha l (StarsApart.sy o)); have := b.2; simp only at *; omega
    · rw [Finset.mem_erase] at hs
      refine (h3 s hs.2).resolve_left ?_
      rintro ⟨i', j', k', rfl, e⟩
      simp only [Prod.mk.injEq, Fin.val_inj] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact hs.1 rfl
  · intro p hp
    obtain ⟨O, -, hO⟩ := hn.2 _ hp
    obtain ⟨c, h1, h2, h3⟩ := looseMask_sound hx h hO
    refine ⟨c, h1, fun i => h2 _ (by fin_cases i <;> simp), fun t ht => (h3 t ht).resolve_left ?_⟩
    rintro ⟨i, j, k, _, e⟩
    have := congrArg Prod.fst e; have := i.2; simp only at *; omega
end

end ThreeCentres
