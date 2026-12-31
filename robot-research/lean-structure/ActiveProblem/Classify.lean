import ActiveProblem.FormOf
import ActiveProblem.Shapes

/-!
# The nine bases of a system have one of the listed shapes

`names_five`, `names_four`: with five (four) ordinary rays there are a shape of the lists `connectedFive ++ splitFive` (`connectedFour ++ splitFour`) and names
`Fin 22` (`Fin 23`) for the rays of the nine bases that make the nine bases the triples of this shape.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate HeightSupports

set_option linter.unusedSectionVars false

namespace ActiveProblem

variable {V : Type} [Fintype V] {x : V → E} {o : V}

local notation "𝔾" => orthGraph x

lemma mem_ordinary {v : V} : v ∈ ordinary x o ↔ mulAway 𝔾 o v = 2 := by unfold ordinary; simp

/-! ### The tables -/

/-- The table is a list of triples with the graph number `g`. -/
def tableOK {m : ℕ} (T : Fin 9 → Fin 3 → Fin m) (g : ℕ) : Bool :=
  decide ((∀ i, (Finset.univ.image (T i)).card = 3) ∧ (∀ a, ∃ i, a ∈ Finset.univ.image (T i)) ∧
    (∀ a, (Finset.univ.filter fun i => a ∈ Finset.univ.image (T i)).card ≤ 2) ∧
    (∀ i j, i ≠ j → (Finset.univ.image (T i) ∩ Finset.univ.image (T j)).card ≤ 1) ∧
    ∀ i j, i ≠ j → ((∃ a, a ∈ Finset.univ.image (T i) ∧ a ∈ Finset.univ.image (T j)) ↔ adj g i j = true))

lemma table_spec {m : ℕ} {T : Fin 9 → Fin 3 → Fin m} {g : ℕ} (h : tableOK T g = true) :
    (∀ i, (Finset.univ.image (T i)).card = 3) ∧ (∀ a, ∃ i, a ∈ Finset.univ.image (T i)) ∧
    (∀ a, (Finset.univ.filter fun i => a ∈ Finset.univ.image (T i)).card ≤ 2) ∧
    (∀ i j, i ≠ j → (Finset.univ.image (T i) ∩ Finset.univ.image (T j)).card ≤ 1) ∧
    ∀ i j, i ≠ j → ((∃ a, a ∈ Finset.univ.image (T i) ∧ a ∈ Finset.univ.image (T j)) ↔ adj g i j = true) := by
  unfold tableOK at h
  have := of_decide_eq_true h
  convert this

set_option maxRecDepth 100000 in
theorem tables_five : ∀ g ∈ gr 5, ∃ T ∈ connectedFive ++ splitFive, tableOK T g = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tables_four : ∀ g ∈ gr 4, ∃ T ∈ connectedFour ++ splitFour, tableOK T g = true := by decide +kernel

/-! ### The graph of common rays -/

section
variable (S : Setting x o) (β : Fin 9 ≃ {t // t ∈ away (orthGraph x) o})
include S

/-- "Two of the nine bases have a common ray." -/
def sharing (β : Fin 9 ≃ {t // t ∈ away (orthGraph x) o}) : SimpleGraph (Fin 9) where
  Adj i j := i ≠ j ∧ ∃ v, v ∈ (β i).1 ∧ v ∈ (β j).1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h => h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit S in
lemma beta_base (i : Fin 9) : (β i).1 ∈ bases 𝔾 := (mem_away.1 (β i).2).1

omit S in
lemma beta_mul (v : V) : (Finset.univ.filter fun i => v ∈ (β i).1).card = mulAway 𝔾 o v := by
  unfold mulAway
  refine Finset.card_bij (fun i _ => (β i).1) (fun i hi => Finset.mem_filter.2 ⟨(β i).2, (Finset.mem_filter.1 hi).2⟩)
    (fun i _ j _ e => β.injective (Subtype.ext e)) fun t ht => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
  exact ⟨β.symm ⟨t, h1⟩, by simpa using h2, by simp⟩

lemma beta_two (v : V) : (Finset.univ.filter fun i => v ∈ (β i).1).card ≤ 2 := by
  by_cases h : v = o
  · subst h
    rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ => (mem_away.1 (β i).2).2)]; omega
  · rw [beta_mul]
    have := @mulAway_le V _ 𝔾 o v
    rcases S.low v h with h | h <;> omega

lemma no_three {v : V} {i j k : Fin 9} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (hi : v ∈ (β i).1) (hj : v ∈ (β j).1) : v ∉ (β k).1 := fun hk => by
  have := beta_two S β v
  have s : ({i, j, k} : Finset (Fin 9)) ⊆ Finset.univ.filter fun i => v ∈ (β i).1 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> simpa
  have := Finset.card_le_card s
  rw [Finset.card_eq_three.2 ⟨i, j, k, ij, ik, jk, rfl⟩] at this
  omega

lemma beta_line {i j : Fin 9} (n : i ≠ j) {a b : V} (h1 : a ∈ (β i).1) (h2 : a ∈ (β j).1) (h3 : b ∈ (β i).1) (h4 : b ∈ (β j).1) : a = b := by
  by_contra hab
  exact n (β.injective (Subtype.ext (base_eq (noSquare S.ks) (beta_base β i) (beta_base β j) hab h1 h3 h2 h4)))

omit S in
lemma beta_adj {i : Fin 9} {a b : V} (n : a ≠ b) (h1 : a ∈ (β i).1) (h2 : b ∈ (β i).1) : (𝔾).Adj a b := (mem_bases.1 (beta_base β i)).1 a h1 b h2 n

/-- **"Subcubic of girth at least five."** -/
theorem thin : Thin (sharing β) where
  degree i K hK := by
    have h : ∀ j ∈ K, ∃ v, v ∈ (β i).1 ∧ v ∈ (β j).1 := fun j hj => (hK j hj).2
    have : Nonempty V := ⟨o⟩
    choose! f f1 f2 using h
    rw [← (mem_bases.1 (beta_base β i)).2]
    refine Finset.card_le_card_of_injOn f f1 fun j hj k hk e => ?_
    by_contra n
    exact no_three S β (hK j hj).1 (hK k hk).1 n (f1 j hj) (f2 j hj) (by rw [e]; exact f2 k hk)
  triangle i j k := by
    rintro ⟨n1, u, u1, u2⟩ ⟨n2, v, v1, v2⟩ ⟨n3, w, w1, w2⟩
    have uv : u ≠ v := by rintro rfl; exact no_three S β n1 n3.symm n2 u1 u2 v2
    have vw : v ≠ w := by rintro rfl; exact no_three S β n1 n3.symm n2 w2 v1 v2
    have uw : u ≠ w := by rintro rfl; exact no_three S β n1 n3.symm n2 u1 u2 w1
    have t := triangle (beta_adj β uv u2 v1) (beta_adj β uw u1 w2) (beta_adj β vw v2 w1)
    have e := base_eq (noSquare S.ks) t (beta_base β j) uv (by simp) (by simp) u2 v1
    exact no_three S β n3 n2.symm n1 w1 w2 (by rw [← e]; simp)
  square i j k l := by
    rintro ik jl ⟨n1, u, u1, u2⟩ ⟨n2, v, v1, v2⟩ ⟨n3, w, w1, w2⟩ ⟨n4, z, z1, z2⟩
    have uv : u ≠ v := by rintro rfl; exact no_three S β n1 ik n2 u1 u2 v2
    have vw : v ≠ w := by rintro rfl; exact no_three S β n2 jl n3 v1 v2 w2
    have wz : w ≠ z := by rintro rfl; exact no_three S β n3 ik.symm n4 w1 w2 z2
    have zu : z ≠ u := by rintro rfl; exact no_three S β n4 jl.symm n1 z1 z2 u2
    have uw : u ≠ w := by rintro rfl; exact no_three S β n1 ik n2 u1 u2 w1
    have vz : v ≠ z := by rintro rfl; exact no_three S β n2 jl n3 v1 v2 z1
    exact noSquare S.ks u v w z uw vz (beta_adj β uv u2 v1) (beta_adj β vw v2 w1) (beta_adj β wz w2 z1) (beta_adj β zu z2 u1)

/-- The ordinary rays are the edges. -/
lemma edges_card : (sharing β).edgeFinset.card = (ordinary x o).card := by
  symm
  have ex : ∀ v ∈ ordinary x o, ∃ e : Sym2 (Fin 9), e ∈ (sharing β).edgeSet ∧ ∀ i ∈ e, v ∈ (β i).1 := by
    intro v hv
    obtain ⟨i, j, n, e⟩ := Finset.card_eq_two.1 ((beta_mul β v).trans (mem_ordinary.1 hv))
    have h1 : v ∈ (β i).1 := (Finset.mem_filter.1 (by rw [e]; simp : i ∈ Finset.univ.filter fun i => v ∈ (β i).1)).2
    have h2 : v ∈ (β j).1 := (Finset.mem_filter.1 (by rw [e]; simp : j ∈ Finset.univ.filter fun i => v ∈ (β i).1)).2
    refine ⟨s(i, j), ⟨n, v, h1, h2⟩, fun k hk => ?_⟩
    rcases Sym2.mem_iff.1 hk with rfl | rfl <;> assumption
  choose! f f1 f2 using ex
  refine Finset.card_bij (fun v _ => f v) (fun v hv => SimpleGraph.mem_edgeFinset.2 (f1 v hv)) (fun u hu v hv e => ?_) fun e he => ?_
  · have a := f1 u hu
    have b := f2 u hu
    have c := f2 v hv
    rw [← e] at c
    revert a b c
    generalize f u = q
    induction q using Sym2.ind with
    | _ i j => exact fun a b c => beta_line S β a.1 (b i (by simp)) (b j (by simp)) (c i (by simp)) (c j (by simp))
  · have he := SimpleGraph.mem_edgeFinset.1 he
    induction e using Sym2.ind with
    | _ i j =>
      obtain ⟨n, v, h1, h2⟩ := he
      have hv : v ∈ ordinary x o := by
        rw [mem_ordinary, ← beta_mul β]
        refine le_antisymm (beta_two S β v) ?_
        rw [← Finset.card_pair n]
        exact Finset.card_le_card fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> simpa
      refine ⟨v, hv, ?_⟩
      have a := f1 v hv
      have b := f2 v hv
      revert a b
      generalize f v = q
      induction q using Sym2.ind with
      | _ k l =>
        intro a b
        have hk := b k (by simp)
        have hl := b l (by simp)
        have a1 : k ≠ l := a.1
        have c1 : k = i ∨ k = j := by
          by_contra c; push Not at c; exact no_three S β n c.1.symm c.2.symm h1 h2 hk
        have c2 : l = i ∨ l = j := by
          by_contra c; push Not at c; exact no_three S β n c.1.symm c.2.symm h1 h2 hl
        rw [Sym2.eq_iff]
        rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> simp_all

end

set_option maxHeartbeats 1000000 in
/-- **Names for the rays**, from any complete list of tables. -/
theorem exists_names (S : Setting x o) {n m : ℕ} (hn : n ≤ 5) (ho : (ordinary x o).card = n) {l : List (Fin 9 → Fin 3 → Fin m)}
    (hl : ∀ g ∈ gr n, ∃ T ∈ l, tableOK T g = true) : ∃ T ∈ l, ∃ ι : Fin m → V, Names x o (triples T) ι := by
  obtain ⟨β⟩ : Nonempty (Fin 9 ≃ {t // t ∈ away 𝔾 o}) := ⟨(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact Names.away_card S)).symm⟩
  obtain ⟨g, hg, σ, hσ⟩ := shapes_complete (thin S β) n hn (sharing β).edgeFinset (fun e he => SimpleGraph.mem_edgeFinset.1 he) (by rw [edges_card S, ho])
  obtain ⟨T, hT, ok⟩ := hl g hg
  refine ⟨T, hT, ?_⟩
  obtain ⟨t1, t2, t3, t4, t5⟩ := table_spec ok
  let W := {v : V // 1 ≤ mulAway 𝔾 o v}
  let γ : Fin 9 → Finset W := fun i => Finset.univ.filter fun v => v.1 ∈ (β (σ.symm i)).1
  have memγ : ∀ i (v : W), v ∈ γ i ↔ v.1 ∈ (β (σ.symm i)).1 := fun i v => by simp [γ]
  have pos : ∀ i v, v ∈ (β i).1 → 1 ≤ mulAway 𝔾 o v := fun i v h => by
    rw [← beta_mul β]; exact Finset.card_pos.2 ⟨i, by simpa using h⟩
  have L1 : Linear fun i => Finset.univ.image (T i) := by
    refine ⟨fun i => by convert t1 i, fun a => ?_, fun a => ?_, fun i j n a b h1 h2 h3 h4 => ?_⟩
    · obtain ⟨i, hi⟩ := t2 a; exact ⟨i, by convert hi⟩
    · convert t3 a
    · refine Finset.card_le_one.1 (t4 i j n) a (Finset.mem_inter.2 ⟨?_, ?_⟩) b (Finset.mem_inter.2 ⟨?_, ?_⟩)
      exacts [by convert h1, by convert h2, by convert h3, by convert h4]
  have L2 : Linear γ := by
    refine ⟨fun i => ?_, fun v => ?_, fun v => ?_, fun i j n a b h1 h2 h3 h4 => ?_⟩
    · rw [← (mem_bases.1 (beta_base β (σ.symm i))).2]
      exact Finset.card_bij (fun v _ => v.1) (fun v h => (memγ i v).1 h) (fun _ _ _ _ => Subtype.ext) fun v h => ⟨⟨v, pos _ _ h⟩, (memγ i _).2 h, rfl⟩
    · obtain ⟨i, hi⟩ := Finset.card_pos.1 (by rw [beta_mul β]; exact v.2 : 0 < (Finset.univ.filter fun i => v.1 ∈ (β i).1).card)
      exact ⟨σ i, (memγ _ _).2 (by simpa using hi)⟩
    · refine le_trans (le_of_eq ?_) (beta_two S β v.1)
      refine Finset.card_bij (fun i _ => σ.symm i) (fun i h => ?_) (fun _ _ _ _ e => σ.symm.injective e) fun i h => ⟨σ i, ?_, by simp⟩
      · simpa [memγ] using h
      · simpa [memγ] using h
    · exact Subtype.ext (beta_line S β (σ.symm.injective.ne n) ((memγ _ _).1 h1) ((memγ _ _).1 h2) ((memγ _ _).1 h3) ((memγ _ _).1 h4))
  obtain ⟨f, hf⟩ := lists_iso L1 L2 (fun i j n => by
    have a := t5 i j n
    have b := hσ (σ.symm i) (σ.symm j)
    rw [σ.apply_symm_apply, σ.apply_symm_apply, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at b
    have c : (∃ v, v ∈ γ i ∧ v ∈ γ j) ↔ (sharing β).Adj (σ.symm i) (σ.symm j) := by
      constructor
      · rintro ⟨v, h1, h2⟩; exact ⟨σ.symm.injective.ne n, v.1, (memγ _ _).1 h1, (memγ _ _).1 h2⟩
      · rintro ⟨-, v, h1, h2⟩; exact ⟨⟨v, pos _ _ h1⟩, (memγ _ _).2 h1, (memγ _ _).2 h2⟩
    rw [c, b, ← a])
  have im : ∀ i, (Finset.univ.image (T i)).image (fun a => (f a).1) = (β (σ.symm i)).1 := fun i => by
    ext v
    constructor
    · intro h
      obtain ⟨a, h1, rfl⟩ := Finset.mem_image.1 h
      exact (memγ _ _).1 ((hf a i).1 h1)
    · intro h
      exact Finset.mem_image.2 ⟨f.symm ⟨v, pos _ _ h⟩, (hf _ i).2 (by rw [f.apply_symm_apply]; exact (memγ _ _).2 h), by simp⟩
  refine ⟨fun a => (f a).1, fun a b e => f.injective (Subtype.ext e), fun t => ⟨fun h => ?_, ?_⟩, fun a => ?_⟩
  · refine ⟨Finset.univ.image (T (σ (β.symm ⟨t, h⟩))), Finset.mem_image.2 ⟨_, Finset.mem_univ _, by congr!⟩, ?_⟩
    rw [im]; simp
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    have := im i
    convert (β (σ.symm i)).2 using 1
  · obtain ⟨i, hi⟩ := L1.cover a
    exact ⟨_, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, by convert hi⟩

theorem names_five (S : Setting x o) (h : (ordinary x o).card = 5) : ∃ T ∈ connectedFive ++ splitFive, ∃ ι : Fin 22 → V, Names x o (triples T) ι :=
  exists_names S le_rfl h tables_five

theorem names_four (S : Setting x o) (h : (ordinary x o).card = 4) : ∃ T ∈ connectedFour ++ splitFour, ∃ ι : Fin 23 → V, Names x o (triples T) ι :=
  exists_names S (by norm_num) h tables_four

end ActiveProblem
