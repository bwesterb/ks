import ThreeExtraEnds.Choice
import ThreeExtraEnds.RowA
import ThreeExtraEnds.RowB
import ThreeExtraEnds.RowC
import ThreeExtraEnds.RowD
import ThreeExtraEnds.RowT

/-!
# The rows for the graph `G`

`Cl G K`: a clique of three.  In each row the `K`s are disjoint cliques, `A ⊆ K` the allowed rays, `X` (and `Y`) further rays of which a
ray outside hits at most two; the number of allowed rays and of `X`: `rowA` 2,2,3 | 3; `rowB` 2,2,3,3 | 5; `rowT` 2,3,3,3 | 3;
`rowC` 2,2 | 5,5; `rowD` 2,3 | 4,5.
-/

open Classical
open SharedDegree TwoExtraEnds
open NoFourfold (NoSquare)

namespace ThreeExtraEnds
variable {V : Type} {G : SimpleGraph V}

/-- A clique of three. -/
def Cl (G : SimpleGraph V) (K : Finset V) : Prop := K.card = 3 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b

/-- No common ray. -/
def Dj (K L : Finset V) : Prop := ∀ v ∈ K, v ∉ L

theorem Dj.symm {K L : Finset V} (h : Dj K L) : Dj L K := fun v h1 h2 => h v h2 h1

/-- A ray of `K` hits at most two rays of `X`. -/
def Cap (G : SimpleGraph V) (K X : Finset V) : Prop := ∀ z ∈ K, (X.filter fun u => G.Adj z u).card ≤ 2

theorem Cap.mono {K X X' : Finset V} (h : Cap G K X) (hX : X' ⊆ X) : Cap G K X' := fun z hz =>
  (Finset.card_le_card (Finset.filter_subset_filter _ hX)).trans (h z hz)

/-- Four sets as a sequence. -/
def seq4 {α : Type*} (a b c d : α) (i : ℕ) : α := if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem fitA : Rows.Fit Rows.RowA.shape 3 (seq4 2 2 3 0) 3 0 := by constructor <;> decide
theorem fitB : Rows.Fit Rows.RowB.shape 4 (seq4 2 2 3 3) 5 0 := by constructor <;> decide
theorem fitT : Rows.Fit Rows.RowT.shape 4 (seq4 2 3 3 3) 3 0 := by constructor <;> decide
theorem fitC : Rows.Fit Rows.RowC.shape 2 (seq4 2 2 0 0) 5 5 := by constructor <;> decide
theorem fitD : Rows.Fit Rows.RowD.shape 2 (seq4 2 3 0 0) 4 5 := by constructor <;> decide

theorem lt2 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) : ∀ i < 2, P i := fun i hi => by interval_cases i <;> assumption
theorem lt3 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i < 3, P i := fun i hi => by interval_cases i <;> assumption
theorem lt4 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i < 4, P i := fun i hi => by interval_cases i <;> assumption

section
variable (hG : NoSquare G) {K₁ K₂ K₃ K₄ A₁ A₂ A₃ A₄ X Y : Finset V}
include hG

theorem singles4 (h1 : Cl G K₁) (h2 : Cl G K₂) (h3 : Cl G K₃) (h4 : Cl G K₄) (d12 : Dj K₁ K₂) (d13 : Dj K₁ K₃) (d14 : Dj K₁ K₄) (d23 : Dj K₂ K₃)
    (d24 : Dj K₂ K₄) (d34 : Dj K₃ K₄) (s1 : A₁ ⊆ K₁) (s2 : A₂ ⊆ K₂) (s3 : A₃ ⊆ K₃) (s4 : A₄ ⊆ K₄) :
    Singles G 4 (seq4 K₁ K₂ K₃ K₄) (seq4 A₁ A₂ A₃ A₄) where
  square := hG
  three := lt4 h1.1 h2.1 h3.1 h4.1
  clique := lt4 h1.2 h2.2 h3.2 h4.2
  disj := fun i hi j hj n => by
    interval_cases i <;> interval_cases j <;>
      first | exact absurd rfl n | exact d12 | exact d13 | exact d14 | exact d23 | exact d24 | exact d34 | exact d12.symm | exact d13.symm |
        exact d14.symm | exact d23.symm | exact d24.symm | exact d34.symm
  sub := lt4 s1 s2 s3 s4

theorem singles3 (h1 : Cl G K₁) (h2 : Cl G K₂) (h3 : Cl G K₃) (d12 : Dj K₁ K₂) (d13 : Dj K₁ K₃) (d23 : Dj K₂ K₃)
    (s1 : A₁ ⊆ K₁) (s2 : A₂ ⊆ K₂) (s3 : A₃ ⊆ K₃) : Singles G 3 (seq4 K₁ K₂ K₃ ∅) (seq4 A₁ A₂ A₃ ∅) where
  square := hG
  three := lt3 h1.1 h2.1 h3.1
  clique := lt3 h1.2 h2.2 h3.2
  disj := fun i hi j hj n => by
    interval_cases i <;> interval_cases j <;>
      first | exact absurd rfl n | exact d12 | exact d13 | exact d23 | exact d12.symm | exact d13.symm | exact d23.symm
  sub := lt3 s1 s2 s3

theorem singles2 (h1 : Cl G K₁) (h2 : Cl G K₂) (d12 : Dj K₁ K₂) (s1 : A₁ ⊆ K₁) (s2 : A₂ ⊆ K₂) :
    Singles G 2 (seq4 K₁ K₂ ∅ ∅) (seq4 A₁ A₂ ∅ ∅) where
  square := hG
  three := lt2 h1.1 h2.1
  clique := lt2 h1.2 h2.2
  disj := fun i hi j hj n => by
    interval_cases i <;> interval_cases j <;> first | exact absurd rfl n | exact d12 | exact d12.symm
  sub := lt2 s1 s2

theorem rowA (h1 : Cl G K₁) (h2 : Cl G K₂) (h3 : Cl G K₃) (d12 : Dj K₁ K₂) (d13 : Dj K₁ K₃) (d23 : Dj K₂ K₃)
    (s1 : A₁ ⊆ K₁) (s2 : A₂ ⊆ K₂) (s3 : A₃ ⊆ K₃) (c1 : 2 ≤ A₁.card) (c2 : 2 ≤ A₂.card) (c3 : 3 ≤ A₃.card) (cX : 3 ≤ X.card)
    (x1 : Dj K₁ X) (x2 : Dj K₂ X) (x3 : Dj K₃ X) (y1 : Cap G K₁ X) (y2 : Cap G K₂ X) (y3 : Cap G K₃ X) :
    ∃ c : Set V, Ind G c ∧ (∀ v ∈ c, v ∈ A₁ ∨ v ∈ A₂ ∨ v ∈ A₃ ∨ v ∈ X) ∧ (∃ v ∈ A₁, v ∈ c) ∧ (∃ v ∈ A₂, v ∈ c) ∧ (∃ v ∈ A₃, v ∈ c) ∧ ∃ v ∈ X, v ∈ c := by
  obtain ⟨c, k1, k2, k3, k4, -⟩ := (singles3 hG h1 h2 h3 d12 d13 d23 s1 s2 s3).row fitA (fun g => Rows.RowA.choice) (lt3 c1 c2 c3) (Y := ∅) cX
    (by simp) (by norm_num) (lt3 x1 x2 x3) (fun h => absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _))
    (by rintro z (⟨i, hi, hz⟩ | ⟨h, -⟩)
        · revert hz; exact lt3 (P := fun i => z ∈ seq4 K₁ K₂ K₃ ∅ i → _) (y1 z) (y2 z) (y3 z) i hi
        · exact absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _))
  refine ⟨c, k1, fun v hv => ?_, k3 0 (by norm_num), k3 1 (by norm_num), k3 2 (by norm_num), k4⟩
  rcases k2 v hv with ⟨i, hi, h⟩ | h | ⟨h, -⟩
  · revert h
    exact lt3 (P := fun i => v ∈ seq4 A₁ A₂ A₃ ∅ i → _) Or.inl (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h))) i hi
  · exact Or.inr (Or.inr (Or.inr h))
  · exact absurd h (lt_irrefl _)

theorem row4 {sh : Rows.Shape} {n1 n2 n3 n4 m : ℕ} (hf : Rows.Fit sh 4 (seq4 n1 n2 n3 n4) m 0) (hch : ∀ g, Rows.Gr sh g → Rows.Sol sh g) (hm : 0 < m)
    (h1 : Cl G K₁) (h2 : Cl G K₂) (h3 : Cl G K₃) (h4 : Cl G K₄) (d12 : Dj K₁ K₂) (d13 : Dj K₁ K₃) (d14 : Dj K₁ K₄) (d23 : Dj K₂ K₃)
    (d24 : Dj K₂ K₄) (d34 : Dj K₃ K₄) (s1 : A₁ ⊆ K₁) (s2 : A₂ ⊆ K₂) (s3 : A₃ ⊆ K₃) (s4 : A₄ ⊆ K₄)
    (c1 : n1 ≤ A₁.card) (c2 : n2 ≤ A₂.card) (c3 : n3 ≤ A₃.card) (c4 : n4 ≤ A₄.card) (cX : m ≤ X.card)
    (x1 : Dj K₁ X) (x2 : Dj K₂ X) (x3 : Dj K₃ X) (x4 : Dj K₄ X) (y1 : Cap G K₁ X) (y2 : Cap G K₂ X) (y3 : Cap G K₃ X) (y4 : Cap G K₄ X) :
    ∃ c : Set V, Ind G c ∧ (∀ v ∈ c, v ∈ A₁ ∨ v ∈ A₂ ∨ v ∈ A₃ ∨ v ∈ A₄ ∨ v ∈ X) ∧ (∃ v ∈ A₁, v ∈ c) ∧ (∃ v ∈ A₂, v ∈ c) ∧ (∃ v ∈ A₃, v ∈ c) ∧
      (∃ v ∈ A₄, v ∈ c) ∧ ∃ v ∈ X, v ∈ c := by
  obtain ⟨c, k1, k2, k3, k4, -⟩ := (singles4 hG h1 h2 h3 h4 d12 d13 d14 d23 d24 d34 s1 s2 s3 s4).row hf hch (lt4 c1 c2 c3 c4) (Y := ∅) cX
    (by simp) hm (lt4 x1 x2 x3 x4) (fun h => absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _))
    (by rintro z (⟨i, hi, hz⟩ | ⟨h, -⟩)
        · revert hz; exact lt4 (P := fun i => z ∈ seq4 K₁ K₂ K₃ K₄ i → _) (y1 z) (y2 z) (y3 z) (y4 z) i hi
        · exact absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _))
  refine ⟨c, k1, fun v hv => ?_, k3 0 (by norm_num), k3 1 (by norm_num), k3 2 (by norm_num), k3 3 (by norm_num), k4⟩
  rcases k2 v hv with ⟨i, hi, h⟩ | h | ⟨h, -⟩
  · revert h
    exact lt4 (P := fun i => v ∈ seq4 A₁ A₂ A₃ A₄ i → _) Or.inl (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))
      (fun h => Or.inr (Or.inr (Or.inr (Or.inl h)))) i hi
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact absurd h (lt_irrefl _)

theorem row2 {sh : Rows.Shape} {n1 n2 m m' : ℕ} (hf : Rows.Fit sh 2 (seq4 n1 n2 0 0) m m') (hch : ∀ g, Rows.Gr sh g → Rows.Sol sh g) (hm : 0 < m)
    (hm' : 0 < m') (h1 : Cl G K₁) (h2 : Cl G K₂) (d12 : Dj K₁ K₂) (s1 : A₁ ⊆ K₁) (s2 : A₂ ⊆ K₂) (c1 : n1 ≤ A₁.card) (c2 : n2 ≤ A₂.card)
    (cX : m ≤ X.card) (cY : m' ≤ Y.card) (x1 : Dj K₁ X) (x2 : Dj K₂ X) (z1 : Dj K₁ Y) (z2 : Dj K₂ Y) (xy : Dj X Y)
    (y1 : Cap G K₁ X) (y2 : Cap G K₂ X) (y3 : Cap G Y X) (w1 : Cap G K₁ Y) (w2 : Cap G K₂ Y) (w3 : Cap G X Y) :
    ∃ c : Set V, Ind G c ∧ (∀ v ∈ c, v ∈ A₁ ∨ v ∈ A₂ ∨ v ∈ X ∨ v ∈ Y) ∧ (∃ v ∈ A₁, v ∈ c) ∧ (∃ v ∈ A₂, v ∈ c) ∧ (∃ v ∈ X, v ∈ c) ∧ ∃ v ∈ Y, v ∈ c := by
  obtain ⟨c, k1, k2, k3, k4, k5⟩ := (singles2 hG h1 h2 d12 s1 s2).row hf hch (lt2 c1 c2) cX cY hm (lt2 x1 x2) (fun _ => lt2 z1 z2) (fun _ => xy)
    (by rintro z (⟨i, hi, hz⟩ | ⟨-, h⟩)
        · revert hz; exact lt2 (P := fun i => z ∈ seq4 K₁ K₂ ∅ ∅ i → _) (y1 z) (y2 z) i hi
        · exact y3 z h)
    (fun _ => by
        rintro z (⟨i, hi, hz⟩ | h)
        · revert hz; exact lt2 (P := fun i => z ∈ seq4 K₁ K₂ ∅ ∅ i → _) (w1 z) (w2 z) i hi
        · exact w3 z h)
  refine ⟨c, k1, fun v hv => ?_, k3 0 (by norm_num), k3 1 (by norm_num), k4, k5 hm'⟩
  rcases k2 v hv with ⟨i, hi, h⟩ | h | ⟨-, h⟩
  · revert h
    exact lt2 (P := fun i => v ∈ seq4 A₁ A₂ ∅ ∅ i → _) Or.inl (fun h => Or.inr (Or.inl h)) i hi
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

end

end ThreeExtraEnds
