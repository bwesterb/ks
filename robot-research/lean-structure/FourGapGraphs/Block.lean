import FourGapGraphs.Mat
import ThreePartnerPaths.Main

/-! # Small bipartite graphs of girth six in which every vertex has two neighbours (math-model 107h, section 1) -/

open scoped Classical
open SimpleGraph Finset

namespace FourGapGraphs

open OddCycleMoves (Girth)

variable {W : Type} {K : SimpleGraph W}

/-- `K` induces on `B` a cycle of length `m`: no chord. -/
def Cyc (K : SimpleGraph W) (B : Finset W) (m : ℕ) [NeZero m] : Prop := ∃ g : Fin m → W, Function.Injective g ∧ (∀ v, v ∈ B ↔ ∃ k, g k = v) ∧ ∀ a b, K.Adj (g a) (g b) ↔ b = a + 1 ∨ a = b + 1

/-- `K` induces on `B` three paths `p, a i, b i, p'` of length three between `p` and `p'`: a six-cycle and two linked further vertices joined to opposite vertices of it. -/
def Theta (K : SimpleGraph W) (B : Finset W) : Prop := ∃ (p p' : W) (a b : Fin 3 → W), (∀ v, v ∈ B ↔ v = p ∨ v = p' ∨ (∃ i, v = a i) ∨ ∃ i, v = b i) ∧ Function.Injective a ∧ Function.Injective b ∧
  p ≠ p' ∧ (∀ i j, a i ≠ b j) ∧ (∀ i, p ≠ a i ∧ p ≠ b i ∧ p' ≠ a i ∧ p' ≠ b i) ∧
  (∀ i, K.Adj p (a i) ∧ K.Adj (b i) p') ∧ (∀ i j, K.Adj (a i) (b j) ↔ i = j) ∧ ¬K.Adj p p' ∧ ∀ i j, ¬K.Adj p (b i) ∧ ¬K.Adj (a i) p' ∧ ¬K.Adj (a i) (a j) ∧ ¬K.Adj (b i) (b j)

/-- A class in which every member has two neighbours in the other, without a four-cycle. -/
theorem pairs_le (g : Girth K) {X Y : Finset W} (d : ∀ y ∈ Y, ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ K.Adj y a ∧ K.Adj y b) : #Y ≤ (#X).choose 2 := by
  by_cases ne : Y = ∅
  · simp [ne]
  haveI nW : Nonempty W := ⟨(nonempty_iff_ne_empty.2 ne).choose⟩
  choose! a ha b hb ab h1 h2 using d
  rw [← card_powersetCard]
  refine card_le_card_of_injOn (fun y => {a y, b y}) (fun y hy => mem_coe.2 (mem_powersetCard.2 ⟨fun z hz => ?_, card_pair (ab y hy)⟩)) fun y hy z hz e => ?_
  · simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl; exacts [ha y hy, hb y hy]
  · by_contra n
    have hy : y ∈ Y := hy
    have hz : z ∈ Y := hz
    have e : ({a y, b y} : Finset W) = {a z, b z} := e
    have z' : ∀ v ∈ ({a z, b z} : Finset W), K.Adj z v := fun v hv => by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl; exacts [h1 z hz, h2 z hz]
    exact g.sq y (a y) z (b y) n (ab y hy) (h1 y hy) (z' _ (by rw [← e]; simp)).symm (z' _ (by rw [← e]; simp)) (h2 y hy).symm

theorem small (p q : ℕ) (h1 : p ≤ 3) (h2 : q ≤ p.choose 2) (h3 : p ≤ q.choose 2) : p + q = 0 ∨ (p = 3 ∧ q = 3) := by
  have q3 : q ≤ 3 := h2.trans (by interval_cases p <;> decide)
  revert h2 h3
  interval_cases p <;> interval_cases q <;> decide

/-- **The blocks.**  Bipartite, no four-cycle, two neighbours everywhere: a six-cycle, or at least eight vertices; with eight an eight-cycle or three paths of length three. -/
theorem block (g : Girth K) {B : Finset W} (ne : B.Nonempty) {c : W → Bool} (bip : ∀ a ∈ B, ∀ b ∈ B, K.Adj a b → c a ≠ c b) (d : ∀ y ∈ B, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ K.Adj y a ∧ K.Adj y b) :
    (#B = 6 ∧ Cyc K B 6) ∨ (8 ≤ #B ∧ (#B = 8 → Cyc K B 8 ∨ Theta K B)) := by
  let X : Finset W := B.filter fun v => c v = true
  let Y : Finset W := B.filter fun v => c v = false
  have mX : ∀ v, v ∈ X ↔ v ∈ B ∧ c v = true := fun v => mem_filter
  have mY : ∀ v, v ∈ Y ↔ v ∈ B ∧ c v = false := fun v => mem_filter
  have dY : ∀ y ∈ Y, ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ K.Adj y a ∧ K.Adj y b := fun y hy => by
    obtain ⟨y1, y2⟩ := (mY y).1 hy
    obtain ⟨a, ha, b, hb, ab, h1, h2⟩ := d y y1
    have t := bip y y1 a ha h1; have t' := bip y y1 b hb h2
    rw [y2] at t t'
    exact ⟨a, (mX a).2 ⟨ha, by simpa using t.symm⟩, b, (mX b).2 ⟨hb, by simpa using t'.symm⟩, ab, h1, h2⟩
  have dX : ∀ y ∈ X, ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ K.Adj y a ∧ K.Adj y b := fun y hy => by
    obtain ⟨y1, y2⟩ := (mX y).1 hy
    obtain ⟨a, ha, b, hb, ab, h1, h2⟩ := d y y1
    have t := bip y y1 a ha h1; have t' := bip y y1 b hb h2
    rw [y2] at t t'
    exact ⟨a, (mY a).2 ⟨ha, by simpa using t.symm⟩, b, (mY b).2 ⟨hb, by simpa using t'.symm⟩, ab, h1, h2⟩
  have p1 := pairs_le g dY; have p2 := pairs_le g dX
  have tot : #B = #X + #Y := by
    rw [← card_filter_add_card_filter_not (s := B) (fun v => c v = true)]; congr 2; ext v; simp [Y]
  have pos := ne.card_pos
  have sizes : (#X = 3 ∧ #Y = 3) ∨ (4 ≤ #X ∧ 4 ≤ #Y) := by
    by_cases h : #X ≤ 3
    · rcases small _ _ h p1 p2 with k | k; exacts [by omega, Or.inl k]
    by_cases h' : #Y ≤ 3
    · rcases small _ _ h' p2 p1 with k | k; exacts [by omega, by omega]
    · exact Or.inr ⟨by omega, by omega⟩
  -- the two classes as lists
  have list : ∀ m, #X = m → #Y = m → ∃ (s t : Fin m → W), Function.Injective s ∧ Function.Injective t ∧ (∀ v, v ∈ X ↔ ∃ i, s i = v) ∧ (∀ v, v ∈ Y ↔ ∃ i, t i = v) ∧
      Mat m (fun i j => decide (K.Adj (s i) (t j))) := by
    intro m h1 h2
    let s := X.equivFinOfCardEq h1; let t := Y.equivFinOfCardEq h2
    have ss : ∀ v, v ∈ X ↔ ∃ i, ((s.symm i : X) : W) = v := fun v => ⟨fun h => ⟨s ⟨v, h⟩, by simp⟩, fun ⟨i, h⟩ => h ▸ (s.symm i).2⟩
    have tt : ∀ v, v ∈ Y ↔ ∃ i, ((t.symm i : Y) : W) = v := fun v => ⟨fun h => ⟨t ⟨v, h⟩, by simp⟩, fun ⟨i, h⟩ => h ▸ (t.symm i).2⟩
    have si : Function.Injective fun i => ((s.symm i : X) : W) := Subtype.val_injective.comp s.symm.injective
    have ti : Function.Injective fun i => ((t.symm i : Y) : W) := Subtype.val_injective.comp t.symm.injective
    refine ⟨fun i => (s.symm i : X), fun i => (t.symm i : Y), si, ti, ss, tt, fun i => ?_, fun j => ?_, fun i i' j j' n n' a1 a2 a3 a4 => ?_⟩
    · obtain ⟨a, ha, b, hb, ab, k1, k2⟩ := dX _ (s.symm i).2
      obtain ⟨j, rfl⟩ := (tt a).1 ha; obtain ⟨j', rfl⟩ := (tt b).1 hb
      exact ⟨j, j', fun q => ab (q ▸ rfl), by simpa using k1, by simpa using k2⟩
    · obtain ⟨a, ha, b, hb, ab, k1, k2⟩ := dY _ (t.symm j).2
      obtain ⟨i, rfl⟩ := (ss a).1 ha; obtain ⟨i', rfl⟩ := (ss b).1 hb
      exact ⟨i, i', fun q => ab (q ▸ rfl), by simpa using k1.symm, by simpa using k2.symm⟩
    · simp only [decide_eq_true_eq] at a1 a2 a3 a4
      exact g.sq _ _ _ _ (fun q => n (si q)) (fun q => n' (ti q)) a1 a3.symm a4 a2.symm
  have noX : ∀ a ∈ X, ∀ b ∈ X, ¬K.Adj a b := fun a ha b hb k => bip a ((mX a).1 ha).1 b ((mX b).1 hb).1 k (((mX a).1 ha).2.trans ((mX b).1 hb).2.symm)
  have noY : ∀ a ∈ Y, ∀ b ∈ Y, ¬K.Adj a b := fun a ha b hb k => bip a ((mY a).1 ha).1 b ((mY b).1 hb).1 k (((mY a).1 ha).2.trans ((mY b).1 hb).2.symm)
  have nXY : ∀ a ∈ X, ∀ b ∈ Y, a ≠ b := fun a ha b hb k => by have h1 := ((mX a).1 ha).2; have h2 := ((mY b).1 hb).2; rw [k, h2] at h1; exact absurd h1 (by decide)
  have mB : ∀ v, v ∈ B ↔ v ∈ X ∨ v ∈ Y := fun v => by rw [mX, mY]; cases c v <;> simp
  rcases sizes with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨by omega, ?_⟩
    obtain ⟨s, t, si, ti, ss, tt, G⟩ := list 3 h1 h2
    obtain ⟨σ, τ, h⟩ := three _ G
    have h : ∀ i j, K.Adj (s (σ i)) (t (τ j)) ↔ (j = i ∨ j = i + 1) := fun i j => by rw [← cyc_iff3, ← h i j, decide_eq_true_eq]
    have h' : ∀ i j, K.Adj (t (τ j)) (s (σ i)) ↔ (j = i ∨ j = i + 1) := fun i j => (K.adj_comm _ _).trans (h i j)
    have sX : ∀ i, s i ∈ X := fun i => (ss _).2 ⟨i, rfl⟩
    have tY : ∀ i, t i ∈ Y := fun i => (tt _).2 ⟨i, rfl⟩
    refine ⟨![s (σ 0), t (τ 1), s (σ 1), t (τ 2), s (σ 2), t (τ 0)], fun a b e => ?_, fun v => ?_, fun a b => ?_⟩
    · have q1 : ∀ {i j}, s (σ i) = s (σ j) → i = j := fun e => σ.injective (si e)
      have q2 : ∀ {i j}, t (τ i) = t (τ j) → i = j := fun e => τ.injective (ti e)
      have q3 : ∀ {i j}, s (σ i) = t (τ j) → False := fun e => nXY _ (sX _) _ (tY _) e
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd (q1 e) (by decide) | exact absurd (q2 e) (by decide) | exact (q3 e).elim | exact (q3 e.symm).elim
    · rw [mB, ss, tt]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · obtain ⟨j, rfl⟩ := σ.surjective i; fin_cases j; exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨4, rfl⟩]
        · obtain ⟨j, rfl⟩ := τ.surjective i; fin_cases j; exacts [⟨5, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩]
      · rintro ⟨k, rfl⟩; fin_cases k
        exacts [Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩]
    · fin_cases a <;> fin_cases b <;>
        first | exact (h _ _).trans (by decide) | exact (h' _ _).trans (by decide) | exact iff_of_false (noX _ (sX _) _ (sX _)) (by decide) | exact iff_of_false (noY _ (tY _) _ (tY _)) (by decide)
  · right
    refine ⟨by omega, fun e8 => ?_⟩
    obtain ⟨s, t, si, ti, ss, tt, G⟩ := list 4 (by omega) (by omega)
    have sX : ∀ i, s i ∈ X := fun i => (ss _).2 ⟨i, rfl⟩
    have tY : ∀ i, t i ∈ Y := fun i => (tt _).2 ⟨i, rfl⟩
    have q1 : ∀ {σ : Equiv.Perm (Fin 4)} {i j}, s (σ i) = s (σ j) → i = j := fun {σ _ _} e => σ.injective (si e)
    have q2 : ∀ {τ : Equiv.Perm (Fin 4)} {i j}, t (τ i) = t (τ j) → i = j := fun {τ _ _} e => τ.injective (ti e)
    rcases four _ G with ⟨σ, τ, h⟩ | ⟨σ, τ, h⟩
    · left
      have h : ∀ i j, K.Adj (s (σ i)) (t (τ j)) ↔ (j = i ∨ j = i + 1) := fun i j => by rw [← cyc_iff4, ← h i j, decide_eq_true_eq]
      have h' : ∀ i j, K.Adj (t (τ j)) (s (σ i)) ↔ (j = i ∨ j = i + 1) := fun i j => (K.adj_comm _ _).trans (h i j)
      refine ⟨![s (σ 0), t (τ 1), s (σ 1), t (τ 2), s (σ 2), t (τ 3), s (σ 3), t (τ 0)], fun a b e => ?_, fun v => ?_, fun a b => ?_⟩
      · have q3 : ∀ {i j}, s (σ i) = t (τ j) → False := fun e => nXY _ (sX _) _ (tY _) e
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd (q1 e) (by decide) | exact absurd (q2 e) (by decide) | exact (q3 e).elim | exact (q3 e.symm).elim
      · rw [mB, ss, tt]
        constructor
        · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
          · obtain ⟨j, rfl⟩ := σ.surjective i; fin_cases j; exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨4, rfl⟩, ⟨6, rfl⟩]
          · obtain ⟨j, rfl⟩ := τ.surjective i; fin_cases j; exacts [⟨7, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩, ⟨5, rfl⟩]
        · rintro ⟨k, rfl⟩; fin_cases k
          exacts [Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩]
      · fin_cases a <;> fin_cases b <;>
          first | exact (h _ _).trans (by decide) | exact (h' _ _).trans (by decide) | exact iff_of_false (noX _ (sX _) _ (sX _)) (by decide) | exact iff_of_false (noY _ (tY _) _ (tY _)) (by decide)
    · right
      have h : ∀ i j, K.Adj (s (σ i)) (t (τ j)) ↔ (if i = 0 then j ≠ 0 else j = 0 ∨ i = j) := fun i j => by rw [← theta_iff, ← h i j, decide_eq_true_eq]
      have q3 : ∀ {i j}, s (σ i) ≠ t (τ j) := fun e => nXY _ (sX _) _ (tY _) e
      refine ⟨s (σ 0), t (τ 0), fun i => t (τ i.succ), fun i => s (σ i.succ), fun v => ?_, fun i j e => Fin.succ_injective _ (q2 e), fun i j e => Fin.succ_injective _ (q1 e), q3, fun i j => q3.symm,
        fun i => ⟨q3, fun e => absurd (q1 e) (Fin.succ_ne_zero i).symm, fun e => absurd (q2 e) (Fin.succ_ne_zero i).symm, q3.symm⟩, fun i => ⟨(h _ _).2 (by rw [if_pos rfl]; exact Fin.succ_ne_zero i), (h _ _).2 (by rw [if_neg (Fin.succ_ne_zero i)]; exact Or.inl rfl)⟩,
        fun i j => ?_, fun k => ?_, fun i j => ⟨noX _ (sX _) _ (sX _), noY _ (tY _) _ (tY _), noY _ (tY _) _ (tY _), noX _ (sX _) _ (sX _)⟩⟩
      · rw [mB, ss, tt]
        constructor
        · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
          · obtain ⟨j, rfl⟩ := σ.surjective i
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
            exacts [Or.inl rfl, Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))]
          · obtain ⟨j, rfl⟩ := τ.surjective i
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
            exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))]
        · rintro (rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
          exacts [Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩]
      · rw [K.adj_comm, h, if_neg (Fin.succ_ne_zero j)]
        constructor
        · rintro (k | k); exacts [absurd k (Fin.succ_ne_zero i), (Fin.succ_injective _ k).symm]
        · rintro rfl; exact Or.inr rfl
      · have := (h 0 0).1 k; simp at this

end FourGapGraphs
