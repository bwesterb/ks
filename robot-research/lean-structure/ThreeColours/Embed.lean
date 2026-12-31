import ThreeColours.Bits

/-! A checker: a graph has no copy inside another graph. -/

namespace ThreeColours

/-- The images `L` of `i-1, …, 0` are joined to `v` where they have to be. -/
def fits (h g : List ℕ) (i v : ℕ) (L : List ℕ) : Bool := (List.range i).all fun j => !adjb h i j || adjb g v (L.getD (i - 1 - j) 0)

/-- No embedding continues the images `L` of `i-1, …, 0`. -/
def noEmb (h g : List ℕ) (n : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | f + 1, i, L => (List.range n).all fun v => L.contains v || !fits h g i v L || noEmb h g n f (i + 1) (v :: L)

theorem noEmb_sound {h g : List ℕ} {n N : ℕ} {φ : ℕ → ℕ} (h1 : ∀ i < N, φ i < n) (h2 : ∀ i < N, ∀ j < N, i ≠ j → φ i ≠ φ j) (h3 : ∀ i < N, ∀ j < N, i ≠ j → adjb h i j = true → adjb g (φ i) (φ j) = true) :
    ∀ f i L, i + f = N → L.length = i → (∀ j < i, L.getD (i - 1 - j) 0 = φ j) → (∀ v ∈ L, ∃ j < i, v = φ j) → noEmb h g n f i L = false := by
  intro f
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    intro i L hi hl hL hm
    have hiN : i < N := by omega
    rw [noEmb, List.all_eq_false]
    refine ⟨φ i, List.mem_range.2 (h1 i hiN), ?_⟩
    have a : L.contains (φ i) = false := by
      rw [← Bool.not_eq_true, List.contains_iff_mem]
      intro hc
      obtain ⟨j, hj, e⟩ := hm _ hc
      exact h2 i hiN j (by omega) (by omega) e
    have b : fits h g i (φ i) L = true := by
      simp only [fits, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
      intro j hj
      rw [hL j hj]
      by_cases e : adjb h i j = true
      · exact .inr (h3 i hiN j (by omega) (by omega) e)
      · exact .inl (by simpa using e)
    rw [a, b, ih (i + 1) (φ i :: L) (by omega) (by simp [hl]) (fun j hj => ?_) (fun v hv => ?_)]
    · simp
    · by_cases e : j = i
      · subst e; simp
      · rw [show i + 1 - 1 - j = (i - 1 - j) + 1 by omega, List.getD_cons_succ]
        exact hL j (by omega)
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨i, by omega, rfl⟩
      · obtain ⟨j, hj, e⟩ := hm v hv
        exact ⟨j, by omega, e⟩

theorem no_embedding {h g : List ℕ} {n N : ℕ} [NeZero N] (hn : noEmb h g n N 0 [] = true) (f : Fin N → Fin n) (hf : Function.Injective f) (ha : ∀ i j, (maskGraph N h).Adj i j → (maskGraph n g).Adj (f i) (f j)) : False := by
  have := noEmb_sound (h := h) (g := g) (n := n) (N := N) (φ := fun i => if hi : i < N then f ⟨i, hi⟩ else 0) (fun i hi => by simp [hi]) (fun i hi j hj hij => by
      simp only [hi, hj, dite_true]
      exact fun e => hij (Fin.ext_iff.1 (hf (Fin.ext e)))) (fun i hi j hj hij h => by
      simp only [hi, hj, dite_true]
      exact (ha _ _ (mkAdj hi hj hij h)).2) N 0 [] (by omega) rfl (by simp) (by simp)
  rw [hn] at this; exact Bool.noConfusion this

end ThreeColours
