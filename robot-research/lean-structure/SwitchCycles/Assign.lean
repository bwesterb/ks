import SwitchCycles.Exact
import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Fintype.Perm

/-! Section 6: the minimum cost of a cover as the minimum cost of an assignment. -/

open Classical
set_option linter.unusedSectionVars false

namespace SwitchCycles

variable {N A : Type} [Fintype N] [Fintype A] {s t : A → N} {ℓ : A → ℤ} {c : N → ℕ}

/-- **An assignment of cost `r`**: `c g` copies `(g, 0), (g, 1), …` of every vertex `g`, a bijection `σ` of the copies to themselves, and for
every copy a nonempty walk from its vertex to the vertex of its image; `r` is the total cost of these walks.  (For given
`σ` the least cost is reached with shortest nonempty walks: this is the matrix of the text.) -/
def IsAssignment (s t : A → N) (ℓ : A → ℤ) (c : N → ℕ) (r : ℤ) : Prop :=
  ∃ (σ : Equiv.Perm (Σ g, Fin (c g))) (W : (Σ g, Fin (c g)) → List A),
    (∀ i, W i ≠ [] ∧ IsWalk s t i.1 (W i) (σ i).1) ∧ ∑ i, cost ℓ (W i) = r

theorem sum_count' (q : A → ℤ) (l : List A) : ∑ a, (l.count a : ℤ) * q a = (l.map q).sum := by
  have := sum_count q (id : A → A) l
  simpa using this

/-- Tracing the walks of an assignment: a cover of the same cost. -/
theorem cover_of_assignment {r : ℤ} (h : IsAssignment s t ℓ c r) : ∃ L, IsCover s t c L ∧ totalCost ℓ L = r := by
  obtain ⟨σ, W, hW, rfl⟩ := h
  let f : A → ℤ := fun a => ∑ i, ((W i).count a : ℤ)
  have fs : ∀ q : A → ℤ, ∑ a, f a * q a = ∑ i, ((W i).map q).sum := by
    intro q
    simp only [f, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => sum_count' q (W i)
  have hf : IsCirculation s t 0 f := by
    constructor
    · intro a; exact Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    · rw [conserved_iff]
      intro v
      rw [fs, Finset.sum_congr rfl fun i _ => walk_sum (fun w => if w = v then (1 : ℤ) else 0) (hW i).2, Finset.sum_sub_distrib,
        Equiv.sum_comp σ (fun i : Σ g, Fin (c g) => if i.1 = v then (1 : ℤ) else 0), sub_self]
  obtain ⟨L, h1, h2⟩ := decompose _ _ hf (Int.self_le_toNat _)
  have fL : ∀ q : A → ℤ, ∑ a, f a * q a = (L.map fun l => (l.map q).sum).sum := by
    intro q
    have := sum_visits q (id : A → A) L
    simp only [id] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h2 a]; simp [visits]
  refine ⟨L, ⟨h1, fun g => ?_⟩, ?_⟩
  · have e := sum_visits (fun g' => if g' = g then (1 : ℤ) else 0) s L
    rw [← fL fun a => if s a = g then (1 : ℤ) else 0, fs] at e
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    have k : ∑ i : (Σ g, Fin (c g)), (if i.1 = g then (1 : ℤ) else 0) = c g := by
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single g (fun g' _ n => by simp [n]) (by simp)]; simp
    have : (c g : ℤ) ≤ visits s L g := by
      rw [e, ← k]
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨h3, h4⟩ := hW i
      obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil h3
      rw [hl] at h4 ⊢
      rw [List.map_cons, List.sum_cons, h4.1]
      have : 0 ≤ (l.map fun a => if s a = g then (1 : ℤ) else 0).sum := List.sum_nonneg fun z hz => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz; split_ifs <;> norm_num
      linarith
    exact_mod_cast this
  · unfold totalCost cost
    rw [← fL ℓ, fs]

/-- An assignment on an index set `O` with vertices `g i`, of cost at most `r`. -/
def Asg (s t : A → N) (ℓ : A → ℤ) (O : Type) [Fintype O] (g : O → N) (r : ℤ) : Prop :=
  ∃ (σ : Equiv.Perm O) (W : O → List A), (∀ i, W i ≠ [] ∧ IsWalk s t (g i) (W i) (g (σ i))) ∧ ∑ i, cost ℓ (W i) ≤ r

theorem Asg.equiv {O O' : Type} [Fintype O] [Fintype O'] {g : O → N} {r : ℤ} (h : Asg s t ℓ O g r) (e : O' ≃ O) :
    Asg s t ℓ O' (g ∘ e) r := by
  obtain ⟨σ, W, h1, h2⟩ := h
  refine ⟨(e.trans σ).trans e.symm, W ∘ e, fun i => ?_, ?_⟩
  · simpa using h1 (e i)
  · rw [← Equiv.sum_comp e] at h2; exact h2

/-- One index can be left out: its walk is appended to that of its predecessor. -/
theorem Asg.remove (hℓ : ∀ a, 0 ≤ ℓ a) {O : Type} [Fintype O] {g : Option O → N} {r : ℤ} (h : Asg s t ℓ (Option O) g r) :
    Asg s t ℓ O (g ∘ some) r := by
  obtain ⟨σ, W, h1, h2⟩ := h
  have cn : ∀ l, 0 ≤ cost ℓ l := fun l => List.sum_nonneg fun z hz => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz; exact hℓ b
  refine ⟨Equiv.removeNone σ, fun i => if σ (some i) = none then W (some i) ++ W none else W (some i), fun i => ?_, ?_⟩
  · dsimp only
    split_ifs with c
    · refine ⟨by simp [(h1 (some i)).1], walk_append.2 ⟨g none, ?_, ?_⟩⟩
      · have := (h1 (some i)).2; rwa [c] at this
      · rw [Function.comp, Equiv.removeNone_none σ c]; exact (h1 none).2
    · refine ⟨(h1 (some i)).1, ?_⟩
      change IsWalk s t _ _ (g (some (Equiv.removeNone σ i)))
      rw [Equiv.removeNone_some σ (Option.ne_none_iff_exists'.1 c)]; exact (h1 (some i)).2
  · refine le_trans ?_ h2
    rw [Fintype.sum_option]
    have e : ∀ i, cost ℓ (if σ (some i) = none then W (some i) ++ W none else W (some i)) =
        cost ℓ (W (some i)) + if σ (some i) = none then cost ℓ (W none) else 0 := by
      intro i; split_ifs <;> simp [cost]
    simp only [e, Finset.sum_add_distrib]
    rw [add_comm]
    refine add_le_add ?_ le_rfl
    by_cases q : ∃ i, σ (some i) = none
    · obtain ⟨i, hi⟩ := q
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ n
        rw [ite_eq_right]; intro hj; exact n (Option.some_injective _ (σ.injective (hj.trans hi.symm)))
      · simp
    · push Not at q
      simp only [q, ite_false, Finset.sum_const_zero]; exact cn _

theorem Asg.shrink (hℓ : ∀ a, 0 ≤ ℓ a) {O : Type} [Fintype O] {r : ℤ} (n : ℕ) : ∀ {g : O ⊕ Fin n → N},
    Asg s t ℓ (O ⊕ Fin n) g r → Asg s t ℓ O (g ∘ Sum.inl) r := by
  induction n with
  | zero => intro g h; exact h.equiv (Equiv.sumEmpty O (Fin 0)).symm
  | succ n ih =>
    intro g h
    let e : Option (O ⊕ Fin n) ≃ O ⊕ Fin (n + 1) :=
      { toFun := fun o => o.elim (Sum.inr 0) (Sum.map id Fin.succ)
        invFun := Sum.elim (fun o => some (Sum.inl o)) (Fin.cases none fun i => some (Sum.inr i))
        left_inv := by rintro (_ | o | i) <;> rfl
        right_inv := by
          rintro (o | i)
          · rfl
          · refine Fin.cases ?_ (fun i => ?_) i <;> rfl }
    exact ih ((h.equiv e).remove hℓ)

theorem exists_perm {O : Type} [Fintype O] (f g : O → N) (h : ∀ v, Fintype.card {i // f i = v} = Fintype.card {i // g i = v}) :
    ∃ σ : Equiv.Perm O, ∀ i, f (σ i) = g i := by
  refine ⟨((Equiv.sigmaFiberEquiv g).symm.trans (Equiv.sigmaCongrRight fun v => Fintype.equivOfCardEq (h v).symm)).trans
    (Equiv.sigmaFiberEquiv f), fun i => ?_⟩
  exact (Fintype.equivOfCardEq (h (g i)).symm ⟨i, rfl⟩).2

/-- Pairing consecutive designated visits: an assignment at no greater cost. -/
theorem assignment_of_cover (hℓ : ∀ a, 0 ≤ ℓ a) {L : List (List A)} (h : IsCover s t c L) :
    ∃ r, IsAssignment s t ℓ c r ∧ r ≤ totalCost ℓ L := by
  let F := L.flatten
  have pm : (F.map t).Perm (F.map s) := by
    have : ∀ L : List (List A), (∀ l ∈ L, IsCycle s t l) → (L.flatten.map t).Perm (L.flatten.map s) := by
      intro L; induction L with
      | nil => intro _; simp
      | cons l L ih =>
        intro hL
        obtain ⟨-, -, u, hu⟩ := hL l List.mem_cons_self
        rw [List.flatten_cons, List.map_append, List.map_append]
        exact (walk_perm hu).append (ih fun l hl => hL l (List.mem_cons_of_mem _ hl))
    exact this L h.1
  have mf : ∀ q : A → N, Finset.univ.val.map (fun i : Fin F.length => q (F.get i)) = (F.map q : Multiset N) := by
    intro q
    have : (Finset.univ : Finset (Fin F.length)).val = (List.finRange F.length : Multiset (Fin F.length)) := rfl
    rw [this, Multiset.map_coe]
    congr 1
    rw [show (fun i : Fin F.length => q (F.get i)) = q ∘ F.get from rfl, ← List.map_map, List.map_get_finRange]
  have fib : ∀ (q : A → N) (g : N), Fintype.card {i : Fin F.length // q (F.get i) = g} = (F.map q).count g := by
    intro q g
    rw [← Multiset.coe_count, ← mf q, Multiset.count_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun i _ => eq_comm
  obtain ⟨σ, hσ⟩ := exists_perm (fun i => s (F.get i)) (fun i => t (F.get i)) fun g => by rw [fib, fib, pm.count_eq]
  have start : Asg s t ℓ (Fin F.length) (fun i => s (F.get i)) (totalCost ℓ L) := by
    refine ⟨σ, fun i => [F.get i], fun i => ⟨by simp, rfl, (hσ i).symm⟩, le_of_eq ?_⟩
    have e : ∀ i : Fin F.length, cost ℓ [F.get i] = ℓ (F.get i) := fun i => by simp [cost]
    simp only [e]
    rw [← List.sum_ofFn, show (List.ofFn fun i => ℓ (F.get i)) = F.map ℓ by
      rw [List.ofFn_eq_map, show (fun i : Fin F.length => ℓ (F.get i)) = ℓ ∘ F.get from rfl, ← List.map_map, List.map_get_finRange]]
    unfold totalCost cost
    rw [List.map_flatten, List.sum_flatten, List.map_map]; rfl
  have card : ∀ g, c g ≤ Fintype.card {i : Fin F.length // s (F.get i) = g} := by
    intro g
    refine (h.2 g).trans (le_of_eq ?_)
    have e1 : visits s L g = (F.map s).count g := by
      unfold visits
      rw [List.map_flatten, List.count_flatten, List.map_map]; rfl
    rw [e1, fib]
  let j : (Σ g, Fin (c g)) → Fin F.length := fun i => ((Function.Embedding.nonempty_of_card_le (by simpa using card i.1) :
    Nonempty (Fin (c i.1) ↪ {k : Fin F.length // s (F.get k) = i.1})).some i.2).1
  have j1 : ∀ i, s (F.get (j i)) = i.1 := fun i => ((Function.Embedding.nonempty_of_card_le (by simpa using card i.1) :
    Nonempty (Fin (c i.1) ↪ {k : Fin F.length // s (F.get k) = i.1})).some i.2).2
  have j2 : Function.Injective j := by
    rintro ⟨g, i⟩ ⟨g', i'⟩ e
    have e1 : g = g' := (j1 ⟨g, i⟩).symm.trans ((congrArg (fun k => s (F.get k)) e).trans (j1 ⟨g', i'⟩))
    subst e1
    rw [(Function.Embedding.injective _ (Subtype.ext e) : i = i')]
  let e0 : (Σ g, Fin (c g)) ⊕ Fin (Fintype.card ((Set.range j)ᶜ : Set (Fin F.length))) ≃ Fin F.length :=
    (Equiv.sumCongr (Equiv.ofInjective j j2) (Fintype.equivFin _).symm).trans (Equiv.Set.sumCompl (Set.range j))
  obtain ⟨τ, W, k1, k2⟩ := (start.equiv e0).shrink hℓ
  have e2 : ∀ i, ((fun i => s (F.get i)) ∘ e0) (Sum.inl i) = i.1 := fun i => j1 i
  refine ⟨_, ⟨τ, W, fun i => ⟨(k1 i).1, ?_⟩, rfl⟩, k2⟩
  have := (k1 i).2
  simp only [Function.comp_apply] at this e2
  rwa [e2, e2] at this

/-- **Section 6**: the minimum cost of a cover is the minimum cost of an assignment. -/
theorem least_iff (hℓ : ∀ a, 0 ≤ ℓ a) (M : ℤ) :
    IsLeast {r | ∃ L, IsCover s t c L ∧ totalCost ℓ L = r} M ↔ IsLeast {r | IsAssignment s t ℓ c r} M := by
  constructor
  · rintro ⟨⟨L, h1, h2⟩, h3⟩
    obtain ⟨r, k1, k2⟩ := assignment_of_cover hℓ h1
    have : M ≤ r := h3 (cover_of_assignment k1)
    exact ⟨by rwa [show M = r by omega], fun r' h' => h3 (cover_of_assignment h')⟩
  · rintro ⟨h1, h3⟩
    refine ⟨cover_of_assignment h1, ?_⟩
    rintro _ ⟨L, k, rfl⟩
    obtain ⟨r, k1, k2⟩ := assignment_of_cover hℓ k
    exact (h3 k1).trans k2

end SwitchCycles
