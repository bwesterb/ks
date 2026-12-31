import ActiveProblem.ShapeData
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-!
# The list of shapes (table of 056bb section 1, table of 056bd section 2)

* `shapes_complete`: a graph on nine vertices with at most five edges, no vertex of degree above three, no triangle and no ring of four is
  isomorphic to one of the listed graphs.  The proof adds one edge at a time; the kernel checks every step (`steps`).
* `lists_iso`: lists of triples in which every ray is in at most two triples and two triples have at most one common ray are determined, up to names, by
  the graph "two triples have a common ray".
-/

namespace ActiveProblem

/-! ### Graphs on nine vertices -/

def adj (g a b : ℕ) : Bool := g.testBit (9 * a + b)

/-- `π(a)`: the digit `a` of the certificate. -/
def digit (c a : ℕ) : ℕ := c / 10 ^ a % 10

def r9 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- The new edge `p, q` is impossible. -/
def badEdge (g p q : ℕ) : Bool :=
  adj g p q || Nat.ble 3 (r9.filter fun b => adj g p b).length || Nat.ble 3 (r9.filter fun b => adj g q b).length ||
    r9.any fun u => adj g p u && (adj g u q || r9.any fun v => adj g u v && adj g v q)

/-- The certificate is an isomorphism from `g` with the new edge to a listed graph. -/
def goodCert (n g p q c : ℕ) : Bool :=
  (r9.all fun a => Nat.blt (digit c a) 9 && r9.all fun b => a == b || !(digit c a == digit c b)) &&
    match (gr (n + 1))[c / 10 ^ 9]? with
    | none => false
    | some k => r9.all fun a => r9.all fun b => adj k (digit c a) (digit c b) == (adj g a b || (a == p && b == q) || (a == q && b == p))

def stepOK (n i g : ℕ) : Bool :=
  r9.all fun p => r9.all fun q => !(Nat.blt p q) || badEdge g p q || goodCert n g p q ((cert n).getD (81 * i + 9 * p + q) 0)

set_option maxRecDepth 100000 in
theorem steps : ∀ n < 5, ∀ i < (gr n).length, stepOK n i ((gr n).getD i 0) = true := by decide +kernel

lemma mem_r9 (a : Fin 9) : a.1 ∈ r9 := by revert a; decide
lemma of_r9 {a : ℕ} (h : a ∈ r9) : a < 9 := by revert h; revert a; decide

/-- The conditions on the graph "two bases have a common ray". -/
structure Thin (S : SimpleGraph (Fin 9)) : Prop where
  degree : ∀ i (K : Finset (Fin 9)), (∀ j ∈ K, S.Adj i j) → K.card ≤ 3
  triangle : ∀ i j k, S.Adj i j → S.Adj j k → ¬S.Adj k i
  square : ∀ i j k l, i ≠ k → j ≠ l → S.Adj i j → S.Adj j k → S.Adj k l → ¬S.Adj l i

open Classical in
theorem shapes_complete {S : SimpleGraph (Fin 9)} (h : Thin S) : ∀ n ≤ 5, ∀ T : Finset (Sym2 (Fin 9)), (∀ e ∈ T, e ∈ S.edgeSet) → T.card = n →
    ∃ g ∈ gr n, ∃ σ : Equiv.Perm (Fin 9), ∀ a b, s(a, b) ∈ T ↔ adj g (σ a) (σ b) = true := by
  intro n
  induction n with
  | zero =>
      intro _ T _ hT
      rw [Finset.card_eq_zero] at hT; subst hT
      exact ⟨0, by decide, Equiv.refl _, fun a b => by simp [adj]⟩
  | succ n ih =>
      intro hn T hT hc
      obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
      obtain ⟨g, hg, σ, hσ⟩ := ih (by omega) (T.erase e) (fun e h => hT e (Finset.mem_of_mem_erase h)) (by rw [Finset.card_erase_of_mem he]; omega)
      -- the names of the ends of the new edge, in order
      obtain ⟨a, b, rfl, hab⟩ : ∃ a b, e = s(a, b) ∧ (σ a).1 < (σ b).1 := by
        induction e using Sym2.ind with
        | _ a b =>
          have n1 : a ≠ b := (hT _ he : S.Adj a b).ne
          have n2 : (σ a).1 ≠ (σ b).1 := fun e => n1 (σ.injective (Fin.ext e))
          rcases lt_or_gt_of_ne n2 with h | h
          exacts [⟨a, b, rfl, h⟩, ⟨b, a, Sym2.eq_swap, h⟩]
      have hS : S.Adj a b := hT _ he
      have old : ∀ c d : Fin 9, adj g c d = true → S.Adj (σ.symm c) (σ.symm d) := fun c d h => by
        refine hT s(σ.symm c, σ.symm d) (Finset.mem_of_mem_erase ((hσ _ _).2 ?_))
        rwa [σ.apply_symm_apply, σ.apply_symm_apply]
      have new : adj g (σ a) (σ b) = false := by
        by_contra n; exact Finset.notMem_erase _ _ ((hσ a b).2 (by simpa using n))
      -- degree
      have deg : ∀ c d : Fin 9, S.Adj (σ.symm c) (σ.symm d) → adj g c d = false → (r9.filter fun b => adj g c b).length < 3 := by
        intro c d h1 h2
        by_contra hlt
        have nd : (r9.filter fun b => adj g c b).Nodup := (by decide : r9.Nodup).filter _
        have := h.degree (σ.symm c) ((insert d (Finset.univ.filter fun b : Fin 9 => adj g c b = true)).image σ.symm) (by
          intro j hj
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
          rcases Finset.mem_insert.1 hk with rfl | hk
          exacts [h1, old _ _ (Finset.mem_filter.1 hk).2])
        rw [Finset.card_image_of_injective _ σ.symm.injective, Finset.card_insert_of_notMem (by simp [h2])] at this
        have e : (r9.filter fun b => adj g c b).toFinset ⊆ (Finset.univ.filter fun b : Fin 9 => adj g c b = true).image Fin.val := by
          intro k hk
          obtain ⟨h3, h4⟩ := List.mem_filter.1 (List.mem_toFinset.1 hk)
          exact Finset.mem_image.2 ⟨⟨k, of_r9 h3⟩, by simpa using h4, rfl⟩
        have := Finset.card_le_card e
        rw [List.toFinset_card_of_nodup nd, Finset.card_image_of_injective _ Fin.val_injective] at this
        omega
      have hS' : S.Adj (σ.symm (σ a)) (σ.symm (σ b)) := by simpa using hS
      have symmg : adj g (σ b) (σ a) = false := by
        by_contra n
        refine Finset.notMem_erase s(a, b) T ?_
        rw [Sym2.eq_swap]
        exact Sym2.eq_swap ▸ (hσ b a).2 (by simpa using n)
      have nb : badEdge g (σ a) (σ b) = false := by
        unfold badEdge
        have d1 := deg _ _ hS' new
        have d2 := deg _ _ hS'.symm symmg
        have b1 : Nat.ble 3 (r9.filter fun k => adj g (σ a) k).length = false := by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; omega
        have b2 : Nat.ble 3 (r9.filter fun k => adj g (σ b) k).length = false := by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; omega
        rw [new, b1, b2, Bool.false_or, Bool.false_or, Bool.false_or, Bool.eq_false_iff]
        intro h3
        obtain ⟨u, hu, h3⟩ := List.any_eq_true.1 h3
        rw [Bool.and_eq_true, Bool.or_eq_true] at h3
        obtain ⟨h4, h5⟩ := h3
        have h4' := h4
        have h4 := old (σ a) ⟨u, of_r9 hu⟩ h4
        rcases h5 with h5 | h5
        · exact h.triangle _ _ _ h4 (old ⟨u, of_r9 hu⟩ (σ b) h5) hS'.symm
        · obtain ⟨v, hv, h5⟩ := List.any_eq_true.1 h5
          rw [Bool.and_eq_true] at h5
          have h6 := old ⟨u, of_r9 hu⟩ ⟨v, of_r9 hv⟩ h5.1
          have h7 := old ⟨v, of_r9 hv⟩ (σ b) h5.2
          by_cases e1 : σ.symm (σ a) = σ.symm ⟨v, of_r9 hv⟩
          · have e3 : (σ a).1 = v := congrArg Fin.val (σ.symm.injective e1)
            rw [← e3, new] at h5; exact absurd h5.2 (by simp)
          by_cases e2 : σ.symm ⟨u, of_r9 hu⟩ = σ.symm (σ b)
          · have e3 : u = (σ b).1 := congrArg Fin.val (σ.symm.injective e2)
            rw [e3, new] at h4'; exact absurd h4' (by simp)
          exact h.square _ _ _ _ e1 e2 h4 h6 h7 hS'.symm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
      have st := steps n (by omega) i hi
      rw [show (gr n).getD i 0 = (gr n)[i] by simp [List.getD, hi]] at st
      have st := List.all_eq_true.1 (List.all_eq_true.1 st _ (mem_r9 (σ a))) _ (mem_r9 (σ b))
      rw [nb, Bool.or_false, Bool.or_eq_true] at st
      have st := st.resolve_left (by simp [hab])
      generalize (cert n).getD _ 0 = c at st
      unfold goodCert at st
      rw [Bool.and_eq_true] at st
      obtain ⟨s1, s2⟩ := st
      have s1 := fun k : Fin 9 => List.all_eq_true.1 s1 k (mem_r9 k)
      simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at s1
      let π : Fin 9 → Fin 9 := fun k => ⟨digit c k, (s1 k).1⟩
      have πi : Function.Injective π := fun k l e => by
        rcases (s1 k).2 l (mem_r9 l) with h | h
        exacts [Fin.ext h, absurd (congrArg Fin.val e) h]
      split at s2
      · exact absurd s2 (by simp)
      · rename_i k hk
        refine ⟨k, List.mem_of_getElem? hk, σ.trans (Equiv.ofBijective π (Finite.injective_iff_bijective.1 πi)), fun p q => ?_⟩
        have s3 := List.all_eq_true.1 (List.all_eq_true.1 s2 _ (mem_r9 (σ p))) _ (mem_r9 (σ q))
        rw [beq_iff_eq] at s3
        change _ ↔ adj k (digit c (σ p)) (digit c (σ q)) = true
        rw [s3]
        have e1 : s(p, q) ∈ T ↔ s(p, q) ∈ T.erase s(a, b) ∨ s(p, q) = s(a, b) := by
          rw [Finset.mem_erase]
          constructor
          · intro h; by_cases e : s(p, q) = s(a, b); exacts [Or.inr e, Or.inl ⟨e, h⟩]
          · rintro (h | h); exacts [h.2, h ▸ he]
        have v : ∀ u w : Fin 9, ((σ u).1 = (σ w).1) ↔ u = w := fun u w => ⟨fun e => σ.injective (Fin.ext e), fun e => by rw [e]⟩
        rw [e1, hσ, Sym2.eq_iff]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, v, or_assoc]

/-! ### Lists of triples -/

/-- A list of triples: every ray is in one or two, two triples have at most one common ray. -/
structure Linear {I W : Type} [Fintype I] [DecidableEq W] (t : I → Finset W) : Prop where
  three : ∀ i, (t i).card = 3
  cover : ∀ a, ∃ i, a ∈ t i
  two : ∀ a, (Finset.univ.filter fun i => a ∈ t i).card ≤ 2
  line : ∀ i j, i ≠ j → ∀ a b, a ∈ t i → a ∈ t j → b ∈ t i → b ∈ t j → a = b

section
variable {I W W' : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

/-- The number of rays with a given set of triples. -/
lemma fibre {t : I → Finset W} (h : Linear t) (K : Finset I) : Fintype.card {a // (Finset.univ.filter fun i => a ∈ t i) = K} =
    open Classical in
    if K.card = 2 then (if ∃ a, ∀ i ∈ K, a ∈ t i then 1 else 0) else
      if ∃ i, K = {i} then 3 - (Finset.univ.filter fun j => j ∉ K ∧ ∃ i ∈ K, ∃ a, a ∈ t i ∧ a ∈ t j).card else 0 := by
  classical
  have mem : ∀ {a : W}, (Finset.univ.filter fun i => a ∈ t i) = K → ∀ i, i ∈ K ↔ a ∈ t i := fun e i => by rw [← e]; simp
  rw [Fintype.card_subtype]
  split_ifs with h1 h2 h3
  · obtain ⟨a, ha⟩ := h2
    obtain ⟨i, j, n, e⟩ := Finset.card_eq_two.1 h1
    refine Finset.card_eq_one.2 ⟨a, ?_⟩
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hb
      have hi := (mem hb i).1 (by simp [e])
      have hj := (mem hb j).1 (by simp [e])
      exact h.line i j n _ _ hi hj (ha i (by simp [e])) (ha j (by simp [e]))
    · rintro rfl
      symm
      refine Finset.eq_of_subset_of_card_le (fun i hi => by simpa using ha i hi) (by rw [h1]; exact h.two b)
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a _ e => h2 ⟨a, fun i hi => (mem e i).1 hi⟩)
  · obtain ⟨i, rfl⟩ := h3
    have e := Finset.card_filter_add_card_filter_not (s := t i) fun a => (Finset.univ.filter fun i => a ∈ t i) = {i}
    rw [h.three] at e
    have e1 : (t i).filter (fun a => (Finset.univ.filter fun i => a ∈ t i) = {i}) = Finset.univ.filter fun a => (Finset.univ.filter fun i => a ∈ t i) = {i} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro e; exact (mem e i).1 (by simp)
    have e2 : ((t i).filter fun a => ¬(Finset.univ.filter fun i => a ∈ t i) = {i}).card =
        (Finset.univ.filter fun j => j ∉ ({i} : Finset I) ∧ ∃ i' ∈ ({i} : Finset I), ∃ a, a ∈ t i' ∧ a ∈ t j).card := by
      have ex : ∀ a ∈ (t i).filter fun a => ¬(Finset.univ.filter fun i => a ∈ t i) = {i}, ∃ j, j ≠ i ∧ a ∈ t j := by
        intro a ha
        obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
        by_contra hcon
        push Not at hcon
        refine a2 (Finset.ext fun j => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => by_contra fun n => hcon j n h, fun h => h ▸ a1⟩
      have : Nonempty I := ⟨i⟩
      choose! f f1 f2 using ex
      refine Finset.card_bij (fun a _ => f a) (fun a ha => ?_) (fun a ha b hb e => ?_) fun j hj => ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, exists_eq_left]
        exact ⟨f1 a ha, a, (Finset.mem_filter.1 ha).1, f2 a ha⟩
      · exact h.line i (f a) (f1 a ha).symm _ _ (Finset.mem_filter.1 ha).1 (f2 a ha) (Finset.mem_filter.1 hb).1 (by rw [e]; exact f2 b hb)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, exists_eq_left] at hj
        obtain ⟨n, a, a1, a2⟩ := hj
        have ha : a ∈ (t i).filter fun a => ¬(Finset.univ.filter fun i => a ∈ t i) = {i} := by
          refine Finset.mem_filter.2 ⟨a1, fun e => n ?_⟩
          have := (mem e j).2 a2
          simpa using this
        refine ⟨a, ha, ?_⟩
        by_contra n'
        have := h.two a
        have s : ({i, j, f a} : Finset I) ⊆ Finset.univ.filter fun i => a ∈ t i := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          exacts [by simpa using a1, by simpa using a2, by simpa using f2 a ha]
        have := Finset.card_le_card s
        rw [Finset.card_eq_three.2 ⟨i, j, f a, Ne.symm n, (f1 a ha).symm, Ne.symm n', rfl⟩] at this
        omega
    rw [e1, e2] at e
    omega
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a _ e => ?_)
    have c2 := h.two a
    rw [e] at c2
    obtain ⟨i, hi⟩ := h.cover a
    have := Finset.card_pos.2 ⟨i, (mem e i).2 hi⟩
    exact h3 (Finset.card_eq_one.1 (by omega))

/-- **The triples are determined by the graph of common rays.** -/
theorem lists_iso {t : I → Finset W} {t' : I → Finset W'} (h : Linear t) (h' : Linear t')
    (e : ∀ i j, i ≠ j → ((∃ a, a ∈ t i ∧ a ∈ t j) ↔ ∃ a, a ∈ t' i ∧ a ∈ t' j)) : ∃ f : W ≃ W', ∀ a i, a ∈ t i ↔ f a ∈ t' i := by
  classical
  have key : ∀ K : Finset I, Fintype.card {a // (Finset.univ.filter fun i => a ∈ t i) = K} = Fintype.card {a // (Finset.univ.filter fun i => a ∈ t' i) = K} := by
    intro K
    rw [fibre h, fibre h']
    split_ifs with h1 h2 h3 h3 h4 <;> try rfl
    · exfalso
      obtain ⟨i, j, n, rfl⟩ := Finset.card_eq_two.1 h1
      obtain ⟨a, ha⟩ := h2
      obtain ⟨b, hb⟩ := (e i j n).1 ⟨a, ha i (by simp), ha j (by simp)⟩
      exact h3 ⟨b, by simpa using hb⟩
    · exfalso
      obtain ⟨i, j, n, rfl⟩ := Finset.card_eq_two.1 h1
      obtain ⟨a, ha⟩ := h3
      obtain ⟨b, hb⟩ := (e i j n).2 ⟨a, ha i (by simp), ha j (by simp)⟩
      exact h2 ⟨b, by simpa using hb⟩
    · congr 2; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun n => exists_congr fun i => and_congr_right fun hi => e i j (by rintro rfl; exact n hi)
  let g := Equiv.ofFiberEquiv (f := fun a => Finset.univ.filter fun i => a ∈ t i) (g := fun a => Finset.univ.filter fun i => a ∈ t' i)
    fun K => Fintype.equivOfCardEq (key K)
  refine ⟨g, fun a i => ?_⟩
  have e1 : (Finset.univ.filter fun i => g a ∈ t' i) = Finset.univ.filter fun i => a ∈ t i :=
    Equiv.ofFiberEquiv_map (f := fun a => Finset.univ.filter fun i => a ∈ t i) (g := fun a => Finset.univ.filter fun i => a ∈ t' i)
      (fun K => Fintype.equivOfCardEq (key K)) a
  have := Finset.ext_iff.1 e1 i
  simpa using this.symm

end
end ActiveProblem
