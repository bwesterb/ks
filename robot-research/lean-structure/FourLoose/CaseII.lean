import FourLoose.Three

/-!
# Part II: one loose base is over-determined

Then `u` is a known root and the three rays of this base are known.  `c2B` checks, for one head, selections `sel` for the eleven bases, and costs by the number of
forbidden slots of a base, such that a base costs at most `t` and three bases without a choice cost more, in total over all selections.
-/

open scoped InnerProductSpace
open TriangleRules

namespace FourLoose

open Classical

/-- The data of one case.  `R`: the 20 rays for the search; `A₁, A₂, A₃`: the additional costs of the first, second and third forbidden slot, packed with
`w = 20` bits for each selection; `ban`: contacts that the other bases do not have. -/
structure C2 where
  (k a b c d : ℕ)
  (D : Dat)
  (sel : List (List ℕ))
  (R : List RD)
  (hits : List ℕ)
  (t A₁ A₂ A₃ : ℕ)
  (ban : List (ℕ × ℕ × ℕ × ℕ × ℕ))

/-- The right angles that are used in case `C`, besides those of the ten bases. -/
def C2.ex (C : C2) (pf : Bool) : List (ℕ × ℕ) :=
  (17, 18) :: (17, 19) :: (18, 19) :: (C.a, 17) :: (C.b, 17) :: (if pf then [(15, 16)] else []) ++
    (if Nat.beq C.k 2 then [(C.c, 18), (C.d, 18)] else if Nat.beq C.k 1 then [(C.c, 18), (C.d, 19)] else [(C.c, 17), (C.d, 18)])

/-- The right angles that are used. -/
def sure (ex : List (ℕ × ℕ)) (i k : ℕ) : Bool :=
  (Nat.blt i 17 && Nat.testBit (am i) k) || ex.any fun e => (Nat.beq e.1 i && Nat.beq e.2 k) || (Nat.beq e.1 k && Nat.beq e.2 i)

/-- `i` is in the list. -/
def mem (i : ℕ) (l : List ℕ) : Bool := l.any (Nat.beq i)

/-- The three slots contain the contacts of a head, in this order of the slots. -/
def has1 (b : ℕ × ℕ × ℕ × ℕ × ℕ) (A B C : List ℕ) : Bool := mem b.2.1 A && mem b.2.2.1 A &&
  ((Nat.beq b.1 2 && mem b.2.2.2.1 B && mem b.2.2.2.2 B) || (Nat.beq b.1 1 && mem b.2.2.2.1 B && mem b.2.2.2.2 C))

/-- The same in any order. -/
def hasB (b : ℕ × ℕ × ℕ × ℕ × ℕ) (A B C : List ℕ) : Bool :=
  has1 b A B C || has1 b A C B || has1 b B A C || has1 b B C A || has1 b C A B || has1 b C B A

/-- Impossible rows: by the inner products, or by the contacts in `ban`. -/
def refB (P : ℕ) (ban : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (i : ℕ) (A B C : List ℕ) : Bool := refN P i A B C || ban.any fun b => hasB b (i :: A) B C

/-- The cost of a row is at most `t`. -/
def accB (t A₁ A₂ A₃ k₀ k₁ k₂ : ℕ) : Bool :=
  Nat.ble (Nat.land (Nat.lor (Nat.lor k₀ k₁) k₂) A₁ % 1048575 + Nat.land (Nat.lor (Nat.lor (Nat.land k₀ k₁) (Nat.land k₀ k₂)) (Nat.land k₁ k₂)) A₂ % 1048575 +
    Nat.land (Nat.land (Nat.land k₀ k₁) k₂) A₃ % 1048575) t

/-- One selection: right, and its flags. -/
def selB (P : ℕ) (hits : List ℕ) (s : ℕ) (l : List ℕ) : Bool :=
  l.all (fun i => Nat.blt i 20 && Nat.testBit (hits.getD i 0) (20 * s) && l.all fun j => Nat.beq i j || Nat.blt 2 (ent P i j).natAbs) &&
  tens.all (fun b => mem b.1 l || mem b.2.1 l || mem b.2.2 l) && (mem 17 l || mem 18 l || mem 19 l)

def selsB (P : ℕ) (hits : List ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | s, l :: ls => selB P hits s l && selsB P hits (s + 1) ls

/-- The costs: the sum of all digits, and three bases without a choice cost at least `dig A₁ + dig A₂ + dig A₃`. -/
def costB (A₁ A₂ A₃ : ℕ) : ℕ → Bool
  | 0 => true
  | s + 1 => Nat.ble (dig 20 A₃ s) (dig 20 A₁ s + dig 20 A₂ s) && Nat.ble (dig 20 A₃ s) (2 * dig 20 A₁ s) && costB A₁ A₂ A₃ s

def digs (A : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => digs A s + dig 20 A s

/-- **The check of one case.** -/
def c2B (C : C2) (pf : Bool) : Bool := let K := C.sel.length
  Nat.beq C.D.a C.a && Nat.beq C.D.b C.b && Nat.beq C.D.c (if Nat.beq C.k 3 then C.d else C.c) && !Nat.beq C.a C.b &&
  (Nat.beq C.k 1 || Nat.beq C.k 2 || Nat.beq C.k 3) && Nat.blt C.c 17 && Nat.blt C.d 17 && (!pf || decide (C.D.A = rootP)) &&
  apB C.D && ((List.range 20).all fun i => Nat.blt 2 (ent C.D.P i i).natAbs) &&
  selsB C.D.P C.hits 0 C.sel && rdB 20 (sure (C.ex pf)) C.R &&
  ((List.range 20).all fun i => C.R.any fun r => Nat.beq r.idx i) &&
  (C.R.all fun r => Nat.beq (C.hits.getD r.idx 0) r.hit && Nat.blt r.hit (2 ^ (20 * K)) && flagsB 20 r.hit K) &&
  Nat.blt C.A₁ (2 ^ (20 * K)) && Nat.blt C.A₂ (2 ^ (20 * K)) && Nat.blt C.A₃ (2 ^ (20 * K)) &&
  costB C.A₁ C.A₂ C.A₃ K && Nat.blt (digs C.A₁ K + digs C.A₂ K + digs C.A₃ K) 1048575 && Nat.blt (3 * C.t) (digs C.A₁ K + digs C.A₂ K + digs C.A₃ K) &&
  go (refB C.D.P C.ban) (accB C.t C.A₁ C.A₂ C.A₃) C.R [] [] [] 0 0 0 0 0 0

/-! ### Soundness -/

lemma mem_iff {i : ℕ} {l : List ℕ} : mem i l = true ↔ i ∈ l := by
  simp only [mem, List.any_eq_true, beqT]
  exact ⟨fun ⟨j, h, e⟩ => e ▸ h, fun h => ⟨i, h, rfl⟩⟩

lemma digs_sum (A : ℕ) : ∀ K, digs A K = ∑ s ∈ Finset.range K, dig 20 A s
  | 0 => rfl
  | K + 1 => by rw [digs, digs_sum A K, Finset.sum_range_succ]

lemma costB_ev {A₁ A₂ A₃ : ℕ} : ∀ {K}, costB A₁ A₂ A₃ K = true → ∀ s < K, dig 20 A₃ s ≤ dig 20 A₁ s + dig 20 A₂ s ∧ dig 20 A₃ s ≤ 2 * dig 20 A₁ s
  | 0, _, s, hs => by omega
  | K + 1, h, s, hs => by
    simp only [costB, Bool.and_eq_true, Nat.ble_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h' | rfl
    · exact costB_ev h.2 s h'
    · exact h.1

/-- One part of the cost as a sum over the selections. -/
lemma part {f A K : ℕ} (hf : Flags 20 f) (hA : A < 2 ^ (20 * K)) (hd : digs A K < 1048575) :
    (f &&& A) % 1048575 = ∑ s ∈ Finset.range K, if on 20 f s then dig 20 A s else 0 := by
  have e := dig_eq_sum 20 K _ (and_lt hA (a := f))
  have le : ∑ s ∈ Finset.range K, dig 20 (f &&& A) s ≤ digs A K := by
    rw [digs_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [dig_and hf]; split <;> omega
  have := mod_sum (w := 20) (K := K) (fun s => dig 20 (f &&& A) s) (by norm_num; omega)
  rw [← e] at this
  norm_num at this
  rw [this]
  exact Finset.sum_congr rfl fun s _ => dig_and hf _ _

/-- The cost for one selection of a base with `n` forbidden slots. -/
def cst (A₁ A₂ A₃ s n : ℕ) : ℕ := (if 1 ≤ n then dig 20 A₁ s else 0) + (if 2 ≤ n then dig 20 A₂ s else 0) + (if 3 ≤ n then dig 20 A₃ s else 0)

lemma pat_cost {A₁ A₂ A₃ s n₁ n₂ n₃ : ℕ} (h : dig 20 A₃ s ≤ dig 20 A₁ s + dig 20 A₂ s ∧ dig 20 A₃ s ≤ 2 * dig 20 A₁ s) (p : Pat n₁ n₂ n₃) :
    dig 20 A₁ s + dig 20 A₂ s + dig 20 A₃ s ≤ cst A₁ A₂ A₃ s n₁ + cst A₁ A₂ A₃ s n₂ + cst A₁ A₂ A₃ s n₃ := by
  unfold cst Pat at *
  generalize dig 20 A₁ s = a at *; generalize dig 20 A₂ s = b at *; generalize dig 20 A₃ s = c at *
  split_ifs <;> omega

lemma cst_mono {A₁ A₂ A₃ s n m : ℕ} (h : n ≤ m) : cst A₁ A₂ A₃ s n ≤ cst A₁ A₂ A₃ s m := by
  unfold cst; split_ifs <;> omega

/-- The number of flags of the selection `s`. -/
def three (k₀ k₁ k₂ s : ℕ) : ℕ := (if on 20 k₀ s then 1 else 0) + (if on 20 k₁ s then 1 else 0) + (if on 20 k₂ s then 1 else 0)

lemma acc_cost {t A₁ A₂ A₃ k₀ k₁ k₂ K : ℕ} (h : accB t A₁ A₂ A₃ k₀ k₁ k₂ = true) (f : Flags 20 k₀ ∧ Flags 20 k₁ ∧ Flags 20 k₂)
    (h1 : A₁ < 2 ^ (20 * K)) (h2 : A₂ < 2 ^ (20 * K)) (h3 : A₃ < 2 ^ (20 * K)) (hd : digs A₁ K + digs A₂ K + digs A₃ K < 1048575) :
    ∑ s ∈ Finset.range K, cst A₁ A₂ A₃ s (three k₀ k₁ k₂ s) ≤ t := by
  have h := Nat.le_of_ble_eq_true h
  change ((k₀ ||| k₁ ||| k₂) &&& A₁) % 1048575 + ((k₀ &&& k₁ ||| k₀ &&& k₂ ||| k₁ &&& k₂) &&& A₂) % 1048575 + ((k₀ &&& k₁ &&& k₂) &&& A₃) % 1048575 ≤ t at h
  obtain ⟨f0, f1, f2⟩ := f
  rw [part ((f0.or f1).or f2) h1 (by omega), part (((f0.and f1).or (f0.and f2)).or (f1.and f2)) h2 (by omega), part ((f0.and f1).and f2) h3 (by omega),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at h
  refine le_trans (Finset.sum_le_sum fun s _ => le_of_eq ?_) h
  simp only [on_or, on_and, cst, three]
  rcases Bool.eq_false_or_eq_true (on 20 k₀ s) with e0 | e0 <;> rcases Bool.eq_false_or_eq_true (on 20 k₁ s) with e1 | e1 <;>
    rcases Bool.eq_false_or_eq_true (on 20 k₂ s) with e2 | e2 <;> simp [e0, e1, e2]

lemma selsB_ev {P : ℕ} {hits : List ℕ} : ∀ {ls : List (List ℕ)} {s}, selsB P hits s ls = true → ∀ i < ls.length, selB P hits (s + i) (ls.getD i []) = true
  | [], _, _, i, hi => by simp at hi
  | l :: ls, s, h, i, hi => by
    simp only [selsB, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i => rw [show s + (i + 1) = s + 1 + i by omega]; simpa using selsB_ev h.2 i (by simpa using hi)

/-- **The rows of a base**: the costs of a real base are at most `t`. -/
theorem row_cost {Z : ℕ → E} {z : Fin 3 → E} {C : C2} {S : ℕ → ℕ → Bool} (hZ : Rays 20 Z) (hz : Off 20 Z z) (nr : ∀ i < 20, ∀ j < 20, Nr ⟪Z i, Z j⟫_ℝ (ent C.D.P i j))
    (hS : ∀ i < 20, ∀ k < 20, S i k = true → ⟪Z i, Z k⟫_ℝ = 0) (hr : rdB 20 S C.R = true) (hi : ((List.range 20).all fun i => C.R.any fun r => Nat.beq r.idx i) = true)
    {K : ℕ} (hh : (C.R.all fun r => Nat.beq (C.hits.getD r.idx 0) r.hit && Nat.blt r.hit (2 ^ (20 * K)) && flagsB 20 r.hit K) = true)
    (h1 : C.A₁ < 2 ^ (20 * K)) (h2 : C.A₂ < 2 ^ (20 * K)) (h3 : C.A₃ < 2 ^ (20 * K)) (hd : digs C.A₁ K + digs C.A₂ K + digs C.A₃ K < 1048575)
    (hg : go (refB C.D.P C.ban) (accB C.t C.A₁ C.A₂ C.A₃) C.R [] [] [] 0 0 0 0 0 0 = true)
    (hb : ∀ b ∈ C.ban, ∀ p q r : Fin 3, D3 p q r → con Z z p b.2.1 → con Z z p b.2.2.1 →
      ((b.1 = 2 ∧ con Z z q b.2.2.2.1 ∧ con Z z q b.2.2.2.2) ∨ (b.1 = 1 ∧ con Z z q b.2.2.2.1 ∧ con Z z r b.2.2.2.2)) → False)
    (sl : ℕ → List ℕ) (hs : ∀ s < K, ∀ i ∈ sl s, i < 20 ∧ Nat.testBit (C.hits.getD i 0) (20 * s) = true) :
    ∑ s ∈ Finset.range K, cst C.A₁ C.A₂ C.A₃ s (cnt fun j => ∃ i ∈ sl s, con Z z j i) ≤ C.t := by
  have R : Real (refB C.D.P C.ban) C.R fun j i => i < 20 ∧ con Z z j i := by
    refine real_of hZ hz hS hr fun p q r pq pr qr i A B D h ci cA cB cD => ?_
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact refN_sound nr hz.ne hz.orth p q r pq pr qr i A B D h ci cA cB cD
    · obtain ⟨b, hb', h⟩ := List.any_eq_true.1 h
      have cA' : ∀ a ∈ i :: A, con Z z p a := fun a ha => by
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ci.2
        · exact (cA a ha).2
      have go : ∀ {p q r : Fin 3} {A B D : List ℕ}, D3 p q r → (∀ a ∈ A, con Z z p a) → (∀ a ∈ B, con Z z q a) → (∀ a ∈ D, con Z z r a) → has1 b A B D = true → False := by
        intro p q r A B D d hA hB hD h
        simp only [has1, Bool.and_eq_true, Bool.or_eq_true, mem_iff, beqT] at h
        refine hb b hb' p q r d (hA _ h.1.1) (hA _ h.1.2) ?_
        rcases h.2 with h | h
        · exact Or.inl ⟨h.1.1, hB _ h.1.2, hB _ h.2⟩
        · exact Or.inr ⟨h.1.1, hB _ h.1.2, hD _ h.2⟩
      have cB' := fun a ha => (cB a ha).2
      have cD' := fun a ha => (cD a ha).2
      simp only [hasB, Bool.or_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact go ⟨pq, pr, qr⟩ cA' cB' cD' h
      · exact go ⟨pr, pq, qr.symm⟩ cA' cD' cB' h
      · exact go ⟨pq.symm, qr, pr⟩ cB' cA' cD' h
      · exact go ⟨qr, pq.symm, pr.symm⟩ cB' cD' cA' h
      · exact go ⟨pr.symm, qr.symm, pq⟩ cD' cA' cB' h
      · exact go ⟨qr.symm, pr.symm, pq.symm⟩ cD' cB' cA' h
  have hh' : ∀ r ∈ C.R, C.hits.getD r.idx 0 = r.hit ∧ Flags 20 r.hit := fun r hr => by
    have := List.all_eq_true.1 hh r hr
    simp only [Bool.and_eq_true, beqT, Nat.blt_eq] at this
    exact ⟨this.1.1, flags_of (by norm_num) this.1.2 this.2⟩
  obtain ⟨p, q, r, pq, pr, qr, k₀, k₁, k₂, ha, fl, b₀, b₁, b₂⟩ := go_start (Q := Flags 20) (hitOf := fun i => C.hits.getD i 0) R (fun r hr => (hh' r hr).1) (flags_zero 20)
    (fun r hr h hf => hf.or (hh' r hr).2) (fun j i h => by
      obtain ⟨r, hr, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 hi i (List.mem_range.2 h.1))
      exact ⟨r, hr, beqT.1 e⟩) (by simp [accB, Nat.land, Nat.lor]) hg
  refine le_trans (Finset.sum_le_sum fun s hs' => cst_mono ?_) (acc_cost ha fl h1 h2 h3 hd)
  have hsK := Finset.mem_range.1 hs'
  -- a forbidden slot has its flag
  have fg : ∀ {j : Fin 3} {k : ℕ}, (∀ i, i < 20 ∧ con Z z j i → C.hits.getD i 0 &&& k = C.hits.getD i 0) → (∃ i ∈ sl s, con Z z j i) → on 20 k s = true := by
    rintro j k h ⟨i, hi', c⟩
    obtain ⟨i20, b⟩ := hs s hsK i hi'
    exact on_of_sub (h i ⟨i20, c⟩) b
  have uni : (Finset.univ : Finset (Fin 3)) = {p, q, r} := by
    symm; rw [← Finset.card_eq_iff_eq_univ, Finset.card_insert_of_notMem (by simp [pq, pr]), Finset.card_pair qr]; rfl
  unfold cnt three
  rw [Finset.card_filter, uni, Finset.sum_insert (by simp [pq, pr]), Finset.sum_pair qr, ← add_assoc]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · split_ifs with a b <;> first | omega | exact absurd (fg b₀ a) b
  · split_ifs with a b <;> first | omega | exact absurd (fg b₁ a) b
  · split_ifs with a b <;> first | omega | exact absurd (fg b₂ a) b

/-- **Part II**: the check of a case gives a selection. -/
theorem c2_sound {C : C2} {pf : Bool} (h : c2B C pf = true) {X : ℕ → E} {y : Fin 4 → Fin 3 → E} {u : ℝ} {L : E ≃ₗ[ℝ] V3} (cfg : Config X y u L)
    (u1 : (C.D.A : ℝ) ≤ 2 ^ 120 * u) (u2 : 2 ^ 120 * u ≤ C.D.A + 1) (hpf : pf = true → ⟪X 15, X 16⟫_ℝ = 0) (a₀ : Fin 4) (has : Has X (y a₀) C.k C.a C.b C.c C.d)
    (hban : ∀ b ∈ C.ban, ∀ a, a ≠ a₀ → ¬Has X (y a) b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2) (hbl : ∀ b ∈ C.ban, b.2.1 < 17 ∧ b.2.2.1 < 17 ∧ b.2.2.2.1 < 17 ∧ b.2.2.2.2 < 17) :
    Concl X y := by
  by_contra hN
  simp only [c2B, Bool.and_eq_true, Bool.or_eq_true, beqT, beqF, Nat.blt_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Da, Db⟩, Dc⟩, ab⟩, hk⟩, c17⟩, d17⟩, -⟩, ap⟩, dg⟩, sel⟩, rd⟩, ix⟩, hh⟩, b1⟩, b2⟩, b3⟩, cb⟩, dl⟩, big⟩, hg⟩ := h
  have cfg1 := cfg.h1
  have cfg2 : u ≤ 2 := by nlinarith [cfg.h2]
  let Z : ℕ → E := fun i => L.symm (zz C.D u i)
  have LZ : ∀ i, L (Z i) = zz C.D u i := fun i => L.apply_symm_apply _
  have nr : ∀ i < 20, ∀ j < 20, Nr ⟪Z i, Z j⟫_ℝ (ent C.D.P i j) := fun i hi j hj => by
    rw [cfg.form, LZ, LZ]; exact approx ap (by linarith) cfg2 u1 u2 i hi j hj
  have Z0 : ∀ i < 20, Z i ≠ 0 := fun i hi e => by
    have d := List.all_eq_true.1 dg i (List.mem_range.2 hi)
    exact (nr i hi i hi).ne (by simpa using d) (by rw [e, inner_zero_left])
  have old : ∀ i < 17, Co (Z i) (X i) := fun i hi => by
    obtain ⟨c, c0, hc⟩ := cfg.par i hi
    have e : L (Z i) = ((C.D.n.getD i 0 : ℝ) / 2 ^ 20) • rv u i := by rw [LZ, zz]; simp only [hi, if_true]
    have n0 : (C.D.n.getD i 0 : ℝ) / 2 ^ 20 ≠ 0 := fun h => Z0 i (by omega) (L.injective (by rw [e, h, zero_smul, map_zero]))
    exact ⟨_ * c⁻¹, mul_ne_zero n0 (inv_ne_zero c0), L.injective (by rw [e, map_smul, hc, smul_smul, inv_mul_cancel_right₀ c0])⟩
  obtain ⟨p, q, r, ⟨pq, pr, qr⟩, ca, cb', hc⟩ := has
  have a17 : C.a < 17 := by have := ap; simp only [apB, Bool.and_eq_true, Nat.blt_eq] at this; rw [← Da]; exact this.1.1.1.1.1.1.1.1.1.1.1.1.2
  have b17 : C.b < 17 := by have := ap; simp only [apB, Bool.and_eq_true, Nat.blt_eq] at this; rw [← Db]; exact this.1.1.1.1.1.1.1.1.1.1.1.2
  have Off0 := cfg.off a₀
  have sw : ∀ {v w : E}, ⟪v, w⟫_ℝ = 0 → ⟪w, v⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  have co_of : ∀ {v w a b : E}, v ≠ 0 → w ≠ 0 → a ≠ 0 → (∀ r : ℝ, b ≠ r • a) → ⟪v, a⟫_ℝ = 0 → ⟪v, b⟫_ℝ = 0 → ⟪w, a⟫_ℝ = 0 → ⟪w, b⟫_ℝ = 0 → Co v w :=
    fun v0 w0 a0 ab h1 h2 h3 h4 => by
      obtain ⟨r, hr⟩ := square a0 ab w0 v0 h3 h4 h1 h2
      exact ⟨r, fun e => v0 (by rw [hr, e, zero_smul]), hr⟩
  -- the three rays of the base
  have z17 : zz C.D u 17 = ((C.D.k1 : ℝ) / 2 ^ 20) • nor u (zz C.D u C.a) (zz C.D u C.b) := by
    simp only [zz, Da, Db, a17, b17, if_true]; norm_num
  have N17 : Co (Z 17) (y a₀ p) := by
    have o : ⟪Z 17, Z C.a⟫_ℝ = 0 ∧ ⟪Z 17, Z C.b⟫_ℝ = 0 := by
      rw [cfg.form, cfg.form, LZ, LZ, LZ, z17, form_smul, form_smul, (form_nor u _ _).1, (form_nor u _ _).2]; simp
    exact co_of (Z0 17 (by omega)) (Off0.ne p) (Z0 C.a (by omega)) ((old _ a17).np (old _ b17) (cfg.rays.np _ a17 _ b17 ab)) o.1 o.2
      (((Co.refl _).orth (old _ a17)).2 (sw ca)) (((Co.refl _).orth (old _ b17)).2 (sw cb'))
  let c' := if C.k = 3 then C.d else C.c
  have Dc' : C.D.c = c' := Dc
  have c'17 : c' < 17 := by simp only [c']; split_ifs <;> assumption
  have cc : con X (y a₀) q c' := by
    simp only [c']
    rcases hc with ⟨h, h1, -⟩ | ⟨h, h1, -⟩ | ⟨h, -, h1⟩
    · rw [if_neg (by omega)]; exact h1
    · rw [if_neg (by omega)]; exact h1
    · rw [if_pos h]; exact h1
  have z18 : zz C.D u 18 = ((C.D.k2 : ℝ) / 2 ^ 20) • nor u (zz C.D u 17) (zz C.D u c') := by
    simp only [zz, Da, Db, Dc', a17, b17, c'17, if_true]; norm_num
  have N18 : Co (Z 18) (y a₀ q) := by
    have o : ⟪Z 18, Z 17⟫_ℝ = 0 ∧ ⟪Z 18, Z c'⟫_ℝ = 0 := by
      rw [cfg.form, cfg.form, LZ, LZ, LZ, z18, form_smul, form_smul, (form_nor u _ _).1, (form_nor u _ _).2]; simp
    refine co_of (Z0 18 (by omega)) (Off0.ne q) (Z0 c' (by omega)) ((old _ c'17).np N17 (Off0.apart c' c'17 p)) o.2 o.1
      (((Co.refl _).orth (old _ c'17)).2 (sw cc)) (((Co.refl _).orth N17).2 (Off0.orth q p pq.symm))
  have z19 : zz C.D u 19 = ((C.D.k3 : ℝ) / 2 ^ 20) • nor u (zz C.D u 17) (zz C.D u 18) := by
    simp only [zz]; norm_num
  have ynp : ∀ {j k : Fin 3}, j ≠ k → ∀ r : ℝ, y a₀ k ≠ r • y a₀ j := fun {j k} jk r e => by
    have := Off0.orth j k jk
    rw [e, inner_smul_right] at this
    rcases mul_eq_zero.1 this with h | h
    · exact Off0.ne k (by rw [e, h, zero_smul])
    · exact Off0.ne j (inner_self_eq_zero.1 h)
  have N19 : Co (Z 19) (y a₀ r) := by
    have o : ⟪Z 19, Z 17⟫_ℝ = 0 ∧ ⟪Z 19, Z 18⟫_ℝ = 0 := by
      rw [cfg.form, cfg.form, LZ, LZ, LZ, z19, form_smul, form_smul, (form_nor u _ _).1, (form_nor u _ _).2]; simp
    exact co_of (Z0 19 (by omega)) (Off0.ne r) (Z0 17 (by omega)) (N17.np N18 (ynp pq)) o.1 o.2
      (((Co.refl _).orth N17).2 (Off0.orth r p pr.symm)) (((Co.refl _).orth N18).2 (Off0.orth r q qr.symm))
  -- the 20 rays
  have cl : ∀ i < 20, (i < 17) ∨ ∃ j, Co (Z i) (y a₀ j) ∧ ((i = 17 ∧ j = p) ∨ (i = 18 ∧ j = q) ∨ (i = 19 ∧ j = r)) := fun i hi => by
    by_cases h : i < 17
    · exact Or.inl h
    · obtain rfl | rfl | rfl : i = 17 ∨ i = 18 ∨ i = 19 := by omega
      exacts [Or.inr ⟨p, N17, by simp⟩, Or.inr ⟨q, N18, by simp⟩, Or.inr ⟨r, N19, by simp⟩]
  have flip : ∀ {v w : E}, v ≠ 0 → (∀ r : ℝ, w ≠ r • v) → w ≠ 0 → ∀ r : ℝ, v ≠ r • w := fun v0 h w0 r e => by
    have r0 : r ≠ 0 := fun h => v0 (by rw [e, h, zero_smul])
    exact h r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
  have RZ : Rays 20 Z := by
    refine ⟨Z0, fun i hi j hj ij => ?_⟩
    rcases cl i hi with h1 | ⟨m, h1, m1⟩ <;> rcases cl j hj with h2 | ⟨n, h2, n1⟩
    · exact (old i h1).np (old j h2) (cfg.rays.np i h1 j h2 ij)
    · exact (old i h1).np h2 (Off0.apart i h1 n)
    · exact h1.np (old j h2) (flip (cfg.rays.ne j h2) (Off0.apart j h2 m) (Off0.ne m))
    · refine h1.np h2 (ynp ?_)
      rintro rfl
      rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases n1 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        first | exact ij rfl | exact pq h | exact pr h | exact qr h | exact pq h.symm | exact pr h.symm | exact qr h.symm
  have OZ : ∀ a, a ≠ a₀ → Off 20 Z (y a) := fun a ha => by
    refine ⟨(cfg.off a).ne, (cfg.off a).orth, fun i hi j => ?_⟩
    rcases cl i hi with h1 | ⟨m, h1, -⟩
    · exact (old i h1).np (Co.refl _) ((cfg.off a).apart i h1 j)
    · exact h1.np (Co.refl _) (cfg.ap a₀ a ha.symm m j)
  have S : ∀ i < 20, ∀ k < 20, sure (C.ex pf) i k = true → ⟪Z i, Z k⟫_ℝ = 0 := by
    have E1 : ∀ e ∈ C.ex pf, ⟪Z e.1, Z e.2⟫_ℝ = 0 := by
      intro e he
      simp only [C2.ex, List.mem_append, List.mem_cons] at he
      rcases he with (rfl | rfl | rfl | rfl | rfl | he) | he
      · exact (N17.orth N18).2 (Off0.orth p q pq)
      · exact (N17.orth N19).2 (Off0.orth p r pr)
      · exact (N18.orth N19).2 (Off0.orth q r qr)
      · exact ((old _ a17).orth N17).2 ca
      · exact ((old _ b17).orth N17).2 cb'
      · split at he
        · rename_i hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
          exact ((old 15 (by omega)).orth (old 16 (by omega))).2 (hpf hp)
        · simp at he
      · rcases hc with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
        · simp only [h, Nat.beq_refl, if_true, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact ((old _ c17).orth N18).2 h1
          · exact ((old _ d17).orth N18).2 h2
        · simp only [h, Nat.beq_refl, if_true, List.mem_cons, List.not_mem_nil, or_false, show Nat.beq 1 2 = false from rfl, Bool.false_eq_true, if_false] at he
          rcases he with rfl | rfl
          · exact ((old _ c17).orth N18).2 h1
          · exact ((old _ d17).orth N19).2 h2
        · simp only [h, List.mem_cons, List.not_mem_nil, or_false, show Nat.beq 3 2 = false from rfl, show Nat.beq 3 1 = false from rfl, Bool.false_eq_true, if_false] at he
          rcases he with rfl | rfl
          · exact ((old _ c17).orth N17).2 h1
          · exact ((old _ d17).orth N18).2 h2
    intro i hi k hk h
    simp only [sure, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, List.any_eq_true, beqT] at h
    rcases h with ⟨h1, h2⟩ | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · obtain ⟨k17, o⟩ := cfg.adj i h1 k h2
      exact ((old i h1).orth (old k k17)).2 o
    · exact E1 e he
    · exact sw (E1 e he)
  -- the costs
  have cost : ∀ a, a ≠ a₀ → _ := fun a ha => row_cost (C := C) (z := y a) RZ (OZ a ha) nr S rd ix hh b1 b2 b3 dl hg (fun b hb p q r d c1 c2 hc => by
    obtain ⟨l1, l2, l3, l4⟩ := hbl b hb
    have tr : ∀ {i j}, i < 17 → con Z (y a) j i → con X (y a) j i := fun hi h => ((old _ hi).orth (Co.refl _)).1 h
    refine hban b hb a ha ⟨p, q, r, d, tr l1 c1, tr l2 c2, ?_⟩
    rcases hc with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
    · exact Or.inl ⟨h, tr l3 h1, tr l4 h2⟩
    · exact Or.inr (Or.inl ⟨h, tr l3 h1, tr l4 h2⟩)) (fun s => C.sel.getD s []) (fun s hs i hi => by
      have := selsB_ev sel s hs
      simp only [selB, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at this
      have := (this.1.1 i hi).1
      rw [zero_add] at this; exact this)
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc, all⟩ : ∃ a b c : Fin 4, a ≠ a₀ ∧ b ≠ a₀ ∧ c ≠ a₀ ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ d, d ≠ a₀ → d = a ∨ d = b ∨ d = c := by
    clear * -; revert a₀; decide
  have S1 := cost a ha; have S2 := cost b hb; have S3 := cost c hc'
  have tot := add_le_add (add_le_add S1 S2) S3
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at tot
  have low : digs C.A₁ C.sel.length + digs C.A₂ C.sel.length + digs C.A₃ C.sel.length ≤ C.t + C.t + C.t := by
    rw [digs_sum, digs_sum, digs_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine le_trans (Finset.sum_le_sum fun s hs => pat_cost (costB_ev cb s (Finset.mem_range.1 hs)) ?_) tot
    have hs := Finset.mem_range.1 hs
    have ok := selsB_ev sel s hs
    rw [zero_add] at ok
    simp only [selB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, mem_iff, beqT, Nat.blt_eq] at ok
    obtain ⟨⟨o1, o2⟩, o3⟩ := ok
    generalize C.sel.getD s [] = l at *
    obtain ⟨i0, j0, hi0, hj0, i17⟩ : ∃ i0 j0, i0 ∈ l ∧ Co (Z i0) (y a₀ j0) ∧ i0 < 20 := by
      rcases o3 with (h | h) | h
      exacts [⟨17, p, h, N17, by omega⟩, ⟨18, q, h, N18, by omega⟩, ⟨19, r, h, N19, by omega⟩]
    refine three_bases (O := fun a j b k => ⟪y a j, y b k⟫_ℝ = 0) (B := fun a j => ∃ i ∈ l, con Z (y a) j i)
      (fun a b ab j k j' k' h h' => one_contact (cfg.off a).ne (cfg.off b).ne (cfg.off a).orth (cfg.off b).orth (cfg.ap a b ab) h h')
      (fun a j b k h => sw h) hab hac hbc fun i j k => ?_
    by_contra no
    push Not at no
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := no
    refine hN ⟨l.filter fun i => decide (i < 17), fun d => if d = a then i else if d = b then j else if d = c then k else j0, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; simpa using (List.mem_filter.1 hi).2
    · have t17 : ∀ b ∈ tens, b.1 < 17 ∧ b.2.1 < 17 ∧ b.2.2 < 17 := by decide
      intro b hb
      obtain ⟨t1, t2, t3⟩ := t17 b hb
      rcases o2 b hb with (h | h) | h
      · exact Or.inl (List.mem_filter.2 ⟨h, by simpa using t1⟩)
      · exact Or.inr (Or.inl (List.mem_filter.2 ⟨h, by simpa using t2⟩))
      · exact Or.inr (Or.inr (List.mem_filter.2 ⟨h, by simpa using t3⟩))
    · intro i hi j hj ij o
      obtain ⟨hi, i17⟩ := List.mem_filter.1 hi; obtain ⟨hj, j17⟩ := List.mem_filter.1 hj
      have i17 : i < 17 := by simpa using i17
      have j17 : j < 17 := by simpa using j17
      exact (nr i (by omega) j (by omega)).ne (((o1 i hi).2 j hj).resolve_left ij) (((old i i17).orth (old j j17)).2 o)
    · intro m hm d o
      obtain ⟨hm, m17⟩ := List.mem_filter.1 hm
      have m17 : m < 17 := by simpa using m17
      have oZ : ∀ {w}, ⟪X m, w⟫_ℝ = 0 → ⟪Z m, w⟫_ℝ = 0 := fun h => ((old m m17).orth (Co.refl _)).2 h
      by_cases da : d = a
      · subst da; simp only [if_true] at o; exact n1 m hm (oZ o)
      by_cases db : d = b
      · subst db; simp only [da, if_false, if_true] at o; exact n2 m hm (oZ o)
      by_cases dc : d = c
      · subst dc; simp only [da, db, if_false, if_true] at o; exact n3 m hm (oZ o)
      · have d0 : d = a₀ := by by_contra h; rcases all d h with h | h | h <;> contradiction
        subst d0
        simp only [da, db, dc, if_false] at o
        have ne : m ≠ i0 := fun e => by
          subst e
          exact (old m m17).np hj0 ((cfg.off d).apart m m17 j0) 1 (one_smul _ _).symm
        exact (nr m (by omega) i0 i17).ne (((o1 m hm).2 i0 hi0).resolve_left ne) (((old m m17).orth hj0).2 o)
    · -- two loose bases
      have both : ∀ d e, d ≠ e → ∀ v w, (d = a ∧ v = i ∨ d = b ∧ v = j ∨ d = c ∧ v = k ∨ d = a₀ ∧ v = j0) → (e = a ∧ w = i ∨ e = b ∧ w = j ∨ e = c ∧ w = k ∨ e = a₀ ∧ w = j0) →
          ⟪y d v, y e w⟫_ℝ ≠ 0 := by
        have b0 : ∀ {d : Fin 4} {v}, (∀ m ∈ l, ¬con Z (y d) v m) → ⟪y a₀ j0, y d v⟫_ℝ ≠ 0 := fun h o => h i0 hi0 ((hj0.orth (Co.refl _)).2 o)
        have m1 := b0 n1; have m2 := b0 n2; have m3 := b0 n3
        rintro d e de v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          first | exact absurd rfl de | assumption | (intro o; have o := sw o; contradiction)
      have val : ∀ d, d = a ∧ (if d = a then i else if d = b then j else if d = c then k else j0) = i ∨ d = b ∧ (if d = a then i else if d = b then j else if d = c then k else j0) = j ∨
          d = c ∧ (if d = a then i else if d = b then j else if d = c then k else j0) = k ∨ d = a₀ ∧ (if d = a then i else if d = b then j else if d = c then k else j0) = j0 := fun d => by
        by_cases h0 : d = a₀
        · subst h0; simp [ha.symm, hb.symm, hc'.symm]
        · rcases all d h0 with rfl | rfl | rfl
          · simp
          · simp [hab.symm]
          · simp [hac.symm, hbc.symm]
      intro d e de
      exact both d e de _ _ (val d) (val e)
  omega

end FourLoose
