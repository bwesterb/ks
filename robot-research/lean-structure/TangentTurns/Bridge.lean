import TangentTurns.Prog

/-!
# From positions to sorted positions on the grid

Adapted from `TurnsHarmonic.Bridge`.
-/

namespace TangentTurns

open TurnsHarmonic

open WeightedWinners Real
open Finset hiding fold

/-! ### Moving integers -/

theorem PEmv {n : ℕ} {T : ℤ → ℕ} (h : PE n T) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (k q : ℤ) : T (ε * k + n * q) = T k := by
  have key : ∀ k q : ℤ, T (k + n * q) = T k := by
    intro k q
    induction q using Int.induction_on with
    | zero => simp
    | succ i ih => rw [← ih, ← h.per (k + n * i)]; congr 1; ring
    | pred i ih => rw [← ih, ← h.per (k + n * (-i - 1))]; congr 1; ring
  rw [key]
  rcases hε with rfl | rfl
  · rw [one_mul]
  · rw [show -1 * k = -k by ring, h.even]

theorem sum_sgn {n : ℕ} {f : ℤ → ℕ} (hf : ∀ j, f (j + n) = f j) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∑ j ∈ range n, f (ε * j) = ∑ j ∈ range n, f j := by
  rcases hε with rfl | rfl
  · simp
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [← Finset.sum_range_reflect]
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.1 hj
      rw [← hf]; congr 1; push_cast [Nat.cast_sub (show j ≤ n by omega)]; omega
    · congr 1; simp

theorem pe384 {T : ℤ → ℕ} {B : ℕ} (h : Tame T B) : PE 384 T := ⟨h.per, h.even⟩

theorem pe192 (H : List ℕ) : PE 192 (tab 192 H) :=
  ⟨fun k => tab_per 192 H k, fun k => by unfold tab fold; congr 1; omega⟩

theorem pe384_tab (H : List ℕ) : PE 384 (tab 384 H) :=
  ⟨fun k => tab_per 384 H k, fun k => by unfold tab fold; congr 1; omega⟩

theorem pe_double {T : ℤ → ℕ} (h : PE 192 T) : PE 384 T :=
  ⟨fun k => by have := PEmv h (Or.inl rfl) k 2; rw [one_mul] at this; rw [← this]; congr 1, h.even⟩

/-! ### The sums of the checker -/

/-- The table of the point number `i`. -/
def Sem.at' (S : Sem) (z : Bool) (cs : List ℕ) (i : ℕ) : ℤ → ℕ :=
  if z then (match i with | 0 => S.T0 | i + 1 => S.T (cs.getD i 0)) else S.T (cs.getD i 0)

theorem mxl_ge (S : Sem) : ∀ (cs : List ℕ) (e : ℕ → ℤ) (j : ℤ), ∀ i < cs.length, S.T (cs.getD i 0) (j - e i) ≤ S.mxl cs e j
  | [], _, _, i, hi => by simp at hi
  | c :: cs, e, j, i, hi => by
      rw [Sem.mxl]
      cases i with
      | zero => exact le_max_left _ _
      | succ i => exact (mxl_ge S cs (fun i => e (i + 1)) j i (by simpa using hi)).trans (le_max_right _ _)

theorem at_le (S : Sem) (z : Bool) (cs : List ℕ) (e : ℕ → ℤ) (j : ℤ) {i : ℕ} (hi : i < (if z then 1 else 0) + cs.length) :
    S.at' z cs i (j - Sem.pe z e i) ≤ max (if z then S.T0 j else 0) (S.mxl cs e j) := by
  cases z with
  | false => exact (mxl_ge S cs e j i (by simpa using hi)).trans (le_max_right _ _)
  | true =>
    cases i with
    | zero => refine le_trans (le_of_eq ?_) (le_max_left _ _); simp [Sem.at', Sem.pe]
    | succ i => exact (mxl_ge S cs e j i (by simp at hi; omega)).trans (le_max_right _ _)

theorem gains_eq (D : Dat) (S : Sem) : ∀ (cs : List ℕ) (bt : ℕ), ∃ br : ℕ → Bool, ∀ (e : ℕ → ℤ) (d : ℕ),
    Sem.Gsum D S cs bt e d = ∑ i ∈ range cs.length, S.G D (cs.getD i 0) d (br i) (e i)
  | [], _ => ⟨fun _ => false, fun _ _ => by simp [Sem.Gsum]⟩
  | c :: cs, bt => by
      obtain ⟨br, h⟩ := gains_eq D S cs (bt / 2)
      refine ⟨fun i => match i with | 0 => !Nat.beq (bt % 2) 0 | i + 1 => br i, fun e d => ?_⟩
      rw [Sem.Gsum, h, List.length_cons, sum_range_succ', add_comm]
      simp

theorem xs_eq (S : Sem) (z : Bool) (e : ℕ → ℤ) : ∀ o : List (ℕ × ℕ),
    S.Xs z e o = (o.map fun p => S.X (Sem.pe z e p.1 - Sem.pe z e p.2)).sum
  | [] => rfl
  | (i, j) :: o => by rw [Sem.Xs, xs_eq S z e o]; simp

theorem srt_of : ∀ (l : List ℕ) (δ : ℕ → ℝ), (∀ i < l.length, δ i < 384) →
    (∀ i, i + 1 < l.length → l.getD i 0 = l.getD (i + 1) 0 → δ i ≤ δ (i + 1)) → Srt l δ
  | [], _, _, _ => trivial
  | [_], _, h, _ => h 0 (by simp)
  | c :: c' :: l, δ, h, h' => ⟨h 0 (by simp), fun e => h' 0 (by simp) (by simpa using e),
      srt_of (c' :: l) _ (fun i hi => h (i + 1) (by simpa using hi)) fun i hi e => h' (i + 1) (by simpa using hi) (by simpa using e)⟩

/-! ### Mass -/

section
variable {κ : Type} [Fintype κ] {t : Task} {N : ℕ} {pt : ℕ → κ} {T : κ → ℤ → ℕ} {e : κ → ℤ} {e1 : ℕ → ℤ} {ε : ℤ}

theorem mass_le_L (hε : ε = 1 ∨ ε = -1) (hN : N = (if t.z then 1 else 0) + t.cs.length)
    (hpt : ∀ k, ∃ i < N, pt i = k) (hT : ∀ i < N, T (pt i) = t.sem.at' t.z t.cs i) (pT : ∀ k, PE 384 (T k))
    (he : ∀ i < N, ∃ w : ℤ, Sem.pe t.z e1 i = ε * e (pt i) + 384 * w) {d : ℤ} {d1 : ℕ} {q : ℤ}
    (hd : (d1 : ℤ) = ε * d + 192 * q) (hcen : t.cen = false → d = 0) :
    mass 384 T (tab 192 tL) d e ≤ t.sem.massL t.dat t.cs d1 e1 := by
  have pL := pe192 tL
  have pL' := pe_double pL
  have εε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  unfold mass Sem.massL
  rw [← sum_sgn (n := 384) (f := fun j : ℤ => (univ.sup fun k => T k (e k - j)) - min (tab 192 tL j) (tab 192 tL (d - j)))
    (fun j => ?_) hε]
  · refine sum_le_sum fun j _ => ?_
    refine tsub_le_tsub (Finset.sup_le fun k _ => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := hpt k
      obtain ⟨w, hw⟩ := he i hi
      refine le_trans (le_of_eq ?_) (at_le t.sem t.z t.cs e1 j (hN ▸ hi))
      rw [← hT i hi, hw, ← PEmv (pT (pt i)) (ε := -ε) (by rcases hε with rfl | rfl <;> simp) _ (-w)]
      congr 1; push_cast; linear_combination (j : ℤ) * εε
    · have e1' : tab 192 tL (ε * j) = tab 192 tL j := by
        have := PEmv pL hε j 0; rwa [mul_zero, add_zero] at this
      have e2 : tab 192 tL (d - ε * j) = tab 192 tL (j - d1) := by
        rw [hd, ← PEmv pL (ε := -ε) (by rcases hε with rfl | rfl <;> simp) (d - ε * j) (-q)]
        congr 1; push_cast; linear_combination (j : ℤ) * εε
      rw [e1', e2]
      unfold Sem.M
      by_cases hc : t.cen = true
      · rw [ite_eq_left (show t.dat.cen = true from hc)]; exact le_rfl
      · have hc : t.cen = false := by simpa using hc
        rw [ite_eq_right (show ¬ t.dat.cen = true by simp [Task.dat, hc])]
        refine le_min le_rfl (le_of_eq ?_)
        have : (d1 : ℤ) = 192 * q := by rw [hd, hcen hc]; ring
        show tab 192 tL (j : ℤ) = _
        rw [this, ← PEmv pL (Or.inl rfl) (j : ℤ) (-q)]
        congr 1; push_cast; ring
  · congr 1
    · congr 1; funext k
      rw [← (pT k).per (e k - (j + (384 : ℕ)))]; congr 1; ring
    · rw [pL'.per, ← pL'.per (d - (j + (384 : ℕ)))]; congr 2; ring

end

/-! ### Pairs -/

/-- A matching of the points below `N`. -/
def okO (N : ℕ) (o : List (ℕ × ℕ)) : Bool :=
  (o.all fun p => Nat.blt p.1 N && Nat.blt p.2 N && !Nat.beq p.1 p.2) &&
    decide (o.Pairwise fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)

theorem pairs {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} {pt : ℕ → κ} (hi : ∀ i < N, ∀ j < N, pt i = pt j → i = j)
    {o : List (ℕ × ℕ)} (ho : okO N o = true) {a : ℝ} (θ : κ → ℝ) :
    ∃ M : Finset (κ × κ), Pairing M ∧ PenOK a (fun k => θ k / hh 384) (-(18000 * ∑ p ∈ M, rew (θ p.1) (θ p.2)))
      fun _ e => ((o.map fun p => tab 384 tW (e (pt p.1) - e (pt p.2))).sum : ℝ) - 18000 * o.length := by
  rw [okO, Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨h1, h2⟩ := ho
  have h1 : ∀ p ∈ o, p.1 < N ∧ p.2 < N ∧ p.1 ≠ p.2 := fun p hp => by
    have := List.all_eq_true.1 h1 p hp
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at this
    exact ⟨this.1.1, this.1.2, Nat.ne_of_beq_eq_false this.2⟩
  have hp := hh_pos (n := 384) (by norm_num)
  let f : ℕ × ℕ → κ × κ := fun p => (pt p.1, pt p.2)
  have dis : ∀ p ∈ o, ∀ q ∈ o, p ≠ q → (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := fun p hp q hq hne => by
    have : Std.Symm fun p q : ℕ × ℕ => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 :=
      ⟨fun p q h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩⟩
    exact h2.forall hp hq hne
  have nd : (o.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine h2.imp_of_mem fun {p q} hp hq h he => h.1 (hi _ (h1 p hp).1 _ (h1 q hq).1 (congrArg Prod.fst he))
  refine ⟨(o.map f).toFinset, ⟨fun p hp => ?_, fun p hp q hq hne => ?_⟩, ?_⟩
  · obtain ⟨p, hpo, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
    exact fun h => (h1 p hpo).2.2 (hi _ (h1 p hpo).1 _ (h1 p hpo).2.1 h)
  · obtain ⟨p, hpo, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
    obtain ⟨q, hqo, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hq)
    have d := dis p hpo q hqo fun h => hne (h ▸ rfl)
    exact ⟨fun h => d.1 (hi _ (h1 p hpo).1 _ (h1 q hqo).1 h), fun h => d.2.1 (hi _ (h1 p hpo).1 _ (h1 q hqo).2.1 h),
      fun h => d.2.2.1 (hi _ (h1 p hpo).2.1 _ (h1 q hqo).1 h), fun h => d.2.2.2 (hi _ (h1 p hpo).2.1 _ (h1 q hqo).2.1 h)⟩
  · have one : ∀ p ∈ (o.map f).toFinset, PenOK a (fun k => θ k / hh 384) (-(18000 * rew (θ p.1) (θ p.2)))
        fun _ e => (tab 384 tW (e p.1 - e p.2) : ℝ) + (-18000) := fun p _ => by
      refine ((PenOK.two u_X p.1 p.2).add (PenOK.const (-18000 : ℝ))).mono ?_
      have e : (θ p.1 / hh 384 - θ p.2 / hh 384) * hh 384 = θ p.1 - θ p.2 := by field_simp
      simp only [e]
      have := le_max_right (0 : ℝ) (1 - 2 * |cos (θ p.1 - θ p.2)|)
      unfold rew gg; linarith
    have := PenOK.sum _ one
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at this
    refine (congrArg (PenOK a _ _) ?_).mp this
    funext _ e
    rw [List.sum_toFinset (fun p : κ × κ => (tab 384 tW (e p.1 - e p.2) : ℝ) + (-18000)) nd, List.map_map]
    clear this one nd dis h1 h2
    induction o with
    | nil => simp
    | cons p o ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp, f] at ih ⊢; rw [ih (by rw [List.all_cons, Bool.and_eq_true] at h1; exact h1.2)]; push_cast; ring

end TangentTurns
