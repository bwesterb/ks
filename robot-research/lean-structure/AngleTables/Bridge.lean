import AngleTables.Prog

/-!
# From positions to sorted positions on the grid
-/

namespace AngleTables

open WeightedWinners Real
open Finset hiding fold
open TurnsHarmonic (F2 jc js Pairing)
open MarkedComparisons (pen rew gg)

/-! ### Moving integers -/

theorem PE.mv {n : ℕ} {T : ℤ → ℕ} (h : PE n T) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (k q : ℤ) : T (ε * k + n * q) = T k := by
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

theorem pe768 {T : ℤ → ℕ} {B : ℕ} (h : Tame T B) : PE 768 T := ⟨h.per, h.even⟩

theorem pe384 (H : List ℕ) : PE 384 (tab 384 H) :=
  ⟨fun k => tab_per 384 H k, fun k => by unfold tab fold; congr 1; omega⟩

theorem pe768_tab (H : List ℕ) : PE 768 (tab 768 H) :=
  ⟨fun k => tab_per 768 H k, fun k => by unfold tab fold; congr 1; omega⟩

theorem pe_double {T : ℤ → ℕ} (h : PE 384 T) : PE 768 T :=
  ⟨fun k => by have := h.mv (Or.inl rfl) k 2; rw [one_mul] at this; rw [← this]; congr 1, h.even⟩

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

theorem gsum_eq (D : Dat) (S : Sem) : ∀ (cs : List ℕ) (bt : ℕ), ∃ br : ℕ → Bool, ∀ (e : ℕ → ℤ) (d : ℕ),
    Sem.Gsum D S cs bt e d = ∑ i ∈ range cs.length, S.G D (cs.getD i 0) d (br i) (e i)
  | [], _ => ⟨fun _ => false, fun _ _ => by simp [Sem.Gsum]⟩
  | c :: cs, bt => by
      obtain ⟨br, h⟩ := gsum_eq D S cs (bt / 2)
      refine ⟨fun i => match i with | 0 => !Nat.beq (bt % 2) 0 | i + 1 => br i, fun e d => ?_⟩
      rw [Sem.Gsum, h, List.length_cons, sum_range_succ', add_comm]
      simp

theorem xs_eq (S : Sem) (z : Bool) (e : ℕ → ℤ) : ∀ o : List (ℕ × ℕ),
    S.Xs z e o = (o.map fun p => S.X (Sem.pe z e p.1 - Sem.pe z e p.2)).sum
  | [] => rfl
  | (i, j) :: o => by rw [Sem.Xs, xs_eq S z e o]; simp

theorem srt_of : ∀ (vs : List (ℕ × ℕ × ℕ)) (l : List ℕ) (δ : ℕ → ℝ),
    (∀ i < l.length, ∀ hi : i < vs.length, (vs[i].1 : ℝ) ≤ δ i ∧ δ i ≤ vs[i].2.1) →
    (∀ i, i + 1 < l.length → l.getD i 0 = l.getD (i + 1) 0 → δ i ≤ δ (i + 1)) → Srt vs l δ
  | _, [], _, _, _ => by unfold Srt; trivial
  | [], _ :: _, _, _, _ => trivial
  | v :: vs, c :: cs, δ, h, h' => by
      refine ⟨h 0 (by simp) (by simp), fun c' hc e => h' 0 ?_ ?_, srt_of vs cs _ (fun i hi hi' => ?_) fun i hi e => h' (i + 1) (by simpa using hi) (by simpa using e)⟩
      · cases cs with
        | nil => simp at hc
        | cons => simp
      · cases cs with
        | nil => simp at hc
        | cons => simp at hc; simp [e, hc]
      · exact h (i + 1) (by simpa using hi) (by simpa using hi')

/-! ### Mass -/

section
variable {κ : Type} [Fintype κ] {t : Task} {N : ℕ} {pt : ℕ → κ} {T : κ → ℤ → ℕ} {e : κ → ℤ} {e1 : ℕ → ℤ} {ε : ℤ}

theorem mass_le_L (hε : ε = 1 ∨ ε = -1) (hN : N = (if t.z then 1 else 0) + t.cs.length)
    (hpt : ∀ k, ∃ i < N, pt i = k) (hT : ∀ i < N, T (pt i) = t.sem.at' t.z t.cs i) (pT : ∀ k, PE 768 (T k))
    (he : ∀ i < N, ∃ w : ℤ, Sem.pe t.z e1 i = ε * e (pt i) + 768 * w) {d : ℤ} {d1 : ℕ} {q : ℤ}
    (hd : (d1 : ℤ) = ε * d + 384 * q) (hcen : t.cen = false → d = 0) :
    mass 768 T (tab 384 tL) d e ≤ t.sem.massL t.dat t.cs d1 e1 := by
  have pL := pe384 tL
  have pL' := pe_double pL
  have εε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  unfold mass Sem.massL
  rw [← sum_sgn (n := 768) (f := fun j : ℤ => (univ.sup fun k => T k (e k - j)) - min (tab 384 tL j) (tab 384 tL (d - j)))
    (fun j => ?_) hε]
  · refine sum_le_sum fun j _ => ?_
    refine tsub_le_tsub (Finset.sup_le fun k _ => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := hpt k
      obtain ⟨w, hw⟩ := he i hi
      refine le_trans (le_of_eq ?_) (at_le t.sem t.z t.cs e1 j (hN ▸ hi))
      rw [← hT i hi, hw, ← (pT (pt i)).mv (ε := -ε) (by rcases hε with rfl | rfl <;> simp) _ (-w)]
      congr 1; push_cast; linear_combination (j : ℤ) * εε
    · have e1' : tab 384 tL (ε * j) = tab 384 tL j := by
        have := pL.mv hε j 0; rwa [mul_zero, add_zero] at this
      have e2 : tab 384 tL (d - ε * j) = tab 384 tL (j - d1) := by
        rw [hd, ← pL.mv (ε := -ε) (by rcases hε with rfl | rfl <;> simp) (d - ε * j) (-q)]
        congr 1; push_cast; linear_combination (j : ℤ) * εε
      rw [e1', e2]
      unfold Sem.M
      by_cases hc : t.cen = true
      · rw [ite_eq_left (show t.dat.cen = true from hc)]; exact le_rfl
      · have hc : t.cen = false := by simpa using hc
        rw [ite_eq_right (show ¬ t.dat.cen = true by simp [Task.dat, hc])]
        refine le_min le_rfl (le_of_eq ?_)
        have : (d1 : ℤ) = 384 * q := by rw [hd, hcen hc]; ring
        show tab 384 tL (j : ℤ) = _
        rw [this, ← pL.mv (Or.inl rfl) (j : ℤ) (-q)]
        congr 1; push_cast; ring
  · congr 1
    · congr 1; funext k
      rw [← (pT k).per (e k - (j + (768 : ℕ)))]; congr 1; ring
    · rw [pL'.per, ← pL'.per (d - (j + (768 : ℕ)))]; congr 2; ring

end

/-- Without a second base the sum does not change when all blockers turn by a multiple of 90 degrees. -/
theorem massL_shift {t : Task} (hz : t.z = false) (hc : t.cen = false) (cs : List ℕ) (d : ℕ) (e1 : ℕ → ℤ) (q : ℤ) :
    t.sem.massL t.dat cs d (fun i => e1 i + 384 * q) = t.sem.massL t.dat cs d e1 := by
  have mx : ∀ (cs : List ℕ) (e : ℕ → ℤ) (j : ℤ), t.sem.mxl cs (fun i => e i + 384 * q) j = t.sem.mxl cs e (j + (-(384 * q))) := by
    intro cs
    induction cs with
    | nil => intros; rfl
    | cons c cs ih =>
      intro e j
      rw [Sem.mxl, Sem.mxl, ih (fun i => e (i + 1))]
      congr 2; ring
  have mp : ∀ (cs : List ℕ) (e : ℕ → ℤ) (j : ℤ), t.sem.mxl cs e (j + (768 : ℕ)) = t.sem.mxl cs e j := by
    intro cs
    induction cs with
    | nil => intros; rfl
    | cons c cs ih =>
      intro e j
      rw [Sem.mxl, Sem.mxl, ih]
      congr 1
      rw [show j + ((768 : ℕ) : ℤ) - e 0 = j - e 0 + (768 : ℕ) by ring]
      exact (pe768_tab _).per _
  have hM : ∀ j : ℤ, tab 384 tL (j + (-(384 * q))) = tab 384 tL j := fun j => by
    have := (pe384 tL).mv (Or.inl rfl) j (-q)
    rw [← this]; congr 1; push_cast; ring
  have key := sum_shift (n := 768) (f := fun j : ℤ => t.sem.mxl cs e1 j - tab 384 tL j) (fun j => by
    rw [mp, (pe_double (pe384 tL)).per]) (-(384 * q))
  have form : ∀ e, t.sem.massL t.dat cs d e = ∑ j ∈ range 768, (t.sem.mxl cs e j - tab 384 tL j) := fun e => by
    unfold Sem.massL Sem.M
    refine sum_congr rfl fun j _ => ?_
    rw [ite_eq_right (show ¬ t.dat.cen = true by simp [Task.dat, hc]), ite_eq_right (show ¬ t.dat.z = true by simp [Task.dat, hz]),
      Nat.zero_max]
    rfl
  rw [form, form, ← key]
  refine sum_congr rfl fun j _ => ?_
  rw [mx, hM]

/-! ### Pairs -/

theorem rew_lo (x : ℝ) : 1 - 2 * |cos x| ≤ gg |cos x| := le_max_right _ _

theorem pairs {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} {pt : ℕ → κ} (hi : ∀ i < N, ∀ j < N, pt i = pt j → i = j)
    {o : List (ℕ × ℕ)} (ho : okO N o = true) {a : ℝ} (θ : κ → ℝ) {ρ : κ → ℝ} {rs : List ℕ} (hr : ∀ i < N, ρ (pt i) = rs.getD i 0)
    (hr' : ∀ i, rs.getD i 0 ≤ 9000) :
    ∃ M : Finset (κ × κ), Pairing M ∧ PenOK a (fun k => θ k / hh 768)
      (-(∑ p ∈ M, max 0 (18000 * rew (θ p.1) (θ p.2) - ρ p.1 - ρ p.2)))
      fun _ e => ((o.map fun p => tab 768 tX (e (pt p.1) - e (pt p.2))).sum : ℝ) -
        ((o.map fun p => 768 * (18000 - rs.getD p.1 0 - rs.getD p.2 0)).sum : ℕ) / 768 := by
  rw [okO, Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨h1, h2⟩ := ho
  replace h1 : ∀ p ∈ o, p.1 < N ∧ p.2 < N ∧ p.1 ≠ p.2 := fun p hp => by
    have := List.all_eq_true.1 h1 p hp
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at this
    exact ⟨this.1.1, this.1.2, Nat.ne_of_beq_eq_false this.2⟩
  have hp := hh_pos (n := 768) (by norm_num)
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
  · have one : ∀ p ∈ (o.map f).toFinset, PenOK a (fun k => θ k / hh 768) (-(max 0 (18000 * rew (θ p.1) (θ p.2) - ρ p.1 - ρ p.2)))
        fun _ e => (tab 768 tX (e p.1 - e p.2) : ℝ) + (-(18000 - ρ p.1 - ρ p.2)) := fun p _ => by
      refine ((PenOK.two u_X p.1 p.2).add (PenOK.const (-(18000 - ρ p.1 - ρ p.2) : ℝ))).mono ?_
      have e : (θ p.1 / hh 768 - θ p.2 / hh 768) * hh 768 = θ p.1 - θ p.2 := by field_simp
      simp only [e]
      have a1 := le_max_right (0 : ℝ) (18000 * rew (θ p.1) (θ p.2) - ρ p.1 - ρ p.2)
      have a2 := rew_lo (θ p.1 - θ p.2)
      unfold rew at a1 ⊢; linarith
    have := PenOK.sum _ one
    rw [Finset.sum_neg_distrib] at this
    refine (congrArg (PenOK a _ _) ?_).mp this
    funext _ e
    rw [List.sum_toFinset (fun p : κ × κ => (tab 768 tX (e p.1 - e p.2) : ℝ) + (-(18000 - ρ p.1 - ρ p.2))) nd, List.map_map]
    clear this one nd dis h2
    induction o with
    | nil => simp
    | cons p o ih =>
      have ih := ih fun p hp => h1 p (by simp [hp])
      obtain ⟨b1, b2, -⟩ := h1 p (by simp)
      have c1 := hr' p.1
      have c2 := hr' p.2
      have c3 : ((18000 - rs.getD p.1 0 - rs.getD p.2 0 : ℕ) : ℝ) = 18000 - rs.getD p.1 0 - rs.getD p.2 0 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
      simp only [List.map_cons, List.sum_cons, Function.comp, f] at ih ⊢
      rw [ih, hr _ b1, hr _ b2]
      generalize (List.map (fun p => 768 * (18000 - rs.getD p.1 0 - rs.getD p.2 0)) o).sum = B
      generalize (List.map (fun p => tab 768 tX (e (pt p.1) - e (pt p.2))) o).sum = A
      rw [Nat.cast_add (768 * _) B, Nat.cast_mul, c3]
      push_cast; ring

/-- A mixture of two numbers below `C`: one of them is. -/
theorem mix_le {w : ℕ} (hw : w ≤ 4) {x y C : ℝ} (h : (w : ℝ) / 4 * x + ((4 - w : ℕ) : ℝ) / 4 * y ≤ C) : x ≤ C ∨ y ≤ C := by
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases w <;> norm_num at h <;> linarith

end AngleTables
