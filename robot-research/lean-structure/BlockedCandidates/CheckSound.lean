import BlockedCandidates.Check

/-! # What the degree check proves -/

namespace BlockedCandidates

open ElevenThrough28 (deg dec gr)

lemma zm_ge : ∀ (as bs : List ℕ) (i : ℕ), i < as.length → i < bs.length → as.getD i 0 + bs.getD i 0 ≤ zm as bs
  | [], _, i, h, _ => by simp at h
  | _ :: _, [], i, _, h => by simp at h
  | a :: as, b :: bs, 0, _, _ => by simp [zm]
  | a :: as, b :: bs, i + 1, h, h' => by
    have := zm_ge as bs i (by simpa using h) (by simpa using h')
    simp only [List.getD_cons_succ, zm]; exact this.trans (le_max_right _ _)

lemma zn_le : ∀ (as bs : List ℕ) (i : ℕ), i < as.length → i < bs.length → zn as bs ≤ as.getD i 0 + bs.getD i 0
  | [], _, i, h, _ => by simp at h
  | _ :: _, [], i, _, h => by simp at h
  | a :: as, b :: bs, 0, _, _ => by simp [zn]
  | a :: as, b :: bs, i + 1, h, h' => by
    have := zn_le as bs i (by simpa using h) (by simpa using h')
    simp only [List.getD_cons_succ, zn]; exact (min_le_right _ _).trans this

lemma sc_length (z : List ℕ → List ℕ → ℕ) (g : List ℕ) : ∀ os r, (sc z g os r).length = os.length
  | [], _ => rfl
  | o :: os, r => by simp [sc, sc_length z g os]

lemma sc_get (z : List ℕ → List ℕ → ℕ) (g : List ℕ) : ∀ (os r : List ℕ) (k : ℕ), k < os.length →
    (sc z g os r).getD k 0 = z ((os.take (k + 1)).reverse ++ r) g
  | [], _, k, h => by simp at h
  | o :: os, r, 0, _ => by simp [sc]
  | o :: os, r, k + 1, h => by
    rw [sc, List.getD_cons_succ, sc_get z g os (o :: r) k (by simpa using h)]; simp

lemma rev_get (os : List ℕ) {k m : ℕ} (hk : k < os.length) (hm : m ≤ k) : ((os.take (k + 1)).reverse ++ []).getD m 0 = os.getD (k - m) 0 := by
  have l : (os.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
  rw [List.append_nil, List.getD_eq_getElem _ _ (by rw [List.length_reverse, l]; omega), List.getD_eq_getElem _ _ (by omega), List.getElem_reverse,
    List.getElem_take]
  congr 1; omega

lemma maxT_length (N : ℕ) : ∀ gs, (maxT N gs).length = N + 1
  | [] => by simp [maxT]
  | g :: gs => by rw [maxT, sc_length, maxT_length N gs]
lemma minT_length (N : ℕ) : ∀ gs, (minT N gs).length = N + 1
  | [] => by simp [minT]
  | g :: gs => by rw [minT, sc_length, minT_length N gs]

/-- **The largest sums.** -/
theorem maxT_sound (N : ℕ) (G : ℕ → List ℕ) (m : ℕ → ℕ) : ∀ es : List ℕ, (∀ c ∈ es, m c < (G c).length) → (es.map m).sum ≤ N →
    (es.map fun c => (G c).getD (m c) 0).sum ≤ (maxT N (es.map G)).getD (es.map m).sum 0
  | [], _, _ => by simp
  | c :: es, h, hN => by
    simp only [List.map_cons, List.sum_cons] at hN ⊢
    have ih := maxT_sound N G m es (fun a ha => h a (List.mem_cons_of_mem _ ha)) (by omega)
    have lt : m c + (es.map m).sum < (maxT N (es.map G)).length := by rw [maxT_length]; omega
    rw [maxT, sc_get _ _ _ _ _ lt]
    refine le_trans ?_ (zm_ge _ _ (m c) (by simp; omega) (h c (by simp)))
    rw [rev_get _ lt (by omega), Nat.add_sub_cancel_left]; omega

/-- **The smallest sums.** -/
theorem minT_sound (N : ℕ) (G : ℕ → List ℕ) (m : ℕ → ℕ) : ∀ es : List ℕ, (∀ c ∈ es, m c < (G c).length) → (es.map m).sum ≤ N →
    (minT N (es.map G)).getD (es.map m).sum 0 ≤ (es.map fun c => (G c).getD (m c) 0).sum
  | [], _, _ => by simp [minT]
  | c :: es, h, hN => by
    simp only [List.map_cons, List.sum_cons] at hN ⊢
    have ih := minT_sound N G m es (fun a ha => h a (List.mem_cons_of_mem _ ha)) (by omega)
    have lt : m c + (es.map m).sum < (minT N (es.map G)).length := by rw [minT_length]; omega
    rw [minT, sc_get _ _ _ _ _ lt]
    refine (zn_le _ _ (m c) (by simp; omega) (h c (by simp))).trans ?_
    rw [rev_get _ lt (by omega), Nat.add_sub_cancel_left]; omega

lemma range_get (N : ℕ) (f : ℕ → ℕ) {m : ℕ} (h : m ≤ N) : ((List.range (N + 1)).map f).getD m 0 = f m := by
  rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp

/-- The value of a centre in (5). -/
def v3 (P : Prm) (es : List ℕ) (c m : ℕ) : ℕ :=
  max (P.price (ca es c) (cb es c) m) (if m = 0 then 0 else P.price (ca es c) (cb es c) (m - 1) + 155524 + if ca es c = 2 then 0 else 60000)

/-- The saving of the base `i` with `k` private rays with `m = 1`. -/
def sve (P : Prm) (es : List ℕ) (b : Bool) (i k : ℕ) : ℕ := P.sv b (deg es i) (lmin (nbd es i)) (lmax (nbd es i)) k

lemma sum_map_le {l : List ℕ} {f g : ℕ → ℕ} (h : ∀ c ∈ l, f c ≤ g c) : (l.map f).sum ≤ (l.map g).sum := List.sum_le_sum h

lemma sum_map_add' (l : List ℕ) (f g : ℕ → ℕ) : (l.map fun c => f c + g c).sum = (l.map f).sum + (l.map g).sum := List.sum_map_add

lemma le_sum_map {l : List ℕ} {f : ℕ → ℕ} {c : ℕ} (h : c ∈ l) : f c ≤ (l.map f).sum := List.single_le_sum (by simp) _ (List.mem_map_of_mem h)

/-- **Soundness.**  `m c` the extra neighbours of the centre `c`, `K i` the private rays with `m = 1` in the base `i` (`i = 11` the loose base). -/
theorem chkS_sound {skip : ℕ → ℕ → Bool} {P : Prm} {n E : ℕ} {es : List ℕ} (h : chkS skip P n E es = true) (m K : ℕ → ℕ) {H d p1 : ℕ} (hlo : ∀ c ∈ es, lo es c ≤ m c)
    (hd : d + (es.map m).sum = 2 * E) (hp : n - es.length + H ≤ d) (h1 : p1 + d = 2 * (n - es.length) + H) (hp1 : p1 ≤ n - es.length)
    (hK : ∀ i ∈ List.range 12, K i ≤ 3 - deg es i) (sK : ((List.range 12).map K).sum = p1)
    (I1 : 10 ^ 7 + 129284 * H + ((List.range 12).map fun i => sve P es false i (K i)).sum ≤
      155524 * d + (es.map fun c => P.price (ca es c) (cb es c) (m c)).sum)
    (I2 : 25 * 10 ^ 7 + 63500 * H + 17 * ((List.range 12).map fun i => sve P es true i (K i)).sum + 8 * P.reb * (es.map fun c => if ca es c = 2 then min (m c) 2 else 0).sum ≤
      25 * 145450 * d + 17 * (es.map fun c => P.price (ca es c) (cb es c) (m c)).sum +
        8 * (446582 * (es.map m).sum + 122963 * (es.map fun c => ca es c + cb es c).sum) + 25 * 46429 * evens es)
    (I5 : P.five = true → H = 0 → p1 = 3 → (∃ i ∈ List.range 12, K i = 3) → 10 ^ 7 + 155524 * 6 ≤ (es.map fun c => v3 P es c (m c)).sum + 155524 * d + 490000) :
    skip (es.map m).sum H = true := by
  by_contra hs
  unfold chkS at h
  simp only at h
  set p := n - es.length with hpdef
  set M0 := (es.map (lo es)).sum with hM0
  set N := 2 * E - p - M0 with hN
  set M := (es.map m).sum with hM
  have e0 : (es.map fun c => m c - lo es c).sum + M0 = M := by
    rw [hM0, hM, ← sum_map_add']
    congr 1; exact List.map_congr_left fun c hc => Nat.sub_add_cancel (hlo c hc)
  set k := (es.map fun c => m c - lo es c).sum with hk
  have kN : k ≤ N := by omega
  rw [List.all_eq_true] at h
  have h := h k (List.mem_range.2 (by omega))
  rw [List.all_eq_true] at h
  have h := h H (List.mem_range.2 (by omega))
  have ed : 2 * E - (k + M0) = d := by omega
  have e1 : 2 * p + H - d = p1 := by omega
  rw [ed, e1, e0, Bool.eq_false_iff.2 hs, Bool.or_false] at h
  have ml : ∀ c ∈ es, m c - lo es c ≤ N := fun c hc => (le_sum_map (f := fun c => m c - lo es c) hc).trans kN
  have back : ∀ c ∈ es, m c - lo es c + lo es c = m c := fun c hc => Nat.sub_add_cancel (hlo c hc)
  have t1 := maxT_sound N (g1 P es N) (fun c => m c - lo es c) es (fun c hc => by simp [g1]; have := ml c hc; omega) kN
  have t2 := maxT_sound N (g2 P es N) (fun c => m c - lo es c) es (fun c hc => by simp [g2]; have := ml c hc; omega) kN
  have t3 := maxT_sound N (g3 P es N) (fun c => m c - lo es c) es (fun c hc => by simp [g3]; have := ml c hc; omega) kN
  have u1 : (es.map fun c => (g1 P es N c).getD (m c - lo es c) 0) = es.map fun c => P.price (ca es c) (cb es c) (m c) :=
    List.map_congr_left fun c hc => by unfold g1; rw [range_get _ _ (ml c hc), back c hc]
  have u2 : (es.map fun c => (g2 P es N c).getD (m c - lo es c) 0) =
      es.map fun c => 17 * P.price (ca es c) (cb es c) (m c) - if ca es c = 2 then 8 * P.reb * min (m c) 2 else 0 :=
    List.map_congr_left fun c hc => by unfold g2; rw [range_get _ _ (ml c hc), back c hc]
  have u3 : (es.map fun c => (g3 P es N c).getD (m c - lo es c) 0) = es.map fun c => v3 P es c (m c) :=
    List.map_congr_left fun c hc => by unfold g3; rw [range_get _ _ (ml c hc), back c hc]; rfl
  rw [u1, ← hk] at t1; rw [u2, ← hk] at t2; rw [u3, ← hk] at t3
  have t2' : 17 * (es.map fun c => P.price (ca es c) (cb es c) (m c)).sum ≤
      (es.map fun c => 17 * P.price (ca es c) (cb es c) (m c) - if ca es c = 2 then 8 * P.reb * min (m c) 2 else 0).sum +
        8 * P.reb * (es.map fun c => if ca es c = 2 then min (m c) 2 else 0).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← sum_map_add']
    refine sum_map_le fun c _ => ?_
    split_ifs <;> omega
  have sv := fun b => minT_sound p (sl P es b 3) K (List.range 12) (fun i hi => by simp [sl]; have := hK i hi; omega) (by omega)
  have w : ∀ b, ((List.range 12).map fun i => (sl P es b 3 i).getD (K i) 0) = (List.range 12).map fun i => sve P es b i (K i) := fun b =>
    List.map_congr_left fun i hi => by unfold sl; rw [range_get _ _ (by have := hK i hi; omega)]; rfl
  have s1 := sv false
  have s2 := sv true
  rw [w, sK] at s1 s2
  simp only [Bool.or_eq_true, Nat.blt_eq, cell, Bool.and_eq_true, Nat.beq_eq] at h
  generalize (es.map fun c => P.price (ca es c) (cb es c) (m c)).sum = W1 at *
  generalize (es.map fun c => 17 * P.price (ca es c) (cb es c) (m c) - if ca es c = 2 then 8 * P.reb * min (m c) 2 else 0).sum = W2 at *
  generalize 8 * P.reb * (es.map fun c => if ca es c = 2 then min (m c) 2 else 0).sum = W4 at *
  generalize (es.map fun c => v3 P es c (m c)).sum = W3 at *
  generalize (es.map fun c => ca es c + cb es c).sum = Z at *
  rcases h with (h | h) | ((h | h) | h) | ⟨⟨⟨⟨h5, rfl⟩, rfl⟩, h⟩, h'⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  by_cases c3 : ∃ i ∈ List.range 12, K i = 3
  · have := I5 h5 rfl rfl c3; omega
  · push Not at c3
    have sv := fun b => minT_sound p (sl P es b 2) K (List.range 12) (fun i hi => by simp [sl]; have := hK i hi; have := c3 i hi; omega) (by omega)
    have w : ∀ b, ((List.range 12).map fun i => (sl P es b 2 i).getD (K i) 0) = (List.range 12).map fun i => sve P es b i (K i) := fun b =>
      List.map_congr_left fun i hi => by unfold sl; rw [range_get _ _ (by have := hK i hi; have := c3 i hi; omega)]; rfl
    have s1' := sv false
    have s2' := sv true
    rw [w, sK] at s1' s2'
    omega

end BlockedCandidates
