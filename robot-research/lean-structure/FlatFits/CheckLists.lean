import FlatFits.Check
import FlatFits.System

/-!
# Checking whole lists of systems; checking that a system contains an obstruction
-/

open TriangleRules SimpleGraph

namespace FlatFits

/-- Whole numbers as natural numbers: `0, -1, 1, -2, 2, …` are written `0, 1, 2, 3, 4, …`. -/
def zz (a : ℕ) : ℤ := bif a % 2 == 0 then Int.ofNat (a / 2) else Int.negSucc (a / 2)

/-- Three numbers per ray. -/
def decode : List ℕ → List (ℤ × ℤ × ℤ)
  | a :: b :: c :: r => (zz a, zz b, zz c) :: decode r
  | _ => []

/-- Placement check for one system on `n` rays. -/
def checkOne (n : ℕ) (ts : List (ℕ × ℕ × ℕ)) (p : List ℕ) : Bool :=
  (decode p).length == n && (checkFlat n ts && check intOps ts (decode p))

/-- Placement check for a list of systems on `n` rays, one placement for each. -/
def checkAll (n : ℕ) : List (List (ℕ × ℕ × ℕ)) → List (List ℕ) → Bool
  | [], [] => true
  | t :: ts, p :: ps => checkOne n t p && checkAll n ts ps
  | _, _ => false

theorem checkOne_sound {n : ℕ} [NeZero n] {ts : List (ℕ × ℕ × ℕ)} {p : List ℕ}
    (h : checkOne n ts p = true) :
    Flat (triples n ts) ∧ ∃ x : Fin n → E, Faithful x (triples n ts) := by
  simp only [checkOne, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hn, hf, hc⟩ := h
  subst hn
  have ht : checkTriples (decode p).length ts = true := by
    simp only [check, Bool.and_eq_true] at hc; exact hc.1.2
  exact ⟨checkFlat_sound ht hf, _, check_sound intReads hc⟩

theorem checkAll_sound {n : ℕ} [NeZero n] : ∀ {Ts : List (List (ℕ × ℕ × ℕ))} {Ps : List (List ℕ)},
    checkAll n Ts Ps = true → ∀ ts ∈ Ts,
      Flat (triples n ts) ∧ ∃ x : Fin n → E, Faithful x (triples n ts)
  | [], _, _, ts, h => absurd h (by simp)
  | t :: Ts, [], h, _, _ => absurd h (by simp [checkAll])
  | t :: Ts, p :: Ps, h, ts, hts => by
    simp only [checkAll, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hts with rfl | hts
    · exact checkOne_sound h.1
    · exact checkAll_sound h.2 ts hts

/-- A long list checked in pieces of `k` systems each (so that no kernel run is long). -/
theorem checkAll_pieces {n : ℕ} [NeZero n] {Ts : List (List (ℕ × ℕ × ℕ))} {Ps : List (List ℕ)}
    (k m : ℕ) (hk : 0 < k) (hl : Ts.length ≤ k * m)
    (h : ∀ j < m, checkAll n ((Ts.drop (k * j)).take k) ((Ps.drop (k * j)).take k) = true) :
    ∀ ts ∈ Ts, Flat (triples n ts) ∧ ∃ x : Fin n → E, Faithful x (triples n ts) := by
  intro ts hts
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hts
  have hj : i / k < m := (Nat.div_lt_iff_lt_mul hk).2 (by rw [mul_comm]; omega)
  refine checkAll_sound (h _ hj) _ (List.mem_iff_getElem.2 ⟨i % k, ?_, ?_⟩)
  · rw [List.length_take, List.length_drop]
    have := Nat.div_add_mod i k
    have := Nat.mod_lt i hk
    omega
  · rw [List.getElem_take, List.getElem_drop]
    congr 1; exact Nat.div_add_mod i k

/-! ### Obstructions in a listed system -/

/-- The number is in the triple. -/
def inTri (i : ℕ) (t : ℕ × ℕ × ℕ) : Bool := t.1 == i || (t.2.1 == i || t.2.2 == i)

/-- The triples share a number. -/
def meet (s t : ℕ × ℕ × ℕ) : Bool := inTri s.1 t || (inTri s.2.1 t || inTri s.2.2 t)

/-- Some number of the first triple is not in the second. -/
def differ (s t : ℕ × ℕ × ℕ) : Bool := !(inTri s.1 t && (inTri s.2.1 t && inTri s.2.2 t))

/-- `bs` lists bases of `ts` that form the graph with edges `L` (further edges allowed). -/
def checkCopy (m n : ℕ) (L : List (ℕ × ℕ)) (ts bs : List (ℕ × ℕ × ℕ)) : Bool :=
  bs.length == m && (checkTriples n ts && (bs.all (fun b => ts.contains b) &&
    ((List.range m).all (fun i => (List.range m).all fun j =>
      i == j || differ (bs.getD i (0, 0, 0)) (bs.getD j (0, 0, 0))) &&
    L.all fun e => meet (bs.getD e.1 (0, 0, 0)) (bs.getD e.2 (0, 0, 0)))))

theorem checkCopy_sound {m n : ℕ} [NeZero n] {L : List (ℕ × ℕ)} {ts bs : List (ℕ × ℕ × ℕ)}
    (h : checkCopy m n L ts bs = true) : graphOf m L ⊑ baseGraph (triples n ts) := by
  simp only [checkCopy, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
    List.mem_range, Bool.or_eq_true] at h
  obtain ⟨hm, ht, hb, hd, he⟩ := h
  have mem : ∀ i : Fin m, bs.getD i (0, 0, 0) ∈ ts := by
    intro i
    have hi : i.val < bs.length := by rw [hm]; exact i.2
    have e : bs.getD i (0, 0, 0) = bs[i.val] := by simp [List.getD, hi]
    rw [e]; exact hb _ (List.getElem_mem hi)
  have hin : ∀ (i : ℕ) (t), t ∈ ts → i < n → (inTri i t = true ↔ Fin.ofNat n i ∈ tri n t) := by
    intro i t htt hi
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := checkTriples_spec ht t htt
    rw [mem_tri h1 h2 h3]
    simp [inTri, Nat.mod_eq_of_lt hi]
  let f : Fin m → {t // t ∈ triples n ts} := fun i =>
    ⟨tri n (bs.getD i (0, 0, 0)), mem_triples.2 ⟨_, mem i, rfl⟩⟩
  have inj : Function.Injective f := by
    intro i j e
    by_contra hij
    have e := congrArg Subtype.val e
    simp only [f] at e
    have := (hd i i.2 j j.2).resolve_left (fun q => hij (Fin.ext q))
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := checkTriples_spec ht _ (mem i)
    simp only [differ, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true] at this
    refine this ⟨(hin _ _ (mem j) h1).2 ?_, (hin _ _ (mem j) h2).2 ?_, (hin _ _ (mem j) h3).2 ?_⟩ <;>
      rw [← e] <;> simp [tri]
  have adj : ∀ i j : Fin m, (i.val, j.val) ∈ L → ∃ v, v ∈ (f i).1 ∧ v ∈ (f j).1 := by
    intro i j hij
    have h := he _ hij
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := checkTriples_spec ht _ (mem i)
    simp only [meet, Bool.or_eq_true] at h
    rcases h with h | h | h
    · exact ⟨_, by simp [f, tri], (hin _ _ (mem j) h1).1 h⟩
    · exact ⟨_, by simp [f, tri], (hin _ _ (mem j) h2).1 h⟩
    · exact ⟨_, by simp [f, tri], (hin _ _ (mem j) h3).1 h⟩
  refine ⟨⟨⟨f, fun {i j} hij => ⟨fun q => hij.1 (inj q), ?_⟩⟩, inj⟩⟩
  rcases hij.2 with h | h
  · exact adj i j h
  · obtain ⟨v, a, b⟩ := adj j i h
    exact ⟨v, b, a⟩

/-- A copy of one of the four obstructions, given by the list of its bases. -/
def checkObs (n : ℕ) (ts bs : List (ℕ × ℕ × ℕ)) : Bool :=
  checkCopy 8 n edgesA ts bs || (checkCopy 10 n edgesB ts bs || (checkCopy 10 n edgesC ts bs ||
    checkCopy 10 n edgesD ts bs))

/-- **A listed flat system with a checked copy of an obstruction has no placement.** -/
theorem checkObs_sound {n : ℕ} [NeZero n] {ts bs : List (ℕ × ℕ × ℕ)}
    (h : (checkFlat n ts && checkObs n ts bs) = true) :
    Flat (triples n ts) ∧ ∀ x : Fin n → E, ¬Places x (triples n ts) := by
  simp only [checkObs, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hf, h⟩ := h
  have ht : checkTriples n ts = true := by
    rcases h with h | h | h | h <;>
    · simp only [checkCopy, Bool.and_eq_true] at h; exact h.2.1
  refine ⟨checkFlat_sound ht hf, fun x => no_flat_system (checkFlat_sound ht hf) ?_ x⟩
  rcases h with h | h | h | h
  · exact Or.inl (checkCopy_sound h)
  · exact Or.inr (Or.inl (checkCopy_sound h))
  · exact Or.inr (Or.inr (Or.inl (checkCopy_sound h)))
  · exact Or.inr (Or.inr (Or.inr (checkCopy_sound h)))

/-- The same for a list of systems. -/
def checkObsAll (n : ℕ) : List (List (ℕ × ℕ × ℕ)) → List (List (ℕ × ℕ × ℕ)) → Bool
  | [], [] => true
  | t :: ts, b :: bs => (checkFlat n t && checkObs n t b) && checkObsAll n ts bs
  | _, _ => false

theorem checkObsAll_sound {n : ℕ} [NeZero n] :
    ∀ {Ts Bs : List (List (ℕ × ℕ × ℕ))}, checkObsAll n Ts Bs = true → ∀ ts ∈ Ts,
      Flat (triples n ts) ∧ ∀ x : Fin n → E, ¬Places x (triples n ts)
  | [], _, _, ts, h => absurd h (by simp)
  | t :: Ts, [], h, _, _ => absurd h (by simp [checkObsAll])
  | t :: Ts, p :: Ps, h, ts, hts => by
    rw [checkObsAll, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hts with rfl | hts
    · exact checkObs_sound h.1
    · exact checkObsAll_sound h.2 ts hts

end FlatFits
