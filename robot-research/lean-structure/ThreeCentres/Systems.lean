import ThreeCentres.Checker

/-!
# Lists of bases up to the names of the rays

`Sys`: a list of bases on the labels `0, …, n-1`.  `Real m D T L f`: the list `T` of bases of actual rays, together with the `m` rays of `D`, is `L` with the
label `i` for the ray `f i`; the labels below `m` are the rays of `D`.  `Chain.step`: from a complete list of systems with `k` bases a complete list
with `k + 1` bases, checked by a computation: every way to put a further base on old and new labels is impossible (two old rays of it would be at
distance at most three in the graph of the bases), or not allowed, or a renaming of a system of the new list.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting StarsApart

namespace ThreeCentres.Check

structure Sys where
  n : ℕ
  B : List ℕ

variable {V : Type}

structure Real (m : ℕ) (D : Finset V) (T : Finset (Finset V)) (L : Sys) (f : ℕ → V) : Prop where
  inj : ∀ i < L.n, ∀ j < L.n, f i = f j → i = j
  le : m ≤ L.n
  mark : ∀ i < m, f i ∈ D
  markAll : ∀ d ∈ D, ∃ i < m, f i = d
  cov : ∀ t ∈ T, ∀ v ∈ t, ∃ i < L.n, f i = v
  used : ∀ i < L.n, i < m ∨ ∃ t ∈ T, f i ∈ t
  mask : ∀ t ∈ T, ∃ b ∈ L.B, ∀ i < L.n, (b.testBit i = true ↔ f i ∈ t)
  base : ∀ b ∈ L.B, ∃ t ∈ T, ∀ i < L.n, (b.testBit i = true ↔ f i ∈ t)
  bound : ∀ b ∈ L.B, ∀ i, b.testBit i = true → i < L.n
  len : L.B.length = T.card

/-! ### The computation -/

/-- The sets of at most three labels. -/
def subs (n : ℕ) : List (List ℕ) :=
  [] :: (List.range n).flatMap fun i => [i] :: (List.range i).flatMap fun j => [i, j] :: (List.range j).map fun k => [i, j, k]

def job (L : Sys) : Job := ⟨L.n, L.B, [], [], false, false, 0⟩

/-- Two of the labels are at distance at most three. -/
def near (g : ℕ) (l : List ℕ) : Bool :=
  (pairs l).any fun p => adj g p.1 p.2 || tb (nb g p.1) p.2 || meet (nb g p.1) (row g p.2)

/-- A further base on the old labels `l` and new ones. -/
def ext (L : Sys) (l : List ℕ) : Sys := ⟨L.n + (3 - l.length), maskOf (l ++ List.range' L.n (3 - l.length)) :: L.B⟩

/-- Digit `j` of a renaming. -/
def dig (q j : ℕ) : ℕ := Nat.land (Nat.shiftRight q (Nat.mul 4 j)) 15

def pull (q b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => bif tb b (dig q j) then Nat.lor (pull q b j) (Nat.pow 2 j) else pull q b j

/-- `q` names the labels of `K` by labels of `M`. -/
def same (m : ℕ) (M K : Sys) (q : ℕ) : Bool :=
  Nat.beq M.n K.n && Nat.beq K.B.length M.B.length && (List.range M.n).all (fun j => Nat.blt (dig q j) M.n && (bif Nat.blt j m then Nat.blt (dig q j) m else !Nat.blt (dig q j) m)) &&
    (List.range M.n).all (fun i => (List.range M.n).any fun j => Nat.beq (dig q j) i) &&
    M.B.all (fun b => K.B.any fun b' => Nat.beq b' (pull q b M.n)) && K.B.all fun b' => M.B.any fun b => Nat.beq b' (pull q b M.n)

def stepOne (m : ℕ) (adm : Sys → Bool) (g : ℕ) (L : Sys) (dst : List Sys) : List (List ℕ) → List (ℕ × ℕ) → Bool
  | [], _ => true
  | l :: r, cs => bif near g l || !adm (ext L l) then stepOne m adm g L dst r cs else
    match cs with
    | [] => false
    | c :: cs' => match dst[c.1]? with
      | none => false
      | some K => same m (ext L l) K c.2 && stepOne m adm g L dst r cs'

def stepAll (m : ℕ) (adm : Sys → Bool) (dst : List Sys) : List Sys → List (List (ℕ × ℕ)) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | L :: r, c :: cs => Nat.ble L.n 16 && stepOne m adm (start (job L)) L dst (subs L.n) c && stepAll m adm dst r cs

/-! ### It is right -/

theorem pull_bit {q b j : ℕ} : ∀ {n : ℕ}, (pull q b n).testBit j = true ↔ j < n ∧ b.testBit (dig q j) = true
  | 0 => by simp [pull]
  | n + 1 => by
    rw [pull, tb_eq, show Nat.lor (pull q b n) (Nat.pow 2 n) = pull q b n ||| 2 ^ n from rfl]
    cases h : b.testBit (dig q n)
    · rw [Bool.cond_false, pull_bit]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨lt_of_le_of_ne (by omega) ?_, h2⟩
        rintro rfl; rw [h] at h2; cases h2
    · rw [Bool.cond_true, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, pull_bit, decide_eq_true_eq]
      constructor
      · rintro (⟨h1, h2⟩ | rfl); exacts [⟨by omega, h2⟩, ⟨by omega, h⟩]
      · rintro ⟨h1, h2⟩
        by_cases e : n = j
        exacts [Or.inr e, Or.inl ⟨by omega, h2⟩]

theorem mem_subs {n : ℕ} {l : List ℕ} (h : l.Pairwise (· > ·)) (hn : ∀ i ∈ l, i < n) (h3 : l.length ≤ 3) : l ∈ subs n := by
  match l, h, hn, h3 with
  | [], _, _, _ => exact List.mem_cons_self
  | [i], _, hn, _ =>
    exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 (hn i (by simp)), List.mem_cons_self⟩)
  | [i, j], h, hn, _ =>
    have hij : j < i := by simp at h; exact h
    exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 (hn i (by simp)), List.mem_cons_of_mem _ (List.mem_flatMap.2
      ⟨j, List.mem_range.2 hij, List.mem_cons_self⟩)⟩)
  | [i, j, k], h, hn, _ =>
    have hij : j < i ∧ k < j := by simp at h; exact ⟨h.1.1, h.2⟩
    exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 (hn i (by simp)), List.mem_cons_of_mem _ (List.mem_flatMap.2
      ⟨j, List.mem_range.2 hij.1, List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, List.mem_range.2 hij.2, rfl⟩)⟩)⟩)
  | _ :: _ :: _ :: _ :: _, _, _, h3 => simp at h3; omega

variable {m : ℕ} {D : Finset V} {T T0 : Finset (Finset V)} {L M K : Sys} {f : ℕ → V} {x : V → E}

/-- Renaming. -/
theorem Real.rename (R : Real m D T M f) {q : ℕ} (h : same m M K q = true) : ∃ f', Real m D T K f' := by
  simp only [same, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨h1, hlen⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hn : M.n = K.n := Nat.eq_of_beq_eq_true h1
  have lt : ∀ j < M.n, dig q j < M.n := fun j hj => Nat.le_of_ble_eq_true (h2 j hj).1
  have mk : ∀ j < M.n, (j < m ↔ dig q j < m) := fun j hj => by
    have := (h2 j hj).2
    have e : ∀ a b : ℕ, a < b ↔ Nat.blt a b = true := fun a b => by rw [Nat.blt_eq]
    rw [e, e]
    revert this
    cases Nat.blt j m <;> cases Nat.blt (dig q j) m <;> simp
  have sur : ∀ i < M.n, ∃ j < M.n, dig q j = i := fun i hi => by
    obtain ⟨j, hj, e⟩ := h3 i hi; exact ⟨j, hj, Nat.eq_of_beq_eq_true e⟩
  have inj : ∀ i < M.n, ∀ j < M.n, dig q i = dig q j → i = j := by
    have := Finset.injOn_of_surjOn_of_card_le (s := Finset.range M.n) (t := Finset.range M.n) (dig q)
      (fun j hj => by simpa using lt j (by simpa using hj)) (fun i hi => by
        obtain ⟨j, hj, e⟩ := sur i (by simpa using hi); exact ⟨j, by simpa using hj, e⟩) le_rfl
    exact fun i hi j hj e => this (by simpa using hi) (by simpa using hj) e
  refine ⟨fun j => f (dig q j), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (Nat.eq_of_beq_eq_true hlen).trans R.len⟩
  · rw [← hn]; exact fun i hi j hj e => inj i hi j hj (R.inj _ (lt i hi) _ (lt j hj) e)
  · rw [← hn]; exact R.le
  · exact fun i hi => R.mark _ ((mk i (hi.trans_le R.le)).1 hi)
  · intro d hd
    obtain ⟨i, hi, e⟩ := R.markAll d hd
    obtain ⟨j, hj, rfl⟩ := sur i (hi.trans_le R.le)
    exact ⟨j, (mk j hj).2 hi, e⟩
  · rw [← hn]
    intro t ht v hv
    obtain ⟨i, hi, e⟩ := R.cov t ht v hv
    obtain ⟨j, hj, rfl⟩ := sur i hi
    exact ⟨j, hj, e⟩
  · rw [← hn]; exact fun i hi => (R.used _ (lt i hi)).imp_left (mk i hi).2
  · rw [← hn]
    intro t ht
    obtain ⟨b, hb, e⟩ := R.mask t ht
    obtain ⟨b', hb', e'⟩ := h4 b hb
    refine ⟨b', hb', fun i hi => ?_⟩
    rw [Nat.eq_of_beq_eq_true e', pull_bit, ← e _ (lt i hi)]
    exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
  · rw [← hn]
    intro b' hb'
    obtain ⟨b, hb, e'⟩ := h5 b' hb'
    obtain ⟨t, ht, e⟩ := R.base b hb
    refine ⟨t, ht, fun i hi => ?_⟩
    rw [Nat.eq_of_beq_eq_true e', pull_bit, ← e _ (lt i hi)]
    exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
  · rw [← hn]
    intro b' hb' i hi
    obtain ⟨b, hb, e'⟩ := h5 b' hb'
    rw [Nat.eq_of_beq_eq_true e', pull_bit] at hi
    exact hi.1

theorem Real.inBase (R : Real m D T L f) (hT : ∀ t ∈ T, IsBase x t) {i j : ℕ} (hi : i < L.n) (hj : j < L.n) (n : i ≠ j) (h : InBase (job L) i j) :
    ∃ t ∈ T, f i ∈ t ∧ f j ∈ t ∧ ⟪x (f i), x (f j)⟫_ℝ = 0 := by
  obtain ⟨b, hb, h1, h2⟩ := h
  obtain ⟨t, ht, e⟩ := R.base b hb
  have a1 := (e i hi).1 h1
  have a2 := (e j hj).1 h2
  exact ⟨t, ht, a1, a2, StarsApart.base_orth (hT t ht) a1 a2 fun e => n (R.inj i hi j hj e)⟩

/-- Old rays of a further base are far apart. -/
theorem Real.far (R : Real m D T L f) (h16 : L.n ≤ 16) (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) {t : Finset V} (ht : IsBase x t) (nt : t ∉ T) {l : List ℕ}
    (hl : ∀ i ∈ l, i < L.n ∧ f i ∈ t) (nd : l.Nodup) : near (start (job L)) l = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [near, List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨a, b⟩, hp, h⟩ := h
  obtain ⟨ha, hat⟩ := hl a (of_mem_pairs hp).1
  obtain ⟨hb, hbt⟩ := hl b (of_mem_pairs hp).2
  have key : ∀ l : List ℕ, l.Nodup → ∀ p ∈ pairs l, p.1 ≠ p.2 := by
    intro l
    induction l with
    | nil => intro _ p h; simp [pairs] at h
    | cons c r ih =>
      intro hl p m
      rw [List.nodup_cons] at hl
      rw [pairs, List.mem_append, List.mem_map] at m
      rcases m with ⟨d, hd, rfl⟩ | m
      · intro e; exact hl.1 (by simp only at e; rw [e]; exact hd)
      · exact ih hl.2 p m
  have nab : a ≠ b := key l nd _ hp
  have fab : f a ≠ f b := fun e => nab (R.inj a ha b hb e)
  have oab := StarsApart.base_orth ht hat hbt fab
  have sb : ∀ {i}, i < 16 → ∀ {j}, j < 16 → _ := fun {i} hi {j} hj => start_bit (J := job L) h16 (i := i) hi (j := j) hj
  have ad : ∀ {i j}, i < 16 → j < 16 → adj (start (job L)) i j = true → i < L.n ∧ j < L.n ∧ i ≠ j ∧ ∃ s ∈ T, f i ∈ s ∧ f j ∈ s ∧ ⟪x (f i), x (f j)⟫_ℝ = 0 :=
    fun hi hj h => by
      obtain ⟨h1, h2, h3, h4⟩ := (sb hi hj).1 h
      exact ⟨h1, h2, h3, R.inBase hT h1 h2 h3 h4⟩
  have a16 : a < 16 := by omega
  have sym : ∀ {i j}, i < 16 → j < 16 → adj (start (job L)) i j = true → adj (start (job L)) j i = true := fun hi hj h => by
    obtain ⟨h1, h2, h3, b, h4, h5, h6⟩ := (sb hi hj).1 h
    exact (sb hj hi).2 ⟨h2, h1, h3.symm, b, h4, h6, h5⟩
  have b16 : b < 16 := by omega
  have no1 : ∀ s ∈ T, ¬(f a ∈ s ∧ f b ∈ s) := fun s hs h => nt (base_eq hx (hT s hs) ht fab h.1 h.2 hat hbt ▸ hs)
  have no2 : ∀ c < 16, adj (start (job L)) a c = true → adj (start (job L)) b c = true → False := fun c hc h1 h2 => by
    obtain ⟨-, hcn, nac, s, hs, as, cs, oac⟩ := ad a16 hc h1
    obtain ⟨-, -, nbc, s', hs', bs, cs', obc⟩ := ad b16 hc h2
    obtain ⟨d, hd, da, db, -⟩ := StarsApart.split ht hat hbt fab
    obtain ⟨r, -, hr⟩ := par (hx.ne_zero _) (hx.ne_zero _) oab (hx.ne_zero (f c)) (hx.ne_zero d) (StarsApart.sy oac) (StarsApart.sy obc)
      (StarsApart.base_orth ht hd hat da) (StarsApart.base_orth ht hd hbt db)
    obtain rfl := eq_of_smul hx hr
    exact nt (base_eq hx (hT s hs) ht (fun e => nac (R.inj _ ha _ hcn e)) as cs hat hd ▸ hs)
  rcases h with (h | h) | h
  · obtain ⟨-, -, -, s, hs, h1, h2, -⟩ := ad a16 b16 h
    exact no1 s hs ⟨h1, h2⟩
  · rw [tb_eq] at h
    obtain ⟨-, c, hc, h1, h2⟩ := nb_bit h
    exact no2 c hc (sym hc a16 h1) (sym hc b16 h2)
  · obtain ⟨d, hd⟩ := exists_bit (meet_ne h)
    rw [Nat.testBit_and, Bool.and_eq_true, row_bit] at hd
    obtain ⟨hd, d16, h3⟩ := hd
    obtain ⟨-, c, c16, h1, h2⟩ := nb_bit hd
    replace h1 := sym c16 a16 h1
    have hc : c < L.n := (ad a16 c16 h1).2.1
    obtain ⟨-, -, nac, s, hs, as, cs, oac⟩ := ad a16 c16 h1
    obtain ⟨-, hdn, ncd, s', hs', cs', ds', ocd⟩ := ad c16 d16 h2
    obtain ⟨-, -, nbd, s'', hs'', bs'', ds'', obd⟩ := ad b16 d16 h3
    by_cases e1 : c = b
    · subst e1; exact no1 s hs ⟨as, cs⟩
    by_cases e2 : a = d
    · subst e2; exact no1 s'' hs'' ⟨ds'', bs''⟩
    obtain ⟨r, hr⟩ := BowTies.perp_unique (hx.ne_zero (f c)) (hx.ne_zero (f a)) (StarsApart.ray_ne hx fun e => e1 (R.inj _ hc _ hb e)) oac oab
      (StarsApart.sy ocd) (StarsApart.sy obd)
    exact e2 (R.inj _ ha _ hdn (eq_of_smul hx hr))

/-- A further base is one of the extensions. -/
theorem Real.extend [DecidableEq V] (R : Real m D T L f) (h16 : L.n ≤ 16) (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) {t : Finset V} (ht : IsBase x t)
    (nt : t ∉ T) : ∃ l ∈ subs L.n, near (start (job L)) l = false ∧ ∃ f', Real m D (insert t T) (ext L l) f' := by
  classical
  set S := (Finset.range L.n).filter fun i => f i ∈ t with hS
  have mS : ∀ {i}, i ∈ S ↔ i < L.n ∧ f i ∈ t := by intro i; rw [hS, Finset.mem_filter, Finset.mem_range]
  set l := S.sort (· ≥ ·) with hl
  have ml : ∀ {i}, i ∈ l ↔ i < L.n ∧ f i ∈ t := by intro i; rw [hl, Finset.mem_sort, mS]
  set N := t \ S.image f with hN
  have mN : ∀ {v}, v ∈ N ↔ v ∈ t ∧ ∀ i < L.n, f i ≠ v := by
    intro v
    rw [hN, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi e => h2 ⟨i, mS.2 ⟨hi, e ▸ h1⟩, e⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun ⟨i, hi, e⟩ => h2 i (mS.1 hi).1 e⟩
  have sub : S.image f ⊆ t := by intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv; exact (mS.1 hi).2
  have cS : (S.image f).card = S.card := Finset.card_image_of_injOn fun i hi j hj e => R.inj i (mS.1 hi).1 j (mS.1 hj).1 e
  have c3 : t.card = 3 := ht.card_eq
  have ll : l.length = S.card := by rw [hl, Finset.length_sort]
  have cN : N.toList.length = 3 - l.length := by rw [Finset.length_toList, hN, Finset.card_sdiff_of_subset sub, c3, cS, ll]
  have l3 : l.length ≤ 3 := by rw [ll, ← cS, ← c3]; exact Finset.card_le_card sub
  refine ⟨l, mem_subs ?_ (fun i hi => (ml.1 hi).1) l3, R.far h16 hx hT ht nt (fun i hi => ml.1 hi) (Finset.sort_nodup _ _), ?_⟩
  · have h1 := Finset.pairwise_sort S (· ≥ ·)
    have h2 := Finset.sort_nodup S (· ≥ ·)
    exact (h1.and h2).imp fun {a b} h => lt_of_le_of_ne h.1 h.2.symm
  obtain ⟨v0, hv0⟩ : t.Nonempty := by rw [← Finset.card_pos, c3]; norm_num
  let f' : ℕ → V := fun i => if i < L.n then f i else N.toList.getD (i - L.n) v0
  have old : ∀ {i}, i < L.n → f' i = f i := fun h => ite_eq_left h
  have new : ∀ {i}, L.n ≤ i → i < L.n + (3 - l.length) → f' i ∈ N := fun {i} h h' => by
    have : f' i = N.toList.getD (i - L.n) v0 := ite_eq_right (by omega)
    rw [this, List.getD_eq_getElem _ _ (by omega)]
    exact Finset.mem_toList.1 (List.getElem_mem _)
  have newEx : ∀ v ∈ N, ∃ i, L.n ≤ i ∧ i < L.n + (3 - l.length) ∧ f' i = v := fun v hv => by
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 hv)
    refine ⟨L.n + k, by omega, by omega, ?_⟩
    have : f' (L.n + k) = N.toList.getD (L.n + k - L.n) v0 := ite_eq_right (by omega)
    rw [this, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hk, e]
  have notOld : ∀ {i}, L.n ≤ i → i < L.n + (3 - l.length) → ∀ s ∈ T, f' i ∉ s := fun h h' s hs hm => by
    obtain ⟨j, hj, e⟩ := R.cov s hs _ hm
    exact (mN.1 (new h h')).2 j hj e
  have bit : ∀ i < L.n + (3 - l.length), (maskOf (l ++ List.range' L.n (3 - l.length))).testBit i = true ↔ f' i ∈ t := fun i hi => by
    rw [maskOf_bit, List.mem_append, List.mem_range'_1]
    by_cases h : i < L.n
    · rw [ml, old h]; constructor
      · rintro (h | h); exacts [h.2, by omega]
      · exact fun h' => Or.inl ⟨h, h'⟩
    · exact ⟨fun _ => (mN.1 (new (by omega) hi)).1, fun _ => Or.inr ⟨by omega, hi⟩⟩
  have oldb : ∀ {s}, s ∈ T → ∀ {b : ℕ}, b ∈ L.B → (∀ i < L.n, (b.testBit i = true ↔ f i ∈ s)) → ∀ i < L.n + (3 - l.length), (b.testBit i = true ↔ f' i ∈ s) := by
    intro s hs b hb e i hi
    by_cases h : i < L.n
    · rw [old h]; exact e i h
    · exact ⟨fun k => absurd (R.bound b hb i k) h, fun k => absurd k (notOld (by omega) hi s hs)⟩
  refine ⟨f', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [Finset.card_insert_of_notMem nt, ← R.len]; rfl⟩
  · intro i hi j hj e
    by_cases h1 : i < L.n <;> by_cases h2 : j < L.n
    · rw [old h1, old h2] at e; exact R.inj i h1 j h2 e
    · rw [old h1] at e; exact absurd e ((mN.1 (new (by omega) hj)).2 i h1)
    · rw [old h2] at e; exact absurd e.symm ((mN.1 (new (by omega) hi)).2 j h2)
    · have hi' : i < L.n + (3 - l.length) := hi
      have hj' : j < L.n + (3 - l.length) := hj
      have e1 : f' i = N.toList.getD (i - L.n) v0 := ite_eq_right h1
      have e2 : f' j = N.toList.getD (j - L.n) v0 := ite_eq_right h2
      rw [e1, e2, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
      have := (N.nodup_toList.getElem_inj_iff).1 e
      omega
  · exact R.le.trans (Nat.le_add_right _ _)
  · intro i hi; rw [old (hi.trans_le R.le)]; exact R.mark i hi
  · intro d hd; obtain ⟨i, hi, e⟩ := R.markAll d hd; exact ⟨i, hi, by rw [old (hi.trans_le R.le)]; exact e⟩
  · intro s hs v hv
    rcases Finset.mem_insert.1 hs with rfl | hs
    · by_cases h : v ∈ N
      · obtain ⟨i, -, h2, h3⟩ := newEx v h; exact ⟨i, h2, h3⟩
      · have : ∃ i < L.n, f i = v := by by_contra n; push Not at n; exact h (mN.2 ⟨hv, n⟩)
        obtain ⟨i, hi, e⟩ := this
        exact ⟨i, Nat.lt_add_right _ hi, by rw [old hi]; exact e⟩
    · obtain ⟨i, hi, e⟩ := R.cov s hs v hv
      exact ⟨i, Nat.lt_add_right _ hi, by rw [old hi]; exact e⟩
  · intro i hi
    by_cases h : i < L.n
    · refine (R.used i h).imp_right ?_
      rintro ⟨s, hs, k⟩; exact ⟨s, Finset.mem_insert_of_mem hs, by rw [old h]; exact k⟩
    · exact Or.inr ⟨t, Finset.mem_insert_self _ _, (mN.1 (new (by omega) hi)).1⟩
  · intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact ⟨_, List.mem_cons_self, bit⟩
    · obtain ⟨b, hb, e⟩ := R.mask s hs; exact ⟨b, List.mem_cons_of_mem _ hb, oldb hs hb e⟩
  · intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨t, Finset.mem_insert_self _ _, bit⟩
    · obtain ⟨s, hs, e⟩ := R.base b hb; exact ⟨s, Finset.mem_insert_of_mem hs, oldb hs hb e⟩
  · intro b hb i hi
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [maskOf_bit, List.mem_append, List.mem_range'_1] at hi
      rcases hi with h | h
      exacts [Nat.lt_add_right _ (ml.1 h).1, h.2]
    · exact Nat.lt_add_right _ (R.bound b hb i hi)

/-! ### Complete lists -/

/-- `S` is a complete list of the systems of `k` bases of `T0`. -/
def Chain (m : ℕ) (D : Finset V) (T0 : Finset (Finset V)) (S : List Sys) (k : ℕ) : Prop :=
  ∀ T ⊆ T0, T.card = k → ∃ L ∈ S, ∃ f, Real m D T L f

theorem stepOne_sound {adm : Sys → Bool} {g : ℕ} {dst : List Sys} : ∀ {ls : List (List ℕ)} {cs : List (ℕ × ℕ)}, stepOne m adm g L dst ls cs = true →
    ∀ l ∈ ls, near g l = false → adm (ext L l) = true → ∃ K ∈ dst, ∃ q, same m (ext L l) K q = true
  | [], _, _, l, hl, _, _ => by simp at hl
  | l' :: r, cs, h, l, hl, h1, h2 => by
    rw [stepOne.eq_def] at h
    simp only at h
    cases hc : (near g l' || !adm (ext L l'))
    · rw [hc, Bool.cond_false] at h
      match cs, h with
      | [], h => simp at h
      | c :: cs', h =>
        simp only at h
        cases hk : dst[c.1]? with
        | none => rw [hk] at h; simp at h
        | some K =>
          rw [hk] at h
          simp only [Bool.and_eq_true] at h
          rcases List.mem_cons.1 hl with rfl | hl
          · exact ⟨K, List.mem_of_getElem? hk, _, h.1⟩
          · exact stepOne_sound h.2 l hl h1 h2
    · rw [hc, Bool.cond_true] at h
      rcases List.mem_cons.1 hl with rfl | hl
      · rw [h1, h2] at hc; simp at hc
      · exact stepOne_sound h l hl h1 h2

theorem stepAll_sound {adm : Sys → Bool} {dst : List Sys} : ∀ {src : List Sys} {cs : List (List (ℕ × ℕ))}, stepAll m adm dst src cs = true →
    ∀ L ∈ src, L.n ≤ 16 ∧ ∀ l ∈ subs L.n, near (start (job L)) l = false → adm (ext L l) = true → ∃ K ∈ dst, ∃ q, same m (ext L l) K q = true
  | [], _, _, L, hL => by simp at hL
  | _ :: _, [], h, _, _ => by simp [stepAll] at h
  | L' :: r, c :: cs, h, L, hL => by
    simp only [stepAll, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hL with rfl | hL
    · exact ⟨Nat.le_of_ble_eq_true h.1.1, stepOne_sound h.1.2⟩
    · exact stepAll_sound h.2 L hL

theorem Chain.step {k : ℕ} {S S' : List Sys} {cs : List (List (ℕ × ℕ))} {adm : Sys → Bool} (hx : IsRays x) (hT : ∀ t ∈ T0, IsBase x t)
    (ha : ∀ T ⊆ T0, ∀ L f, Real m D T L f → adm L = true) (C : Chain m D T0 S k) (h : stepAll m adm S' S cs = true) : Chain m D T0 S' (k + 1) := by
  classical
  intro T hT0 hk
  obtain ⟨t, ht⟩ : T.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨L, hL, f, R⟩ := C (T.erase t) ((Finset.erase_subset _ _).trans hT0) (by rw [Finset.card_erase_of_mem ht]; omega)
  obtain ⟨h16, h1⟩ := stepAll_sound h L hL
  obtain ⟨l, hl, hn, f', R'⟩ := R.extend h16 hx (fun s hs => hT s (hT0 (Finset.mem_of_mem_erase hs))) (hT t (hT0 ht)) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase ht] at R'
  obtain ⟨K, hK, q, hq⟩ := h1 l hl hn (ha T hT0 _ _ R')
  exact ⟨K, hK, R'.rename hq⟩

theorem Chain.zero [Nonempty V] (hD : D.card = m) : Chain m D T0 [⟨m, []⟩] 0 := by
  intro T _ hk
  rw [Finset.card_eq_zero] at hk
  subst hk
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hl : D.toList.length = m := by rw [Finset.length_toList, hD]
  have get : ∀ {i} (h : i < m), D.toList.getD i v0 = D.toList[i]'(by omega) := fun h => List.getD_eq_getElem _ _ _
  refine ⟨_, List.mem_singleton_self _, fun i => D.toList.getD i v0, fun i hi j hj e => ?_, le_rfl, fun i hi => ?_, fun d hd => ?_, by simp, fun i hi => Or.inl hi,
    by simp, by simp, by simp, by simp⟩
  · rw [get hi, get hj] at e
    exact (D.nodup_toList.getElem_inj_iff).1 e
  · rw [get hi]; exact Finset.mem_toList.1 (List.getElem_mem _)
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 hd)
    exact ⟨i, by omega, by rw [get (by omega), e]⟩

/-! ### From systems to tasks -/

/-- The rays of a system fit the task. -/
theorem Real.fits (R : Real m D T L f) (h16 : L.n ≤ 16) (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) {ms tg : List ℕ} {geo flag : Bool} {bud : ℕ}
    (hm : ∀ i ∈ ms, ∀ j ∈ ms, i ≠ j → ⟪x (f i), x (f j)⟫_ℝ ≠ 0)
    (hg : geo = true → ∀ i < L.n, ∀ j < L.n, ∀ k < L.n, i ≠ j → i ≠ k → j ≠ k → ⟪x (f i), x (f j)⟫_ℝ = 0 → ⟪x (f i), x (f k)⟫_ℝ = 0 →
      ⟪x (f j), x (f k)⟫_ℝ = 0 → ∃ t ∈ T, f i ∈ t ∧ f j ∈ t)
    (hb : ∀ F : Finset (ℕ × ℕ), (∀ p ∈ F, Extra ⟨L.n, L.B, ms, tg, geo, flag, bud⟩ (fun i => x (f i)) p) → F.card ≤ bud) :
    Fits ⟨L.n, L.B, ms, tg, geo, flag, bud⟩ fun i => x (f i) := by
  refine ⟨h16, fun i _ => hx.ne_zero _, fun i hi j hj n => StarsApart.ray_ne hx fun e => n (R.inj i hi j hj e), fun i hi j hj n h => ?_, hm,
    fun g i hi j hj k hk a b c d e h => ?_, hb⟩
  · obtain ⟨t, -, -, -, o⟩ := R.inBase hT hi hj n h; exact o
  · obtain ⟨t, ht, h1, h2⟩ := hg g i hi j hj k hk a b c d e h
    obtain ⟨b, hb, e⟩ := R.mask t ht
    exact ⟨b, hb, (e i hi).2 h1, (e j hj).2 h2⟩

/-- A solution of the task gives 1s: no right angle, all bases, and exactly the marks of `tg`. -/
theorem Real.select (R : Real m D T L f) {ms tg : List ℕ} {geo flag : Bool} {bud : ℕ} (hm : ∀ i ∈ ms, i < L.n)
    (h : Sol ⟨L.n, L.B, ms, tg, geo, flag, bud⟩ fun i => x (f i)) :
    ∃ c : Set V, NoRightAngle x c ∧ (∀ i ∈ ms, f i ∈ c → i ∈ tg) ∧ (∀ i ∈ tg, f i ∈ c) ∧ (∀ t ∈ T, ∃ a ∈ t, a ∈ c) := by
  obtain ⟨s, h1, h2, h3, h4⟩ := h
  refine ⟨{v | ∃ i ∈ s, f i = v}, ?_, ?_, fun i hi => ⟨i, h2 i hi, rfl⟩, fun t ht => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ n
    exact h4 i hi j hj fun e => n (e ▸ rfl)
  · rintro i hi ⟨j, hj, e⟩
    obtain rfl := R.inj j (h1 j hj).1 i (hm i hi) e
    exact (h1 j hj).2 hi
  · obtain ⟨b, hb, e⟩ := R.mask t ht
    obtain ⟨i, hi, h⟩ := h3 b hb
    exact ⟨f i, (e i (h1 i hi).1).1 h, i, hi, rfl⟩

/-- The number of labels: the rays of `D` and of the bases. -/
theorem Real.card [DecidableEq V] (R : Real m D T L f) : (D ∪ T.biUnion id).card = L.n := by
  have : D ∪ T.biUnion id = (Finset.range L.n).image f := by
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, id, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (h | ⟨t, ht, h⟩)
      · obtain ⟨i, hi, e⟩ := R.markAll v h; exact ⟨i, hi.trans_le R.le, e⟩
      · exact R.cov t ht v h
    · rintro ⟨i, hi, rfl⟩
      rcases R.used i hi with h | ⟨t, ht, h⟩
      exacts [Or.inl (R.mark i h), Or.inr ⟨t, ht, h⟩]
  rw [this, Finset.card_image_of_injOn fun i hi j hj e => R.inj i (by simpa using hi) j (by simpa using hj) e, Finset.card_range]

end ThreeCentres.Check
