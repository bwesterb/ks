import OneSide.Sound

/-! # All square-free graphs with few points, by adding a point of smallest degree -/

open TriangleRules BowTies OneCut FifteenActive SeventeenActive

namespace OneSide.Machine

/-! ### The check -/

/-- `2^700 - 1`. -/
def full7 : ℕ := Nat.sub (Nat.shiftLeft 1 700) 1
/-- The `k`-th graph of the list `D`. -/
def entry (D k : ℕ) : ℕ := Nat.land (Nat.shiftRight D (Nat.mul 700 k)) full7

def zr : ℕ → ℕ
  | 0 => 0
  | j + 1 => Nat.lor (zr j) (Nat.shiftLeft 1 (Nat.mul 7 j))
def zz (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => Nat.lor (zz n i) (Nat.shiftLeft (zr n) (Nat.mul 70 i))
/-- The bits are at right places, for `n` points. -/
def okShape (n A : ℕ) : Bool := Nat.beq (clr A (zz n n)) 0

def len {α : Type} : List α → ℕ
  | [] => 0
  | _ :: l => Nat.succ (len l)
/-- The degree of `y`. -/
def dg (A y : ℕ) : ℕ := len (bits 70 (row A y))

/-- The possible neighbourhoods of a new point (with their sizes): at most `b` points, no two with a common neighbour. -/
def en (C : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, M, _, _, s => [(M, s)]
  | y + 1, M, f, b, s => en C y M f b s ++ (match b with
    | 0 => []
    | b + 1 => cond (tb f (Nat.mul 7 y)) []
        (en C y (Nat.lor M (Nat.shiftLeft 1 (Nat.mul 7 y))) (Nat.lor f (row C y)) b (Nat.succ s)))

def below : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => and (p n) (below n p)

/-- The new point has the smallest degree, and at least `d`. -/
def least (A n d M s : ℕ) : Bool :=
  and (Nat.ble d s) (below n fun y => Nat.ble s (cond (tb M (Nat.mul 7 y)) (Nat.succ (dg A y)) (dg A y)))

/-- `A` with the new point `n`. -/
def ext (A n M i j : ℕ) : Bool :=
  cond (Nat.beq i n) (cond (Nat.beq j n) false (tb M (Nat.mul 7 j)))
    (cond (Nat.beq j n) (tb M (Nat.mul 7 i)) (tb A (Nat.add (Nat.mul 70 i) (Nat.mul 7 j))))

/-- `B` is the extended graph with the points renamed by `q`; `p` is the inverse. -/
def same (A n M B p q : ℕ) : Bool :=
  and (below (Nat.succ n) fun i => and (and (Nat.ble (digit q i) n) (Nat.ble (digit p i) n))
      (Nat.beq (digit q (digit p i)) i))
    (below (Nat.succ n) fun i => below (Nat.succ n) fun j =>
      cond (ext A n M (digit q i) (digit q j)) (tb B (Nat.add (Nat.mul 70 i) (Nat.mul 7 j)))
        (not (tb B (Nat.add (Nat.mul 70 i) (Nat.mul 7 j)))))

/-- Each neighbourhood that is possible has its reference `(k, p, q)`. -/
def refs (D' c' A n d : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → Bool
  | [], _ => true
  | e :: es, R => cond (least A n d e.1 e.2) (match R with
    | [] => false
    | r :: R => and (and (Nat.blt r.1 c') (same A n e.1 (entry D' r.1) r.2.1 r.2.2)) (refs D' c' A n d es R))
    (refs D' c' A n d es R)

/-- One graph of the old list: common neighbours, a point of smallest degree, references. -/
structure Up where
  C : ℕ
  y : ℕ
  R : List (ℕ × ℕ × ℕ)

def okUp (D' c' A n d : ℕ) (U : Up) : Bool :=
  and (okC A U.C) (and (Nat.blt U.y n) (refs D' c' A n d (en U.C n 0 0 (Nat.succ (dg A U.y)) 0) U.R))

def okUps (D D' c' n d : ℕ) : ℕ → List Up → Bool
  | _, [] => true
  | k, U :: Us => and (okUp D' c' (entry D k) n d U) (okUps D D' c' n d (Nat.succ k) Us)
def okShapes (D n : ℕ) : ℕ → Bool := fun c => below c fun k => okShape n (entry D k)

/-! ### Soundness -/

/-- `A` is the graph `G`, its points numbered by `t`. -/
def Listed {W : Type} (n A : ℕ) (G : SimpleGraph W) : Prop := ∃ t : ℕ → W, (∀ w, ∃ i < n, t i = w) ∧
  ∀ i < n, ∀ j < n, (G.Adj (t i) (t j) ↔ tb A (70 * i + 7 * j) = true)

/-- The list `D` with `c` entries has all square-free graphs with `n` points and all degrees at least `d`. -/
def Complete (D c n d : ℕ) : Prop := ∀ (W : Type) [Fintype W] (G : SimpleGraph W), Fintype.card W = n →
  NoSquare G → (∀ x, d ≤ {y | G.Adj x y}.ncard) → ∃ k < c, Listed n (entry D k) G

def ShapeN (n A : ℕ) : Prop := ∀ p, tb A p = true → ∃ i < n, ∃ j < n, p = 70 * i + 7 * j

theorem ShapeN.shape {n A : ℕ} (h : ShapeN n A) (hn : n ≤ 10) : Shape A := fun p hp => by
  obtain ⟨i, hi, j, hj, e⟩ := h p hp; exact ⟨i, by omega, j, by omega, e⟩

theorem tb_zr {p : ℕ} : ∀ {n : ℕ}, tb (zr n) p = true → ∃ j < n, p = 7 * j
  | 0, h => by rw [zr, tb_zero] at h; exact absurd h (by decide)
  | n + 1, h => by
    rw [zr, tb_or, Bool.or_eq_true, tb_one, decide_eq_true_eq] at h
    rcases h with h | h
    · obtain ⟨j, hj, e⟩ := tb_zr h; exact ⟨j, by omega, e⟩
    · exact ⟨n, by omega, h⟩

theorem tb_zz {n p : ℕ} : ∀ {m : ℕ}, tb (zz n m) p = true → ∃ i < m, ∃ j < n, p = 70 * i + 7 * j
  | 0, h => by rw [zz, tb_zero] at h; exact absurd h (by decide)
  | m + 1, h => by
    rw [zz, tb_or, Bool.or_eq_true, tb_shl, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h⟩
    · obtain ⟨i, hi, r⟩ := tb_zz h; exact ⟨i, by omega, r⟩
    · obtain ⟨j, hj, e⟩ := tb_zr h
      have h1 : 70 * m ≤ p := h1
      have e : p - 70 * m = 7 * j := e
      exact ⟨m, by omega, j, hj, by omega⟩

theorem okShape_spec {n A : ℕ} (h : okShape n A = true) : ShapeN n A := by
  intro p hp
  have := zero_bits h p
  rw [tb_clr, hp, Bool.true_and, Bool.not_eq_false'] at this
  exact tb_zz this

theorem below_spec {p : ℕ → Bool} : ∀ {n : ℕ}, below n p = true → ∀ i < n, p i = true
  | 0, _, i, hi => absurd hi (by omega)
  | n + 1, h, i, hi => by
    rw [below, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with k | rfl
    exacts [below_spec h.2 i k, h.1]

theorem len_eq {α : Type} : ∀ {l : List α}, len l = l.length
  | [] => rfl
  | _ :: l => by rw [len, len_eq (l := l)]; rfl

theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := Nat.ble_eq ▸ Iff.rfl

/-- The degree is at most `dg`. -/
theorem le_dg {A y : ℕ} (hA : Shape A) (hy : y < 10) (F : Finset ℕ)
    (hF : ∀ z ∈ F, Ad A y z) : F.card ≤ dg A y := by
  classical
  rw [dg, len_eq]
  have h1 : F.image (fun z => 7 * z) ⊆ (bits 70 (row A y)).toFinset := by
    intro b hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hb
    exact List.mem_toFinset.2 (mem_bits (row_lt A y) ((row_bit hA hy).2 (hF z hz)))
  calc F.card = (F.image (fun z => 7 * z)).card := (Finset.card_image_of_injective _ fun a b h => by
        have h : 7 * a = 7 * b := h
        omega).symm
    _ ≤ _ := (Finset.card_le_card h1).trans (List.toFinset_card_le _)

theorem en_zero (C M f b s : ℕ) : en C 0 M f b s = [(M, s)] := by cases b <;> rfl
theorem en_succ (C y M f b s : ℕ) : en C (y + 1) M f b s = en C y M f b s ++ (match b with
    | 0 => []
    | b + 1 => cond (tb f (Nat.mul 7 y)) []
        (en C y (Nat.lor M (Nat.shiftLeft 1 (Nat.mul 7 y))) (Nat.lor f (row C y)) b (Nat.succ s))) := by
  cases b <;> rfl
theorem refs_cons (D' c' A n d : ℕ) (e : ℕ × ℕ) (es : List (ℕ × ℕ)) (R : List (ℕ × ℕ × ℕ)) : refs D' c' A n d (e :: es) R =
    cond (least A n d e.1 e.2) (match R with
    | [] => false
    | r :: R => and (and (Nat.blt r.1 c') (same A n e.1 (entry D' r.1) r.2.1 r.2.2)) (refs D' c' A n d es R))
    (refs D' c' A n d es R) := by cases R <;> rfl

/-- **The neighbourhood `F` is among the possible ones.** -/
theorem mem_en {A C n : ℕ} (hC : IsC A C) (hn : n ≤ 10) (F : Finset ℕ)
    (hF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∀ d, Ad A a d → ¬Ad A d b) :
    ∀ {y M f b s : ℕ}, y ≤ n → (∀ z, tb M (7 * z) = true ↔ z ∈ F ∧ y ≤ z) →
      (∀ z < y, tb f (7 * z) = true → ∃ a ∈ F, y ≤ a ∧ a < 10 ∧ tb (row C a) (7 * z) = true) →
      (F.filter (· < y)).card ≤ b → s = (F.filter (y ≤ ·)).card →
      ∃ M', (M', F.card) ∈ en C y M f b s ∧ ∀ z, tb M' (7 * z) = true ↔ z ∈ F := by
  intro y
  induction y with
  | zero =>
    intro M f b s _ hM _ _ hs
    refine ⟨M, ?_, fun z => by rw [hM]; simp⟩
    rw [en_zero, hs]; simp
  | succ y ih =>
    intro M f b s hy hM hf hb hs
    rw [en_succ]
    by_cases yF : y ∈ F
    · have e1 : F.filter (· < y + 1) = insert y (F.filter (· < y)) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩; by_cases e : z = y; exacts [Or.inl e, Or.inr ⟨h1, by omega⟩]
        · rintro (rfl | ⟨h1, h2⟩); exacts [⟨yF, by omega⟩, ⟨h1, by omega⟩]
      have e2 : F.filter (y ≤ ·) = insert y (F.filter (y + 1 ≤ ·)) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩; by_cases e : z = y; exacts [Or.inl e, Or.inr ⟨h1, by omega⟩]
        · rintro (rfl | ⟨h1, h2⟩); exacts [⟨yF, by omega⟩, ⟨h1, by omega⟩]
      rw [e1, Finset.card_insert_of_notMem (by simp)] at hb
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have hfy : tb f (Nat.mul 7 y) = false := by
        rw [Bool.eq_false_iff]; intro k
        obtain ⟨a, aF, ya, a10, h1⟩ := hf y (by omega) k
        obtain ⟨z, d, e, za, d1, d2⟩ := hC a a10 _ h1
        have : z = y := by omega
        subst this
        exact hF a aF z yF za.symm d d1 d2
      simp only [hfy, Bool.cond_false]
      obtain ⟨M', h1, h2⟩ := ih (M := Nat.lor M (Nat.shiftLeft 1 (Nat.mul 7 y))) (f := Nat.lor f (row C y)) (b := b)
        (s := Nat.succ s) (by omega) (fun z => by
          rw [tb_or, Bool.or_eq_true, hM, tb_one, decide_eq_true_eq]
          constructor
          · rintro (⟨h1, h2⟩ | h)
            · exact ⟨h1, by omega⟩
            · have h : 7 * z = 7 * y := h
              have : z = y := by omega
              subst this; exact ⟨yF, le_rfl⟩
          · rintro ⟨h1, h2⟩
            by_cases e : z = y
            · exact Or.inr (by rw [e]; rfl)
            · exact Or.inl ⟨h1, by omega⟩)
        (fun z hz h => by
          rw [tb_or, Bool.or_eq_true] at h
          rcases h with h | h
          · obtain ⟨a, aF, ya, r⟩ := hf z (by omega) h; exact ⟨a, aF, by omega, r⟩
          · exact ⟨y, yF, le_rfl, by omega, h⟩) (by omega)
        (by rw [e2, Finset.card_insert_of_notMem (by simp), ← hs])
      exact ⟨M', List.mem_append_right _ h1, h2⟩
    · have e1 : F.filter (· < y + 1) = F.filter (· < y) := by
        ext z; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by have : z ≠ y := fun e => yF (e ▸ h1); omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
      have e2 : F.filter (y ≤ ·) = F.filter (y + 1 ≤ ·) := by
        ext z; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by have : z ≠ y := fun e => yF (e ▸ h1); omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
      obtain ⟨M', h1, h2⟩ := ih (M := M) (f := f) (b := b) (s := s) (by omega) (fun z => by
          rw [hM]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by
            have : z ≠ y := fun e => yF (e ▸ h1); omega⟩⟩)
        (fun z hz h => by obtain ⟨a, aF, ya, r⟩ := hf z (by omega) h; exact ⟨a, aF, by omega, r⟩)
        (by rwa [← e1]) (by rw [e2, hs])
      exact ⟨M', List.mem_append_left _ h1, h2⟩

theorem refs_spec {D' c' A n d : ℕ} : ∀ {es : List (ℕ × ℕ)} {R : List (ℕ × ℕ × ℕ)}, refs D' c' A n d es R = true →
    ∀ e ∈ es, least A n d e.1 e.2 = true → ∃ k < c', ∃ p q, same A n e.1 (entry D' k) p q = true
  | [], _, _, _, he, _ => absurd he List.not_mem_nil
  | e :: es, R, h, e', he, hl => by
    rw [refs_cons] at h
    cases k : least A n d e.1 e.2
    · rw [k, Bool.cond_false] at h
      rcases List.mem_cons.1 he with rfl | he
      · rw [k] at hl; exact absurd hl (by decide)
      · exact refs_spec h e' he hl
    · rw [k, Bool.cond_true] at h
      cases R with
      | nil => exact absurd h (by simp)
      | cons r R =>
        simp only [Bool.and_eq_true, blt_iff] at h
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨r.1, h.1.1, r.2.1, r.2.2, h.1.2⟩
        · exact refs_spec h.2 e' he hl

theorem okUps_spec {D D' c' n d : ℕ} : ∀ {Us : List Up} {k0 : ℕ}, okUps D D' c' n d k0 Us = true →
    ∀ k, k0 ≤ k → k < k0 + Us.length → ∃ U, okUp D' c' (entry D k) n d U = true
  | [], _, _, k, h1, h2 => by simp at h2; omega
  | U :: Us, k0, h, k, h1, h2 => by
    rw [okUps, Bool.and_eq_true] at h
    by_cases e : k = k0
    · exact ⟨U, e ▸ h.1⟩
    · refine okUps_spec (k0 := k0 + 1) h.2 k (by omega) ?_
      simp only [List.length_cons] at h2; omega

/-- **One more point.** -/
theorem complete_succ {D c D' c' n d d' : ℕ} (hn : n < 10) (h : Complete D c n d') (hd : d' ≤ d - 1)
    (hs : okShapes D n c = true) (hu : ∀ k < c, ∃ U, okUp D' c' (entry D k) n d U = true) : Complete D' c' (n + 1) d := by
  classical
  intro W _ G hW hsq hdeg
  have : Nonempty W := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x, hx⟩ := Finite.exists_min fun x : W => {y | G.Adj x y}.ncard
  let W' := {w // w ≠ x}
  let G' : SimpleGraph W' := G.comap Subtype.val
  have fin : ∀ s : Set W, s.Finite := fun s => s.toFinite
  -- degrees without `x`
  have dle : ∀ w : W', {y | G.Adj w.1 y}.ncard ≤ {y | G'.Adj w y}.ncard + if G.Adj x w.1 then 1 else 0 := by
    intro w
    have h1 : {y | G.Adj w.1 y} ⊆ Subtype.val '' {y | G'.Adj w y} ∪ (if G.Adj x w.1 then {x} else ∅) := by
      intro y hy
      by_cases e : y = x
      · subst e; right; rw [ite_eq_left (G.adj_symm hy)]; rfl
      · exact Or.inl ⟨⟨y, e⟩, hy, rfl⟩
    refine (Set.ncard_le_ncard h1 (fin _)).trans ((Set.ncard_union_le _ _).trans ?_)
    refine Nat.add_le_add (Set.ncard_image_le (Set.toFinite _)) ?_
    split_ifs <;> simp
  obtain ⟨k, hk, t, t1, t2⟩ := h W' G' (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hW]; rfl)
    (fun a b d e h1 h2 => hsq _ _ _ _ (fun k => h1 (Subtype.ext k)) (fun k => h2 (Subtype.ext k)))
    fun w => by
      have h1 := hdeg w.1
      have h2 := dle w
      split_ifs at h2 <;> omega
  have hA := okShape_spec (below_spec hs k hk)
  have hA' := hA.shape (by omega)
  obtain ⟨U, hU⟩ := hu k hk
  rw [okUp, Bool.and_eq_true, Bool.and_eq_true, blt_iff] at hU
  obtain ⟨u1, u2, u3⟩ := hU
  have hC := isC_of hA' u1
  have tinj : ∀ i < n, ∀ j < n, t i = t j → i = j := by
    have hsur : Function.Surjective fun i : Fin n => t i := fun w => by
      obtain ⟨i, hi, e⟩ := t1 w; exact ⟨⟨i, hi⟩, e⟩
    have hb := (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsur, by
      rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hW]; rfl⟩
    intro i hi j hj e
    exact congrArg Fin.val (hb.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e)
  -- the neighbours of `x`
  let F : Finset ℕ := (Finset.range n).filter fun i => G.Adj x (t i).1
  have mF : ∀ {i}, i ∈ F ↔ i < n ∧ G.Adj x (t i).1 := by intro i; simp [F]
  have cF : F.card = {y | G.Adj x y}.ncard := by
    rw [← Set.ncard_coe_finset F]
    refine Set.ncard_congr (fun i _ => (t i).1) (fun i hi => (mF.1 hi).2) (fun i j hi hj e => ?_) fun w hw => ?_
    · exact tinj i (mF.1 hi).1 j (mF.1 hj).1 (Subtype.ext e)
    · obtain ⟨i, hi, e⟩ := t1 ⟨w, fun e => G.loopless.irrefl x (by rw [Set.mem_ofPred_eq, e] at hw; exact hw)⟩
      exact ⟨i, mF.2 ⟨hi, by rw [e]; exact hw⟩, by rw [e]⟩
  have ad : ∀ {i j}, Ad (entry D k) i j ↔ i < n ∧ j < n ∧ G.Adj (t i).1 (t j).1 := by
    intro i j
    constructor
    · intro a
      obtain ⟨i', hi, j', hj, e⟩ := hA _ a.2.2
      have := a.2.1
      have e1 : i = i' := by omega
      have e2 : j = j' := by omega
      subst e1; subst e2
      exact ⟨hi, hj, (t2 i hi j hj).2 a.2.2⟩
    · rintro ⟨hi, hj, a⟩; exact ⟨by omega, by omega, (t2 i hi j hj).1 a⟩
  have dle' : ∀ y < n, {z | G'.Adj (t y) z}.ncard ≤ dg (entry D k) y := by
    intro y hy
    have : {z | G'.Adj (t y) z}.ncard = ((Finset.range n).filter fun i => G'.Adj (t y) (t i)).card := by
      rw [← Set.ncard_coe_finset]
      refine (Set.ncard_congr (fun i _ => t i) (fun i hi => ?_) (fun i j hi hj e => ?_) fun w hw => ?_).symm
      · exact (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      · exact tinj i (by simpa using (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1) j
          (by simpa using (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1) e
      · obtain ⟨i, hi, rfl⟩ := t1 w; exact ⟨i, by simpa using ⟨hi, hw⟩, rfl⟩
    rw [this]
    exact le_dg hA' (by omega) _ fun z hz => by
      have := Finset.mem_filter.1 hz
      exact ad.2 ⟨hy, by simpa using this.1, this.2⟩
  have small : ∀ y < n, F.card ≤ dg (entry D k) y + if G.Adj x (t y).1 then 1 else 0 := by
    intro y hy
    rw [cF]
    exact (hx _).trans ((dle (t y)).trans (Nat.add_le_add_right (dle' y hy) _))
  obtain ⟨M, hM, hMF⟩ := mem_en (A := entry D k) hC (n := n) (by omega) F (fun a ha b hb ab d a1 a2 => by
      have h1 := ad.1 a1
      have h2 := ad.1 a2
      have hab : (t a).1 ≠ (t b).1 := fun e => ab (tinj a h1.1 b h2.2.1 (Subtype.ext e))
      exact hsq x (t a).1 (t d).1 (t b).1 (fun e => (t d).2 e.symm) hab (mF.1 ha).2 h1.2.2 h2.2.2 (G.adj_symm (mF.1 hb).2))
    (y := n) (M := 0) (f := 0) (b := Nat.succ (dg (entry D k) U.y)) (s := 0) le_rfl
    (fun z => by rw [tb_zero]; simp only [Bool.false_eq_true, false_iff, not_and]; intro hz; have := (mF.1 hz).1; omega)
    (fun z _ h => by rw [tb_zero] at h; exact absurd h (by decide))
    (by
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      have := small U.y u2
      split_ifs at this <;> omega)
    (by
      rw [eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz; have := (mF.1 hz).1; omega)
  obtain ⟨k', hk', p, q, hpq⟩ := refs_spec u3 _ hM (by
    rw [least, Bool.and_eq_true, ble_iff]
    refine ⟨by rw [cF]; exact hdeg x, ?_⟩
    have : ∀ m ≤ n, below m (fun y => Nat.ble F.card (cond (tb M (Nat.mul 7 y)) (Nat.succ (dg (entry D k) y))
        (dg (entry D k) y))) = true := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        rw [below, Bool.and_eq_true]
        refine ⟨?_, ih (by omega)⟩
        rw [ble_iff]
        have h1 := small m (by omega)
        have h2 : tb M (Nat.mul 7 m) = true ↔ m ∈ F := hMF m
        by_cases e : G.Adj x (t m).1
        · rw [h2.2 (mF.2 ⟨by omega, e⟩), Bool.cond_true]; rw [ite_eq_left e] at h1; exact h1
        · rw [Bool.eq_false_iff.2 fun k => e (mF.1 (h2.1 k)).2, Bool.cond_false]; rw [ite_eq_right e] at h1; exact h1
    exact this n le_rfl)
  rw [same, Bool.and_eq_true] at hpq
  obtain ⟨h1, h2⟩ := hpq
  -- the numbering of `W`
  let T : ℕ → W := fun i => if i < n then (t i).1 else x
  have hT : ∀ i ≤ n, ∀ j ≤ n, (G.Adj (T i) (T j) ↔ ext (entry D k) n M i j = true) := by
    intro i hi j hj
    have bq : ∀ {i}, i < n → Nat.beq i n = false := fun {i} h => by
      rw [Bool.eq_false_iff]; intro e; have := Nat.eq_of_beq_eq_true e; omega
    rcases Nat.lt_or_eq_of_le hi with hi | rfl <;> rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · simp only [T, ite_eq_left hi, ite_eq_left hj, ext, bq hi, bq hj, Bool.cond_false]
      exact t2 i hi j hj
    · simp only [T, ite_eq_left hi, ext, bq hi, Nat.beq_refl, Bool.cond_false, Bool.cond_true, lt_irrefl, ite_false]
      rw [show tb M (Nat.mul 7 i) = true ↔ i ∈ F from hMF i, mF]
      exact ⟨fun h => ⟨hi, G.adj_symm h⟩, fun h => G.adj_symm h.2⟩
    · simp only [T, ite_eq_left hj, ext, bq hj, Nat.beq_refl, Bool.cond_false, Bool.cond_true, lt_irrefl, ite_false]
      rw [show tb M (Nat.mul 7 j) = true ↔ j ∈ F from hMF j, mF]
      exact ⟨fun h => ⟨hj, h⟩, fun h => h.2⟩
    · simp only [T, ext, Nat.beq_refl, Bool.cond_true, lt_irrefl, ite_false]
      exact ⟨fun h => absurd h (G.loopless.irrefl _), fun h => absurd h (by decide)⟩
  refine ⟨k', hk', fun i => T (digit q i), fun w => ?_, fun i hi j hj => ?_⟩
  · have : ∃ i ≤ n, T i = w := by
      by_cases e : w = x
      · exact ⟨n, le_rfl, by simp [T, e]⟩
      · obtain ⟨i, hi, e'⟩ := t1 ⟨w, e⟩
        exact ⟨i, hi.le, by simp [T, hi, e']⟩
    obtain ⟨i, hi, rfl⟩ := this
    have h3 := below_spec h1 i (Nat.lt_succ_of_le hi)
    simp only [Bool.and_eq_true, ble_iff] at h3
    exact ⟨digit p i, Nat.lt_succ_of_le h3.1.2, congrArg T (Nat.eq_of_beq_eq_true h3.2)⟩
  · have hq : ∀ i < n + 1, digit q i ≤ n := fun i hi => by
      have h3 := below_spec h1 i hi
      simp only [Bool.and_eq_true, ble_iff] at h3; exact h3.1.1
    have h4 := below_spec (below_spec h2 i hi) j hj
    rw [hT _ (hq i hi) _ (hq j hj)]
    simp only at h4
    change _ ↔ tb (entry D' k') (Nat.add (Nat.mul 70 i) (Nat.mul 7 j)) = true
    cases e : ext (entry D k) n M (digit q i) (digit q j)
    · rw [e, Bool.cond_false, Bool.not_eq_true'] at h4; rw [h4]
    · rw [e, Bool.cond_true] at h4; rw [h4]

end OneSide.Machine
