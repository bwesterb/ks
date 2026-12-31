import HigherCounts.Facts

/-!
# Line 52: the forest and the special edge (066h, section 3)
-/

namespace HigherCounts

/-! ### Six possible edges on four vertices -/

/-- The number of neighbours: three possible edges and the edges to the base. -/
def nb (a b c : Bool) (n : ℕ) : ℕ := a.toNat + b.toNat + c.toNat + n

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
set_option maxRecDepth 100000 in
theorem forest_table : ∀ b01 b02 b03 b12 b13 b23 : Bool, ∀ c0 c1 c2 c3 : Fin 2, c0.val + c1.val + c2.val + c3.val ≤ 1 →
    ¬(b01 && b02 && b12) → ¬(b01 && b03 && b13) → ¬(b02 && b03 && b23) → ¬(b12 && b13 && b23) →
    ¬(b01 && b12 && b23 && b03) → ¬(b01 && b13 && b23 && b02) → ¬(b02 && b12 && b13 && b03) →
    nb b01 b02 b03 c0 ≤ 2 → nb b01 b12 b13 c1 ≤ 2 → nb b02 b12 b23 c2 ≤ 2 → nb b03 b13 b23 c3 ≤ 2 →
    (nb b01 b02 b03 c0 + nb b01 b12 b13 c1 + nb b02 b12 b23 c2 + nb b03 b13 b23 c3 ≤ 6 ∧
      (nb b01 b02 b03 c0 + nb b01 b12 b13 c1 + nb b02 b12 b23 c2 + nb b03 b13 b23 c3 = 6 →
        nb b01 b02 b03 c0 ≠ 0 ∧ nb b01 b12 b13 c1 ≠ 0 ∧ nb b02 b12 b23 c2 ≠ 0 ∧ nb b03 b13 b23 c3 ≠ 0)) ∨
    (c0.val + c1.val + c2.val + c3.val = 1 ∧ nb b01 b02 b03 c0 + nb b01 b12 b13 c1 + nb b02 b12 b23 c2 + nb b03 b13 b23 c3 = 7 ∧
      (c0.val = 1 → nb b01 b02 b03 c0 = 2) ∧ (c1.val = 1 → nb b01 b12 b13 c1 = 2) ∧ (c2.val = 1 → nb b02 b12 b23 c2 = 2) ∧ (c3.val = 1 → nb b03 b13 b23 c3 = 2)) := by
  decide +kernel

theorem sub4 : ∀ f ∈ ([5, 10, 17, 24] : List (Fin 29)), f ∈ ([0, 1, 2, 5, 10, 17, 24] : List (Fin 29)) := by decide
theorem sub3 : ∀ f ∈ ([0, 1, 2] : List (Fin 29)), f ∈ ([0, 1, 2, 5, 10, 17, 24] : List (Fin 29)) := by decide

/-! ### Without the base of three centres -/

/-- The bases other than `B` that contain `u`. -/
def rest (L : Bases) (B : Finset (Fin 29)) (u : Fin 29) : Bases := L.filter fun s => !decide (s = B) && decide (u ∈ s)

theorem mem_rest {L : Bases} {B s : Finset (Fin 29)} {u : Fin 29} (h1 : s ∈ L) (h2 : s ≠ B) (h3 : u ∈ s) : s ∈ rest L B u := by simp [rest, h1, h2, h3]

theorem no_edges : ((line 52).all fun B => !([0, 1, 2, 5, 10, 17, 24].filter fun u : Fin 29 => decide (u ∈ B)).length.beq 3 || (line 52).all fun t => decide (t = B) ||
    Nat.ble ((List.finRange 29).filter fun u => decide (u ∈ t) && Nat.ble 2 (rest (line 52) B u).length).length 1) = true := by
  decide +kernel

theorem cen52 : cen (line 52) = [0, 1, 2, 5, 10, 17, 24] := by decide +kernel

/-- **After omitting the base of three centres no base contains two centres.** -/
theorem no_edges52 {B t : Finset (Fin 29)} (hB : B ∈ line 52) (h3 : B.card = 3) (hc : ∀ u ∈ B, u ∈ cen (line 52)) (ht : t ∈ line 52) (ne : t ≠ B) {u w : Fin 29} (hu : u ∈ t) (hw : w ∈ t)
    (su : 2 ≤ (rest (line 52) B u).length) (sw : 2 ≤ (rest (line 52) B w).length) : u = w := by
  have h := List.all_eq_true.1 no_edges B hB
  have e : (([0, 1, 2, 5, 10, 17, 24] : List (Fin 29)).filter fun u => decide (u ∈ B)).length = 3 := by
    rw [← h3, ← List.toFinset_card_of_nodup (List.Nodup.filter _ (by decide))]
    congr 1; ext u
    rw [cen52] at hc
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hc u h, h⟩⟩
  rw [e] at h
  have h : ∀ x ∈ line 52, x = B ∨ ((List.finRange 29).filter fun u => decide (u ∈ x) && Nat.ble 2 (rest (line 52) B u).length).length ≤ 1 := by simpa using h
  have h := (h t ht).resolve_left ne
  by_contra n
  have : ({u, w} : Finset (Fin 29)) ⊆ ((List.finRange 29).filter fun u => decide (u ∈ t) && Nat.ble 2 (rest (line 52) B u).length).toFinset := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq]
    rcases hv with rfl | rfl
    exacts [⟨hu, su⟩, ⟨hw, sw⟩]
  have := (Finset.card_le_card this).trans (List.toFinset_card_le _)
  rw [Finset.card_pair n] at this
  omega

end HigherCounts

open Classical TriangleRules

namespace HigherCounts

open EndPrices (IsShared zz mm qq kk partners bases mem_bases)
open EndpointCaps (Sh mem_Sh)

/-! ### The data of the line -/

theorem codes52 : codesOf (line 52) = [20, 20, 20, 0, 0, 0, 0] := by decide +kernel
theorem base52 : ({0, 1, 2} : Finset (Fin 29)) ∈ line 52 := by decide +kernel
theorem mem_outside {V : Type} [Fintype V] {G : SimpleGraph V} {t : Finset V} {v : V} (h : v ∈ OrdinaryInteriors.outside G t) :
    TwoThreefold.mul G v = 2 ∧ ∀ u ∈ t, ¬G.Adj u v := (Finset.mem_filter.1 h).2

theorem shared_erase {V : Type} {T : Finset (Finset V)} {B : Finset V} {u : V} (h : SharedWinner.Shared (T.erase B) u) {l : List (Finset V)}
    (hl : ∀ s ∈ T, s ≠ B → u ∈ s → s ∈ l) : 2 ≤ l.length := by
  unfold SharedWinner.Shared SharedWinner.basesAt at h
  refine h.trans ((Finset.card_le_card fun s hs => ?_).trans (List.toFinset_card_le l))
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
  obtain ⟨h3, h4⟩ := Finset.mem_erase.1 h1
  exact List.mem_toFinset.2 (hl s h4 h3 h2)

theorem graph_erase {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {B : Finset V} {i j : DecidableEq (Finset V)} (h : GraphUncolourable G (@Finset.erase _ i T B)) :
    GraphUncolourable G (@Finset.erase _ j T B) := by rwa [Subsingleton.elim j i]

theorem mem_erase' {V : Type} {T : Finset (Finset V)} {B t : Finset V} (h : t ∈ T.erase B) : t ≠ B ∧ t ∈ T := Finset.mem_erase.1 h

section
variable {y : Fin 29 → E} (D : Good (line 52)) (Y : Sys (line 52) y)

local notation "𝔾" => orthGraph y

/-- One extra pair, counted. -/
noncomputable def pb (y : Fin 29 → E) (v u : Fin 29) : Bool := decide (Partner (orthGraph y) v u)

include D Y

theorem qq52 (v : Fin 29) : qq 𝔾 v = (pb y v 0).toNat + (pb y v 1).toNat + (pb y v 2).toNat + (pb y v 5).toNat + (pb y v 10).toNat + (pb y v 17).toNat + (pb y v 24).toNat := by
  have h : qq 𝔾 v = ∑ u ∈ Sh 𝔾, (pb y v u).toNat := by
    unfold qq
    have : ∀ u, (pb y v u).toNat = if Partner 𝔾 v u then 1 else 0 := fun u => by unfold pb; by_cases h : Partner 𝔾 v u <;> simp [h]
    simp only [this]
    rw [← Finset.card_filter]
    congr 1; ext u
    rw [Finset.mem_filter, Finset.mem_filter, mem_Sh, partners, Finset.mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Finset.mem_univ _, h.2⟩, h.1⟩⟩
  rw [h, sum_cen D Y, cen52]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem pb_symm (v u : Fin 29) : pb y v u = pb y u v := by
  unfold pb; exact decide_eq_decide.2 ⟨EndPrices.partner_symm, EndPrices.partner_symm⟩

theorem pb_same {t : Finset (Fin 29)} (ht : t ∈ line 52) {v u : Fin 29} (hv : v ∈ t) (hu : u ∈ t) : pb y v u = false := decide_eq_false (not_partner D Y ht hv hu)

theorem pb_self (v : Fin 29) : pb y v v = false := decide_eq_false fun h => h.1.ne rfl

/-- No triangle of extra pairs. -/
theorem no_tri {a b c : Fin 29} : ¬(pb y a b && pb y a c && pb y b c) := by
  intro h
  simp only [Bool.and_eq_true, pb, decide_eq_true_eq] at h
  exact h.1.1.2 ⟨c, h.1.2.1, h.2.1⟩

/-- No square. -/
theorem no_sq {a b c d : Fin 29} (ac : a ≠ c) (bd : b ≠ d) : ¬(pb y a b && pb y b c && pb y c d && pb y a d) := by
  intro h
  simp only [Bool.and_eq_true, pb, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact (flat12 D Y).sq a c b d ac bd h1.1 h4.1 h2.1.symm h3.1

/-- A ray outside the base `{0, 1, 2}` has at most one neighbour in it. -/
theorem one_into {f : Fin 29} (hf : f ∉ ({0, 1, 2} : Finset (Fin 29))) : (pb y f 0).toNat + (pb y f 1).toNat + (pb y f 2).toNat ≤ 1 := by
  have hb : ({0, 1, 2} : Finset (Fin 29)) ∈ bases 𝔾 := by rw [Y.eq]; exact List.mem_toFinset.2 base52
  have h : ∀ a ∈ ({0, 1, 2} : Finset (Fin 29)), ∀ b ∈ ({0, 1, 2} : Finset (Fin 29)), a ≠ b → ¬(pb y f a = true ∧ pb y f b = true) := fun a ha b hb' ab ⟨h1, h2⟩ =>
    hf (EndPrices.mem_of_two (flat12 D Y).sq hb ha hb' ab (of_decide_eq_true h1).1 (of_decide_eq_true h2).1)
  have h01 := h 0 (by simp) 1 (by simp) (by decide)
  have h02 := h 0 (by simp) 2 (by simp) (by decide)
  have h12 := h 1 (by simp) 2 (by simp) (by decide)
  revert h01 h02 h12
  generalize pb y f 0 = a; generalize pb y f 1 = b; generalize pb y f 2 = c
  revert a b c; decide

/-- **`h ≤ 1`**, by the second part of 056av. -/
theorem h_le (T : OrdinaryInteriors.Three) :
    ((pb y 5 0).toNat + (pb y 5 1).toNat + (pb y 5 2).toNat) + ((pb y 10 0).toNat + (pb y 10 1).toNat + (pb y 10 2).toNat) +
      ((pb y 17 0).toNat + (pb y 17 1).toNat + (pb y 17 2).toNat) + ((pb y 24 0).toNat + (pb y 24 1).toNat + (pb y 24 2).toNat) ≤ 1 := by
  have S := flat12 D Y
  have hb : ({0, 1, 2} : Finset (Fin 29)) ∈ bases 𝔾 := by rw [Y.eq]; exact List.mem_toFinset.2 base52
  have two : ∀ v, TwoThreefold.mul 𝔾 v = 2 ↔ v ∈ cen (line 52) := fun v => by
    rw [mem_cen, ← numBases_eq' D Y]; exact Iff.rfl
  have h := T y ⟨Y.ks, by simp, S.twelve, fun v => (S.flat v).elim (fun h => (show TwoThreefold.mul 𝔾 v = 1 from h).le.trans (by norm_num)) fun h => (show TwoThreefold.mul 𝔾 v = 2 from h).le⟩
    (by simp) {0, 1, 2} hb fun v hv => (two v).2 (by rw [cen52]; revert v; decide)
  let c : Fin 29 → ℕ := fun f => (pb y f 0).toNat + (pb y f 1).toNat + (pb y f 2).toNat
  have hsub : OrdinaryInteriors.outside 𝔾 {0, 1, 2} ⊆ (([5, 10, 17, 24] : List (Fin 29)).toFinset.filter fun f => c f = 0) := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_outside hv
    have h3 := (two v).1 h1
    rw [cen52] at h3
    have out : v ∉ ({0, 1, 2} : Finset (Fin 29)) := fun hm => by
      obtain ⟨w, hw, hn⟩ : ∃ w ∈ ({0, 1, 2} : Finset (Fin 29)), w ≠ v := by
        by_cases e : v = 0
        · exact ⟨1, by simp, by rw [e]; decide⟩
        · exact ⟨0, by simp, Ne.symm e⟩
      exact h2 w hw ((mem_bases.1 hb).1 (Finset.mem_coe.2 hw) (Finset.mem_coe.2 hm) hn)
    have z : ∀ w ∈ ({0, 1, 2} : Finset (Fin 29)), pb y v w = false := fun w hw => decide_eq_false fun h => h2 w hw h.1.symm
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at h3 out ⊢
      tauto
    · simp only [c]; rw [z 0 (by simp), z 1 (by simp), z 2 (by simp)]; rfl
  have h' := h.trans (Finset.card_le_card hsub)
  have l1 : ∀ f ∈ ([5, 10, 17, 24] : List (Fin 29)), c f ≤ 1 := fun f hf => one_into D Y (by revert f; decide)
  have a1 := l1 5 (by simp); have a2 := l1 10 (by simp); have a3 := l1 17 (by simp); have a4 := l1 24 (by simp)
  change c 5 + c 10 + c 17 + c 24 ≤ 1
  have e : (([5, 10, 17, 24] : List (Fin 29)).toFinset.filter fun f => c f = 0).card = (if c 5 = 0 then 1 else 0) + ((if c 10 = 0 then 1 else 0) + ((if c 17 = 0 then 1 else 0) + if c 24 = 0 then 1 else 0)) := by
    rw [Finset.card_filter, List.sum_toFinset _ (by decide)]
    simp
  rw [e] at h'
  split_ifs at h' <;> omega

theorem pick (s : Fin 29) (h : (pb y s 0).toNat + (pb y s 1).toNat + (pb y s 2).toNat = 1) : ∃ t ∈ ([0, 1, 2] : List (Fin 29)), Partner 𝔾 s t := by
  by_contra hn
  have z : ∀ t ∈ ([0, 1, 2] : List (Fin 29)), pb y s t = false := fun t ht => decide_eq_false fun h => hn ⟨t, ht, h⟩
  have z0 := z 0 (by simp); have z1 := z 1 (by simp); have z2 := z 2 (by simp)
  rw [z0, z1, z2] at h
  exact absurd h (by decide)

attribute [local irreducible] code line cen in
set_option maxHeartbeats 1000000 in
/-- **The two cases of section 3.**  In the second there is a special edge `s`, `t`. -/
theorem cases52 (T : OrdinaryInteriors.Three) (C : Codes y (code (line 52))) (F : fits (codesOf (line 52)) ((cen (line 52)).map (mm 𝔾)) ((cen (line 52)).map (qq 𝔾)) = true) :
    cond (some false) (codesOf (line 52)) ((cen (line 52)).map (mm 𝔾)) ((cen (line 52)).map (qq 𝔾)) = true ∨
    (cond (some true) (codesOf (line 52)) ((cen (line 52)).map (mm 𝔾)) ((cen (line 52)).map (qq 𝔾)) = true ∧
      ∃ s t, IsShared 𝔾 s ∧ IsShared 𝔾 t ∧ Partner 𝔾 s t ∧ code (line 52) s = 0 ∧ mm 𝔾 s = 2 ∧ qq 𝔾 s = 2 ∧ code (line 52) t = 20 ∧ mm 𝔾 t = 1 ∧ qq 𝔾 t = 1) := by
  have hh := h_le D Y T
  have cd : ∀ f ∈ ([5, 10, 17, 24] : List (Fin 29)), code (line 52) f = 0 := by decide +kernel
  have cd' : ∀ f ∈ ([0, 1, 2] : List (Fin 29)), code (line 52) f = 20 := by decide +kernel
  have sh : ∀ f ∈ cen (line 52), IsShared 𝔾 f := fun f hf => (isShared D Y).2 hf
  rw [cen52] at sh
  -- the bounds from `k ≤ 4`
  have two : ∀ f ∈ ([5, 10, 17, 24] : List (Fin 29)), 2 ≤ mm 𝔾 f ∧ mm 𝔾 f + qq 𝔾 f ≤ 4 ∧ qq 𝔾 f ≤ 2 := fun f hf => by
    have hs := sh f (sub4 f hf)
    have h1 := C.low f hs; have h2 := C.load f hs
    rw [cd f hf] at h1; unfold kk at h2
    have : lo 0 = 2 := rfl
    have := EndPrices.qq_le (G := 𝔾) f
    omega
  have one : ∀ f ∈ ([0, 1, 2] : List (Fin 29)), 1 ≤ mm 𝔾 f ∧ mm 𝔾 f + qq 𝔾 f ≤ 2 := fun f hf => by
    have hs := sh f (sub3 f hf)
    have h1 := C.low f hs; have h2 := C.load f hs; have h3 := C.mates f hs
    rw [cd' f hf] at h1 h3; unfold kk at h2
    have : lo 20 = 1 := rfl
    omega
  have q5 := qq52 D Y 5; have q10 := qq52 D Y 10; have q17 := qq52 D Y 17; have q24 := qq52 D Y 24
  have q0 := qq52 D Y 0; have q1 := qq52 D Y 1; have q2 := qq52 D Y 2
  rw [pb_self D Y, pb_same D Y base52 (v := 0) (u := 1) (by simp) (by simp), pb_same D Y base52 (v := 0) (u := 2) (by simp) (by simp)] at q0
  rw [pb_self D Y, pb_same D Y base52 (v := 1) (u := 0) (by simp) (by simp), pb_same D Y base52 (v := 1) (u := 2) (by simp) (by simp)] at q1
  rw [pb_self D Y, pb_same D Y base52 (v := 2) (u := 0) (by simp) (by simp), pb_same D Y base52 (v := 2) (u := 1) (by simp) (by simp)] at q2
  rw [pb_symm D Y 0 5, pb_symm D Y 0 10, pb_symm D Y 0 17, pb_symm D Y 0 24] at q0
  rw [pb_symm D Y 1 5, pb_symm D Y 1 10, pb_symm D Y 1 17, pb_symm D Y 1 24] at q1
  rw [pb_symm D Y 2 5, pb_symm D Y 2 10, pb_symm D Y 2 17, pb_symm D Y 2 24] at q2
  rw [pb_self D Y] at q5 q10 q17 q24
  rw [pb_symm D Y 10 5] at q10
  rw [pb_symm D Y 17 5, pb_symm D Y 17 10] at q17
  rw [pb_symm D Y 24 5, pb_symm D Y 24 10, pb_symm D Y 24 17] at q24
  simp only [Bool.toNat_false, zero_add, add_zero] at q5 q10 q17 q24 q0 q1 q2
  have w5 := two 5 (by simp); have w10 := two 10 (by simp); have w17 := two 17 (by simp); have w24 := two 24 (by simp)
  have c5 := one_into D Y (f := 5) (by decide); have c10 := one_into D Y (f := 10) (by decide); have c17 := one_into D Y (f := 17) (by decide); have c24 := one_into D Y (f := 24) (by decide)
  have key := forest_table (pb y 5 10) (pb y 5 17) (pb y 5 24) (pb y 10 17) (pb y 10 24) (pb y 17 24) ⟨_, Nat.lt_succ_of_le c5⟩ ⟨_, Nat.lt_succ_of_le c10⟩ ⟨_, Nat.lt_succ_of_le c17⟩ ⟨_, Nat.lt_succ_of_le c24⟩
    hh (no_tri D Y) (no_tri D Y) (no_tri D Y) (no_tri D Y) (no_sq D Y (by decide) (by decide))
    (by have := no_sq D Y (a := 5) (b := 10) (c := 24) (d := 17) (by decide) (by decide); rwa [pb_symm D Y 24 17] at this)
    (by have := no_sq D Y (a := 5) (b := 17) (c := 10) (d := 24) (by decide) (by decide); rwa [pb_symm D Y 17 10] at this)
  simp only [nb] at key
  replace key := key (by omega) (by omega) (by omega) (by omega)
  have eq : (cen (line 52)).map (qq 𝔾) = [qq 𝔾 0, qq 𝔾 1, qq 𝔾 2, qq 𝔾 5, qq 𝔾 10, qq 𝔾 17, qq 𝔾 24] := by rw [cen52]; rfl
  have em : (cen (line 52)).map (mm 𝔾) = [mm 𝔾 0, mm 𝔾 1, mm 𝔾 2, mm 𝔾 5, mm 𝔾 10, mm 𝔾 17, mm 𝔾 24] := by rw [cen52]; rfl
  unfold cond
  rw [F, Bool.true_and, Bool.true_and]
  unfold sect3
  rw [codes52, eq, em]
  simp only [s3, List.zip_cons_cons, List.zip_nil_right, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil, ite_true, OfNat.ofNat_ne_zero, ite_false, false_and, true_and]
  rcases key with ⟨k1, k2⟩ | ⟨k0, k1, k5, k10, k17, k24⟩
  · left
    have z : qq 𝔾 5 + (qq 𝔾 10 + (qq 𝔾 17 + (qq 𝔾 24 + 0))) = 6 → qq 𝔾 5 ≠ 0 ∧ qq 𝔾 10 ≠ 0 ∧ qq 𝔾 17 ≠ 0 ∧ qq 𝔾 24 ≠ 0 := fun h => by
      obtain ⟨a, b, c, d⟩ := k2 (by omega); refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Bool.not_eq_true', Nat.beq_eq, Bool.false_eq_true, ite_false]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_cases h : qq 𝔾 5 + (qq 𝔾 10 + (qq 𝔾 17 + (qq 𝔾 24 + 0))) = 6
    · right; obtain ⟨a, b, c, d⟩ := z h; simp [a, b, c, d]
    · left; rw [← Bool.not_eq_true, Nat.beq_eq]; omega
  · right
    refine ⟨?_, ?_⟩
    · simp only [Bool.and_eq_true, Nat.beq_eq, ite_true]; exact ⟨by omega, by omega⟩
    -- the special edge
    have edge : ∀ s ∈ ([5, 10, 17, 24] : List (Fin 29)), ∀ t ∈ ([0, 1, 2] : List (Fin 29)), Partner 𝔾 s t → qq 𝔾 s = 2 →
        ∃ s t, IsShared 𝔾 s ∧ IsShared 𝔾 t ∧ Partner 𝔾 s t ∧ code (line 52) s = 0 ∧ mm 𝔾 s = 2 ∧ qq 𝔾 s = 2 ∧ code (line 52) t = 20 ∧ mm 𝔾 t = 1 ∧ qq 𝔾 t = 1 := by
      intro s hs t ht st q
      have s1 := sh s (sub4 s hs)
      have t1 := sh t (sub3 t ht)
      have a := two s hs; have b := one t ht
      have : 1 ≤ qq 𝔾 t := Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, EndPrices.partner_symm st⟩, s1⟩⟩
      exact ⟨s, t, s1, t1, st, cd s hs, by omega, q, cd' t ht, by omega, by omega⟩
    have which : (pb y 5 0).toNat + (pb y 5 1).toNat + (pb y 5 2).toNat = 1 ∨ (pb y 10 0).toNat + (pb y 10 1).toNat + (pb y 10 2).toNat = 1 ∨
        (pb y 17 0).toNat + (pb y 17 1).toNat + (pb y 17 2).toNat = 1 ∨ (pb y 24 0).toNat + (pb y 24 1).toNat + (pb y 24 2).toNat = 1 := by omega
    rcases which with h | h | h | h
    · obtain ⟨t, ht, st⟩ := pick D Y 5 h; exact edge 5 (by simp) t ht st (by have := k5 h; omega)
    · obtain ⟨t, ht, st⟩ := pick D Y 10 h; exact edge 10 (by simp) t ht st (by have := k10 h; omega)
    · obtain ⟨t, ht, st⟩ := pick D Y 17 h; exact edge 17 (by simp) t ht st (by have := k17 h; omega)
    · obtain ⟨t, ht, st⟩ := pick D Y 24 h; exact edge 24 (by simp) t ht st (by have := k24 h; omega)

theorem twenty52 (H : RedundantBase) (h32 : ThreeLoose.numExtra 𝔾 ≤ 32) : ∀ v ∈ cen (line 52), code (line 52) v = 20 → 1 ≤ mm 𝔾 v := by
  intro v hv h
  by_contra h0
  obtain ⟨B, hB, hc, hG⟩ := twenty D Y hv h (by omega)
  have hb : B ∈ bases 𝔾 := by rw [Y.eq]; exact List.mem_toFinset.2 hB
  have h1 := (H y (by simp) (flat12 D Y) B hb (fun v hv => (isShared D Y).2 (hc v hv)) (graph_erase hG)).2
  have key : ∀ u, ∀ s ∈ bases 𝔾, s ≠ B → u ∈ s → s ∈ rest (line 52) B u := fun u s h1 h2 h3 => by
    rw [Y.eq] at h1; exact mem_rest (List.mem_toFinset.1 h1) h2 h3
  have h2 := h1 (fun t ht u hu w hw su sw => by
    obtain ⟨h3, h4⟩ := mem_erase' ht
    rw [Y.eq] at h4
    exact no_edges52 hB (mem_bases.1 hb).card_eq hc (List.mem_toFinset.1 h4) h3 hu hw (shared_erase su (key u)) (shared_erase sw (key w)))
  omega

end

end HigherCounts
