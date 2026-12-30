import SharedOnce.Paths
import SharedOnce.Statement
import FlatBudget.Budget
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! # The candidate charge with shared rays counted once (section 3 of 045c) -/

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget (extraGraph sharedIn Flat mem_through)

namespace SharedOnce

/-! ### Odd cycles -/

section
variable {V : Type} {K : SimpleGraph V}

/-- A graph that is not two-colourable has an odd cycle. -/
lemma odd_ring (h : ¬K.Colorable 2) : ∃ k, 1 < k ∧ Odd k ∧ ∃ v : ZMod k → V, Function.Injective v ∧ ∀ i, K.Adj (v i) (v (i + 1)) := by
  rw [SimpleGraph.two_colorable_iff_forall_loop_even] at h
  push Not at h
  have ex : ∃ n, ∃ (u : V) (w : K.Walk u u), w.length = n ∧ Odd n := by
    obtain ⟨u, w, h⟩ := h; exact ⟨_, u, w, rfl, Nat.not_even_iff_odd.1 h⟩
  obtain ⟨u, w, len, od⟩ := Nat.find_spec ex
  have least : ∀ (z : V) (q : K.Walk z z), Odd q.length → Nat.find ex ≤ q.length := fun z q hq => Nat.find_min' ex ⟨z, q, rfl, hq⟩
  set k := Nat.find ex with hk
  have k1 : k ≠ 1 := fun h => K.loopless.irrefl _ (SimpleGraph.Walk.adj_of_length_eq_one (len.trans h))
  have k1 : 1 < k := by have := od.pos; omega
  have : NeZero k := ⟨by omega⟩
  have inj : ∀ a b, a < b → b < k → w.getVert a ≠ w.getVert b := by
    intro a b ab bk e
    let q1 : K.Walk (w.getVert a) (w.getVert a) := ((w.drop a).take (b - a)).copy rfl (by
      rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_cancel' ab.le, e])
    let q2 : K.Walk u u := ((w.take a).copy rfl e).append (w.drop b)
    have l1 : q1.length = b - a := by
      simp only [q1, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]; omega
    have l2 : q2.length = a + (k - b) := by
      simp only [q2, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
      omega
    rcases Nat.even_or_odd (b - a) with h | h
    · have : Odd (a + (k - b)) := by
        rcases h with ⟨c, h⟩; rcases od with ⟨d, h'⟩; exact ⟨d - c, by omega⟩
      have := least _ q2 (l2 ▸ this); omega
    · have := least _ q1 (l1 ▸ h); omega
  refine ⟨k, k1, od, fun i => w.getVert i.val, fun i j h => ?_, fun i => ?_⟩
  · refine ZMod.val_injective k ?_
    rcases lt_trichotomy i.val j.val with l | l | l
    · exact absurd h (inj _ _ l (ZMod.val_lt j))
    · exact l
    · exact absurd h.symm (inj _ _ l (ZMod.val_lt i))
  · have a := w.adj_getVert_succ (i := i.val) (by rw [len]; exact ZMod.val_lt i)
    have e : w.getVert (i + 1).val = w.getVert (i.val + 1) := by
      rw [ZMod.val_add, ZMod.val_one'' (by omega)]
      rcases Nat.lt_or_ge (i.val + 1) k with l | l
      · rw [Nat.mod_eq_of_lt l]
      · have : i.val + 1 = k := by have := ZMod.val_lt i; omega
        rw [this, Nat.mod_self, SimpleGraph.Walk.getVert_zero, ← len, SimpleGraph.Walk.getVert_length]
    show K.Adj (w.getVert i.val) (w.getVert (i + 1).val)
    rw [e]; exact a

end

section
variable {V : Type} (G : SimpleGraph V) (T : Finset (Finset V)) (C : Finset V)

/-- Two candidates in a common base. -/
def pairG : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ∈ C ∧ v ∈ C ∧ ∃ A ∈ T, u ∈ A ∧ v ∈ A
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, by obtain ⟨A, a, b, c⟩ := h.2.2.2; exact ⟨A, a, c, b⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two candidates that are an extra pair. -/
noncomputable def extraC [Fintype V] : SimpleGraph V where
  Adj u v := (extraGraph G T).Adj u v ∧ u ∈ C ∧ v ∈ C
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => (extraGraph G T).loopless.irrefl v h.1⟩

end

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {C : Finset V}
  (hL : FlatBudget.Linear T) (hC : ∀ t ∈ T, (t ∩ C).card = 1 ∨ (t ∩ C).card = 2)

include hC in
omit [Fintype V] in
lemma third {A : Finset V} (hA : A ∈ T) {u v w : V} (uA : u ∈ A) (vA : v ∈ A) (wA : w ∈ A) (uC : u ∈ C) (vC : v ∈ C) (wC : w ∈ C)
    (uv : u ≠ v) (wv : w ≠ v) : u = w := by
  by_contra n
  have : ({u, v, w} : Finset V) ⊆ A ∩ C := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact Finset.mem_inter.2 ⟨by assumption, by assumption⟩
  have := Finset.card_le_card this
  rw [Finset.card_eq_three.2 ⟨u, v, w, uv, n, wv.symm, rfl⟩] at this
  rcases hC A hA with h | h <;> omega

include hL hC in
/-- The degree is the number of bases with a second candidate. -/
lemma degree_pair {v : V} (hv : v ∈ C) : (pairG T C).degree v = {A ∈ through T v | ∃ w ∈ A, w ∈ C ∧ w ≠ v}.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  have ex : ∀ A ∈ {A ∈ through T v | ∃ w ∈ A, w ∈ C ∧ w ≠ v}, ∃ w ∈ A, w ∈ C ∧ w ≠ v := fun A hA => (Finset.mem_filter.1 hA).2
  choose f f1 f2 f3 using ex
  have th : ∀ A ∈ {A ∈ through T v | ∃ w ∈ A, w ∈ C ∧ w ≠ v}, A ∈ T ∧ v ∈ A := fun A hA => mem_through.1 (Finset.mem_filter.1 hA).1
  refine Finset.card_bij f (fun A hA => ?_) (fun A hA B hB e => ?_) fun w hw => ?_
  · exact (SimpleGraph.mem_neighborFinset _ _ _).2 ⟨(f3 A hA).symm, hv, f2 A hA, A, (th A hA).1, (th A hA).2, f1 A hA⟩
  · exact hL.eq (th A hA).1 (th B hB).1 (f3 A hA) (f1 A hA) (th A hA).2 (e ▸ f1 B hB) (th B hB).2
  · obtain ⟨n, -, wC, A, hA, vA, wA⟩ := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
    have hA' : A ∈ {A ∈ through T v | ∃ w ∈ A, w ∈ C ∧ w ≠ v} := Finset.mem_filter.2 ⟨mem_through.2 ⟨hA, vA⟩, w, wA, wC, n.symm⟩
    exact ⟨A, hA', third hC hA (f1 A hA') vA wA (f2 A hA') hv wC (f3 A hA') n.symm⟩

include hL hC in
lemma degree_marked {v : V} (hv : v ∈ C) (h : Marked T C v) : (pairG T C).degree v + 1 ≤ (through T v).card := by
  obtain ⟨A, hA, vA, o⟩ := h
  rw [degree_pair hL hC hv]
  refine Finset.card_lt_card (Finset.filter_ssubset.2 ⟨A, mem_through.2 ⟨hA, vA⟩, ?_⟩)
  rintro ⟨w, wA, wC, n⟩; exact n (o w wA wC)

include hL hC in
lemma degree_unmarked {v : V} (hv : v ∈ C) (h : ¬Marked T C v) : (pairG T C).degree v = (through T v).card := by
  rw [degree_pair hL hC hv, Finset.filter_true_of_mem]
  intro A hA
  by_contra n
  push Not at n
  exact h ⟨A, (mem_through.1 hA).1, (mem_through.1 hA).2, n⟩

lemma degree_extraC {v : V} (hv : v ∈ C) : (extraC G T C).degree v = rivals G T C v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, rivals]
  congr 1; ext w
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
  exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, hv, h.1⟩⟩

lemma degree_zero {K : SimpleGraph V} {v : V} (h : ∀ w, ¬K.Adj v w) : K.degree v = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun w hw => h w ((SimpleGraph.mem_neighborFinset _ _ _).1 hw)

include hL hC in
/-- The charge of the graph theorem is at most the charge of the table. -/
lemma val_le (hF : Flat T) (v : V) : val (pairG T C) (extraC G T C) (fun v => v ∈ C ∧ Marked T C v) v ≤
    if v ∈ C ∧ Covered T v then twiceCharge G T C v else 0 := by
  by_cases h : v ∈ C ∧ Covered T v
  swap
  · have a : (pairG T C).degree v = 0 := degree_zero fun w hw => h ⟨hw.2.1, by obtain ⟨A, hA, vA, -⟩ := hw.2.2.2; exact ⟨A, hA, vA⟩⟩
    have b : (extraC G T C).degree v = 0 := degree_zero fun w hw => h ⟨hw.2.1, hw.1.2.1⟩
    have c : ¬(v ∈ C ∧ Marked T C v) := fun hh => h ⟨hh.1, by obtain ⟨A, hA, vA, -⟩ := hh.2; exact ⟨A, hA, vA⟩⟩
    unfold val
    rw [ite_eq_left ⟨c, by omega⟩, b]; exact Nat.zero_le _
  rw [ite_eq_left h]
  obtain ⟨hv, cv⟩ := h
  have t1 := FlatBudget.covered_iff.1 cv
  have t2 : (through T v).card ≤ 2 := hF v
  unfold val twiceCharge
  rw [degree_extraC hv]
  by_cases m : Marked T C v
  · rw [ite_eq_right (fun h => h.1 ⟨hv, m⟩)]
    have d := degree_marked hL hC hv m
    by_cases s : Shared T v
    · rw [ite_eq_left s]
      refine Nat.add_le_add_left ?_ _
      by_cases j : Joined T C v
      · rw [show (if Marked T C v ∧ Joined T C v then 1 else 0) = 1 from ite_eq_left ⟨m, j⟩]; split_ifs <;> omega
      · rw [ite_eq_right]
        · exact Nat.zero_le _
        rintro ⟨-, w, hw, g⟩
        obtain ⟨n, -, wC, A, hA, vA, wA⟩ := hw
        refine j ⟨A, hA, vA, w, wA, wC, n.symm, ?_⟩
        rw [FlatBudget.shared_iff]
        have : 0 < (pairG T C).degree w := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.2 ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).2 ⟨n.symm, wC, hv, A, hA, wA, vA⟩⟩
        rcases g with g | g
        · have := degree_marked hL hC wC g.2; omega
        · by_cases mw : Marked T C w
          · have := degree_marked hL hC wC mw; omega
          · have := degree_unmarked hL hC wC mw; omega
    · rw [ite_eq_right s, ite_eq_left m, ite_eq_right, add_zero]
      rintro ⟨-, w, hw, -⟩
      rw [FlatBudget.shared_iff] at s
      have : 0 < (pairG T C).degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.2 ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).2 hw⟩
      omega
  · have d := degree_unmarked hL hC hv m
    by_cases s : Shared T v
    · have := FlatBudget.shared_iff.1 s
      rw [ite_eq_right (by omega), ite_eq_left s, ite_eq_right (fun h => m h.1.2), ite_eq_right (fun h => m h.1)]
    · rw [ite_eq_right s, ite_eq_right m]
      rw [FlatBudget.shared_iff] at s
      rw [ite_eq_left ⟨fun h => m h.2, by omega⟩]

end

/-- **Section 3 of 045c.** -/
theorem charge : ChargeTheorem := by
  intro V _ G T C hT hL hF hC hodd unc
  have col : (pairG T C).Colorable 2 := by
    by_contra hc
    obtain ⟨k, k1, od, v, vi, adj⟩ := odd_ring hc
    choose n vC vC' B hB l r using adj
    have : NeZero k := ⟨by omega⟩
    have two : (1 : ZMod k) + 1 ≠ 0 := by
      intro h
      have h : ((2 : ℕ) : ZMod k) = 0 := by push_cast; rw [← h]; norm_num
      rw [ZMod.natCast_eq_zero_iff] at h
      have := Nat.le_of_dvd (by norm_num) h
      obtain ⟨m, hm⟩ := od; omega
    obtain ⟨i, hi⟩ := hodd k B v ⟨k1, od, fun i j e => by
      by_contra ne
      have a : v j = v (i + 1) := (third hC (hB i) (e ▸ l j) (l i) (r i) (vC j) (vC i) (vC' i) (vi.ne (Ne.symm ne)) (n i).symm)
      have b : v i = v (j + 1) := (third hC (hB j) (e ▸ l i) (l j) (r j) (vC i) (vC j) (vC' j) (vi.ne ne) (n j).symm)
      have a := vi a; have b := vi b
      rw [a, add_assoc] at b
      exact two (by simpa using b), vi, hB, l, r⟩
    exact hi (vC i)
  obtain ⟨c⟩ := col
  have p := paths (K := pairG T C) (X := extraC G T C) (mk := fun v => v ∈ C ∧ Marked T C v) (c := fun v => decide (c v = 0))
    (fun v => by
      by_cases hv : v ∈ C
      · have : (through T v).card ≤ 2 := hF v
        by_cases m : Marked T C v
        · have := degree_marked hL hC hv m; omega
        · rw [degree_unmarked hL hC hv m]; exact this
      · rw [degree_zero (K := pairG T C) fun w hw => hv hw.2.1]; exact Nat.zero_le _)
    (fun v h => by have := degree_marked hL hC h.1 h.2; have : (through T v).card ≤ 2 := hF v; omega)
    (fun u v h => by
      have := c.valid h
      revert this; generalize c u = p; generalize c v = q; revert p q; decide)
    (fun S h1 h2 => by
      by_contra no
      push Not at no
      obtain ⟨A, hA, miss⟩ := unc {v | v ∈ S ∧ v ∈ C ∧ Covered T v} (by
        rintro u ⟨uS, uC, cu⟩ v ⟨vS, vC, cv⟩ h
        by_cases e : ∃ A ∈ T, u ∈ A ∧ v ∈ A
        · exact (h2 u v ⟨h.ne, uC, vC, e⟩).1 uS vS
        · push Not at e
          exact no u uS v vS ⟨⟨⟨h, e⟩, cu, cv⟩, uC, vC⟩)
      rcases hC A hA with h | h
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h
        have vm : v ∈ A ∩ C := by rw [hv]; simp
        obtain ⟨vA, vC⟩ := Finset.mem_inter.1 vm
        refine miss v vA ⟨h1 v ⟨vC, A, hA, vA, fun w wA wC => ?_⟩, vC, A, hA, vA⟩
        have : w ∈ A ∩ C := Finset.mem_inter.2 ⟨wA, wC⟩
        rw [hv] at this; exact Finset.mem_singleton.1 this
      · obtain ⟨u, v, uv, e⟩ := Finset.card_eq_two.1 h
        have um : u ∈ A ∩ C := by rw [e]; simp
        have vm : v ∈ A ∩ C := by rw [e]; simp
        obtain ⟨uA, uC⟩ := Finset.mem_inter.1 um
        obtain ⟨vA, vC⟩ := Finset.mem_inter.1 vm
        have := h2 u v ⟨uv, uC, vC, A, hA, uA, vA⟩
        by_cases uS : u ∈ S
        · exact miss u uA ⟨uS, uC, A, hA, uA⟩
        · exact miss v vA ⟨by by_contra vS; exact uS (this.2 vS), vC, A, hA, vA⟩)
  refine p.trans ((Finset.sum_le_sum fun v _ => val_le hL hC hF v).trans (le_of_eq ?_))
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext v; simp) fun _ _ => rfl

end SharedOnce
