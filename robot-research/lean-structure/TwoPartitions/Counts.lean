import TwoPartitions.Statement

/-!
# Colourings of the three patterns (057zzas, table)

READ THIS.  `counts`: 65, 60, 60 zero-one colourings and 192, 168, 144 proper three-colourings with named colours.  `choices` lists all ways to choose one ray in each base of the first partition with
different bases of the second; `zeroOne_eq`: these are the zero-one colourings.  A three-colouring is an ordered pair of disjoint zero-one colourings (`colours_card`).
`zeroOne_copy`, `colours_copy`: a copy has the same numbers, so the three patterns are different (`different`).
-/

open Finset

namespace TwoPartitions

/-- The base of the second partition that contains `v`. -/
def other (k : Fin 6) (v : Fin 30) : Fin 10 := ((List.finRange 10).find? fun i => (List.finRange 3).any fun a => six k 1 i a == v).getD 0

/-- One ray in each base of a list of bases of the first partition, in different bases of the second. -/
def choices (k : Fin 6) : List (Fin 10) → List (Fin 30) → List (List (Fin 30))
  | [], acc => [acc]
  | i :: is, acc => (List.finRange 3).flatMap fun a => if acc.all (fun v => other k v != other k (six k 0 i a)) then choices k is (six k 0 i a :: acc) else []

theorem mem_part {k : Fin 6} {s : Fin 2} {t : Finset (Fin 30)} : t ∈ part k s ↔ ∃ i, t = univ.image (six k s i) := by
  simp only [part, mem_image, mem_univ, true_and]; exact ⟨fun ⟨i, e⟩ => ⟨i, e.symm⟩, fun ⟨i, e⟩ => ⟨i, e.symm⟩⟩
theorem mem_all {k : Fin 6} {t : Finset (Fin 30)} : t ∈ all k ↔ ∃ s i, t = univ.image (six k s i) := by
  rw [all, mem_union, mem_part, mem_part]
  constructor
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rintro ⟨s, h⟩; fin_cases s
    · exact Or.inl h
    · exact Or.inr h

theorem mem_zero {V : Type} [Fintype V] [DecidableEq V] {T : Finset (Finset V)} {S : Finset V} : S ∈ zeroOne T ↔ ∀ t ∈ T, (S ∩ t).card = 1 := by simp [zeroOne]
theorem mem_three {V : Type} [Fintype V] [DecidableEq V] {T : Finset (Finset V)} {c : V → Fin 3} : c ∈ threeColours T ↔ ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, v ≠ w → c v ≠ c w := by simp [threeColours]

-- no evaluation of the lists of all sets and all functions
attribute [local irreducible] all zeroOne threeColours

/-- What is used about the lists. -/
structure Lists (k : Fin 6) : Prop where
  inj : ∀ s i j a b, six k s i a = six k s j b → i = j ∧ a = b
  onto : ∀ s v, ∃ i a, six k s i a = v
  other : ∀ v, ∃ a, six k 1 (other k v) a = v

theorem lists2 : Lists 2 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem lists4 : Lists 4 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem lists5 : Lists 5 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

variable {k : Fin 6}

theorem one_iff (h : Lists k) (S : Finset (Fin 30)) (s : Fin 2) (i : Fin 10) : (S ∩ univ.image (six k s i)).card = 1 ↔ ∃ a, ∀ b, six k s i b ∈ S ↔ b = a := by
  have e : S ∩ univ.image (six k s i) = (univ.filter fun b => six k s i b ∈ S).image (six k s i) := by
    ext v; simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨h1, b, hb⟩ => ⟨b, hb ▸ h1, hb⟩, fun ⟨b, h1, hb⟩ => ⟨hb ▸ h1, b, hb⟩⟩
  rw [e, card_image_of_injective _ fun a b q => (h.inj s i i a b q).2, card_eq_one]
  refine exists_congr fun a => ?_
  rw [Finset.ext_iff]; simp

theorem mem_zeroOne (h : Lists k) (S : Finset (Fin 30)) : S ∈ zeroOne (all k) ↔ ∀ s i, ∃ a, ∀ b, six k s i b ∈ S ↔ b = a := by
  rw [mem_zero]
  constructor
  · intro g s i; exact (one_iff h S s i).1 (g _ (mem_all.2 ⟨s, i, rfl⟩))
  · intro g t ht
    obtain ⟨s, i, rfl⟩ := mem_all.1 ht; exact (one_iff h S s i).2 (g s i)

/-- The list is complete. -/
theorem choices_all (h : Lists k) {S : Finset (Fin 30)} (hS : ∀ s i, ∃ a, ∀ b, six k s i b ∈ S ↔ b = a) : ∀ (is : List (Fin 10)) (acc : List (Fin 30)), is.Nodup → (∀ v ∈ acc, v ∈ S ∧ ∀ i ∈ is, ∀ a, six k 0 i a ≠ v) →
    ∃ l ∈ choices k is acc, ∀ v, v ∈ l ↔ v ∈ acc ∨ v ∈ S ∧ ∃ i ∈ is, ∃ a, six k 0 i a = v
  | [], acc, _, _ => ⟨acc, by simp [choices], fun v => by simp⟩
  | i :: is, acc, nd, ha => by
    obtain ⟨a, g⟩ := hS 0 i
    have aS := (g a).2 rfl
    obtain ⟨ni, nd'⟩ := List.nodup_cons.1 nd
    obtain ⟨l, hl, e⟩ := choices_all h hS is (six k 0 i a :: acc) nd' (fun v hv => by
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨aS, fun j hj b q => ni ((h.inj 0 j i b a q).1 ▸ hj)⟩
      · exact ⟨(ha v hv).1, fun j hj => (ha v hv).2 j (List.mem_cons_of_mem _ hj)⟩)
    refine ⟨l, ?_, fun v => ?_⟩
    · rw [choices, List.mem_flatMap]
      refine ⟨a, List.mem_finRange a, ?_⟩
      rw [ite_eq_left]
      · exact hl
      · rw [List.all_eq_true]
        intro v hv
        rw [bne_iff_ne]
        intro q
        obtain ⟨c, hc⟩ := h.other v; obtain ⟨d, hd⟩ := h.other (six k 0 i a)
        obtain ⟨u, hu⟩ := hS 1 (other k v)
        have c1 := (hu c).1 (by rw [hc]; exact (ha v hv).1)
        rw [← q] at hd
        have d1 := (hu d).1 (by rw [hd]; exact aS)
        exact (ha v hv).2 i List.mem_cons_self a (hd.symm.trans ((by rw [d1, c1] : six k 1 (other k v) d = six k 1 (other k v) c).trans hc))
    · rw [e, List.mem_cons]
      constructor
      · rintro ((rfl | q) | ⟨q, j, hj, b, r⟩)
        · exact Or.inr ⟨aS, i, List.mem_cons_self, a, rfl⟩
        · exact Or.inl q
        · exact Or.inr ⟨q, j, List.mem_cons_of_mem _ hj, b, r⟩
      · rintro (q | ⟨q, j, hj, b, r⟩)
        · exact Or.inl (Or.inr q)
        · rcases List.mem_cons.1 hj with rfl | hj
          · left; left; rw [← r, (g b).1 (r ▸ q)]
          · exact Or.inr ⟨q, j, hj, b, r⟩

/-- All choices. -/
def full (k : Fin 6) : List (Finset (Fin 30)) := (choices k (List.finRange 10) []).map List.toFinset

theorem zeroOne_eq (h : Lists k) (ok : ∀ S ∈ full k, ∀ s i, ∃ a, ∀ b, six k s i b ∈ S ↔ b = a) : zeroOne (all k) = (full k).toFinset := by
  ext S; rw [mem_zeroOne h, List.mem_toFinset]
  refine ⟨fun g => ?_, ok S⟩
  obtain ⟨l, hl, e⟩ := choices_all h g (List.finRange 10) [] (List.nodup_finRange 10) (by simp)
  refine List.mem_map.2 ⟨l, hl, ?_⟩
  ext v; rw [List.mem_toFinset, e]
  obtain ⟨i, a, r⟩ := h.onto 0 v
  exact ⟨fun q => (q.resolve_left (by simp)).1, fun q => Or.inr ⟨q, i, List.mem_finRange i, a, r⟩⟩

theorem three_values : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z → ∀ c : Fin 3, c = x ∨ c = y ∨ c = z := by decide

theorem inj3 : ∀ a b u v : Fin 3, a ≠ b → ((if u = a then (0 : Fin 3) else if u = b then 1 else 2) = if v = a then 0 else if v = b then 1 else 2) → u = v := by decide

/-- **A three-colouring is an ordered pair of disjoint zero-one colourings.** -/
theorem colours_card (h : Lists k) : (threeColours (all k)).card = ((zeroOne (all k) ×ˢ zeroOne (all k)).filter fun p => Disjoint p.1 p.2).card := by
  have mem : ∀ c : Fin 30 → Fin 3, c ∈ threeColours (all k) ↔ ∀ s i, Function.Injective fun a => c (six k s i a) := fun c => by
    rw [mem_three]
    constructor
    · intro g s i a b q; by_contra ab
      exact g _ (mem_all.2 ⟨s, i, rfl⟩) _ (mem_image_of_mem _ (mem_univ a)) _ (mem_image_of_mem _ (mem_univ b)) (fun r => ab (h.inj s i i a b r).2) q
    · intro g t ht v hv w hw vw q
      obtain ⟨s, i, rfl⟩ := mem_all.1 ht
      obtain ⟨a, -, rfl⟩ := mem_image.1 hv; obtain ⟨b, -, rfl⟩ := mem_image.1 hw
      exact vw (by rw [g s i q])
  have cls : ∀ c ∈ threeColours (all k), ∀ j : Fin 3, (univ.filter fun v => c v = j) ∈ zeroOne (all k) := fun c hc j => by
    rw [mem_zeroOne h]; intro s i
    have inj := (mem c).1 hc s i
    obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.1 inj) j
    exact ⟨a, fun b => by rw [mem_filter]; exact ⟨fun q => inj (q.2.trans ha.symm), fun q => ⟨mem_univ _, q ▸ ha⟩⟩⟩
  refine card_bij' (fun c _ => (univ.filter fun v => c v = 0, univ.filter fun v => c v = 1)) (fun p _ v => if v ∈ p.1 then 0 else if v ∈ p.2 then 1 else 2) ?_ ?_ ?_ ?_
  · intro c hc
    refine mem_filter.2 ⟨mem_product.2 ⟨cls c hc 0, cls c hc 1⟩, disjoint_left.2 fun v a b => ?_⟩
    have a' := (mem_filter.1 a).2; rw [(mem_filter.1 b).2] at a'; exact absurd a' (by decide)
  · rintro ⟨S, T⟩ hp
    obtain ⟨hp, d⟩ := mem_filter.1 hp; obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [mem_zeroOne h] at h1 h2
    refine (mem _).2 fun s i => ?_
    obtain ⟨a, ha⟩ := h1 s i; obtain ⟨b, hb⟩ := h2 s i
    have ab : a ≠ b := fun q => disjoint_left.1 d ((ha a).2 rfl) ((hb a).2 q)
    intro u v q
    simp only [ha, hb] at q
    exact inj3 a b u v ab q
  · intro c hc; funext v
    simp only [mem_filter, mem_univ, true_and]
    generalize c v = z; revert z; decide
  · rintro ⟨S, T⟩ hp
    obtain ⟨-, d⟩ := mem_filter.1 hp
    refine Prod.ext ?_ ?_ <;> ext v <;> simp only [mem_filter, mem_univ, true_and]
    · by_cases a : v ∈ S <;> by_cases b : v ∈ T <;> simp [a, b]
    · by_cases a : v ∈ S
      · have b : v ∉ T := disjoint_left.1 d a
        simp [a, b]
      · by_cases b : v ∈ T <;> simp [a, b]

theorem card_pairs {M : List (Finset (Fin 30))} (nd : M.Nodup) : ((M.toFinset ×ˢ M.toFinset).filter fun p => Disjoint p.1 p.2).card = (M.map fun S => (M.filter fun T => Disjoint S T).length).sum := by
  rw [card_filter, sum_product, List.sum_toFinset _ nd]
  congr 1; refine List.map_congr_left fun S _ => ?_
  have e : M.toFinset.filter (fun T => Disjoint S T) = (M.filter fun T => Disjoint S T).toFinset := by ext T; simp
  rw [← card_filter]
  exact (congrArg card e).trans (List.toFinset_card_of_nodup (nd.filter _))

/-- No common ray, as a computation. -/
def apart (l l' : List (Fin 30)) : Bool := l.all fun v => l'.all fun w => v != w
theorem apart_iff (l l' : List (Fin 30)) : apart l l' = true ↔ Disjoint l.toFinset l'.toFinset := by
  simp only [apart, List.all_eq_true, bne_iff_ne, disjoint_left, List.mem_toFinset]
  exact ⟨fun h v hv hw => h v hv v hw rfl, fun h v hv w hw e => h hv (e ▸ hw)⟩

/-- The computation for one pattern, with the list of all choices written out. -/
theorem count_of (h : Lists k) {L : List (List (Fin 30))} (eL : choices k (List.finRange 10) [] = L) (ok : ∀ l ∈ L, ∀ s i, ∃ a, ∀ b, six k s i b ∈ l ↔ b = a)
    (nd : L.Pairwise fun l l' => ∃ v ∈ l, v ∉ l') {n n' : ℕ} (e : L.length = n) (e' : (L.map fun l => L.countP fun l' => apart l l').sum = n') :
    (zeroOne (all k)).card = n ∧ (threeColours (all k)).card = n' := by
  have f : full k = L.map List.toFinset := by rw [full, eL]
  have nd' : (full k).Nodup := by
    rw [f, List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine nd.imp fun {l l'} ⟨v, h1, h2⟩ q => h2 (List.mem_toFinset.1 (q ▸ List.mem_toFinset.2 h1))
  have ok' : ∀ S ∈ full k, ∀ s i, ∃ a, ∀ b, six k s i b ∈ S ↔ b = a := fun S hS s i => by
    rw [f] at hS; obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hS
    obtain ⟨a, ha⟩ := ok l hl s i; exact ⟨a, fun b => List.mem_toFinset.trans (ha b)⟩
  rw [colours_card h, zeroOne_eq h ok', card_pairs nd', List.toFinset_card_of_nodup nd', f, List.length_map]
  refine ⟨e, e' ▸ ?_⟩
  rw [List.map_map]; congr 1; refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp]
  rw [← List.countP_eq_length_filter, List.countP_map]
  refine List.countP_congr fun l' _ => ?_
  simp only [Function.comp, decide_eq_true_eq]; exact (apart_iff l l').symm

set_option maxRecDepth 100000
def list2 : List (List (Fin 30)) := [[29, 26, 22, 18, 7, 12, 5, 14, 9, 0], [27, 25, 23, 18, 7, 12, 5, 14, 9, 0], [28, 25, 22, 20, 7, 12, 5, 14, 9, 0], [28, 26, 22, 8, 19, 12, 5, 14, 9, 0], [29, 26, 22, 8, 13, 17, 5, 14, 9, 0], [27, 25, 23, 8, 13, 17, 5, 14, 9, 0], [29, 24, 23, 18, 7, 12, 5, 16, 9, 0], [28, 24, 23, 8, 19, 12, 5, 16, 9, 0], [29, 24, 23, 8, 13, 17, 5, 16, 9, 0], [28, 25, 23, 8, 13, 6, 15, 16, 9, 0], [27, 25, 21, 20, 7, 17, 5, 14, 11, 0], [27, 26, 21, 8, 19, 17, 5, 14, 11, 0], [29, 26, 22, 18, 7, 6, 10, 14, 11, 0], [27, 25, 23, 18, 7, 6, 10, 14, 11, 0], [28, 25, 22, 20, 7, 6, 10, 14, 11, 0], [28, 26, 22, 8, 19, 6, 10, 14, 11, 0], [29, 24, 21, 20, 7, 17, 5, 16, 11, 0], [29, 24, 23, 18, 7, 6, 10, 16, 11, 0], [28, 24, 23, 8, 19, 6, 10, 16, 11, 0], [29, 26, 21, 18, 7, 6, 15, 16, 11, 0], [28, 25, 21, 20, 7, 6, 15, 16, 11, 0], [28, 26, 21, 8, 19, 6, 15, 16, 11, 0], [29, 26, 22, 18, 7, 12, 10, 14, 3, 1], [27, 25, 23, 18, 7, 12, 10, 14, 3, 1], [28, 25, 22, 20, 7, 12, 10, 14, 3, 1], [28, 26, 22, 8, 19, 12, 10, 14, 3, 1], [29, 26, 22, 8, 13, 17, 10, 14, 3, 1], [27, 25, 23, 8, 13, 17, 10, 14, 3, 1], [29, 24, 23, 18, 7, 12, 10, 16, 3, 1], [28, 24, 23, 8, 19, 12, 10, 16, 3, 1], [29, 24, 23, 8, 13, 17, 10, 16, 3, 1], [29, 26, 21, 18, 7, 12, 15, 16, 3, 1], [28, 25, 21, 20, 7, 12, 15, 16, 3, 1], [28, 26, 21, 8, 19, 12, 15, 16, 3, 1], [29, 26, 21, 8, 13, 17, 15, 16, 3, 1], [29, 26, 22, 18, 7, 12, 15, 4, 9, 1], [27, 25, 23, 18, 7, 12, 15, 4, 9, 1], [28, 25, 22, 20, 7, 12, 15, 4, 9, 1], [28, 26, 22, 8, 19, 12, 15, 4, 9, 1], [29, 26, 22, 8, 13, 17, 15, 4, 9, 1], [27, 25, 23, 8, 13, 17, 15, 4, 9, 1], [29, 24, 22, 20, 7, 17, 10, 4, 11, 1], [27, 24, 23, 8, 19, 17, 10, 4, 11, 1], [27, 25, 21, 20, 7, 17, 15, 4, 11, 1], [27, 26, 21, 8, 19, 17, 15, 4, 11, 1], [27, 26, 21, 18, 19, 12, 5, 14, 3, 2], [27, 25, 21, 20, 13, 17, 5, 14, 3, 2], [29, 26, 22, 18, 13, 6, 10, 14, 3, 2], [27, 25, 23, 18, 13, 6, 10, 14, 3, 2], [28, 25, 22, 20, 13, 6, 10, 14, 3, 2], [28, 24, 21, 20, 19, 12, 5, 16, 3, 2], [29, 24, 21, 20, 13, 17, 5, 16, 3, 2], [29, 24, 23, 18, 13, 6, 10, 16, 3, 2], [29, 26, 21, 18, 13, 6, 15, 16, 3, 2], [28, 25, 21, 20, 13, 6, 15, 16, 3, 2], [27, 24, 23, 18, 19, 12, 5, 4, 9, 2], [28, 24, 22, 20, 19, 12, 5, 4, 9, 2], [29, 24, 22, 20, 13, 17, 5, 4, 9, 2], [29, 26, 22, 18, 13, 6, 15, 4, 9, 2], [27, 25, 23, 18, 13, 6, 15, 4, 9, 2], [28, 25, 22, 20, 13, 6, 15, 4, 9, 2], [27, 24, 21, 20, 19, 17, 5, 4, 11, 2], [27, 24, 23, 18, 19, 6, 10, 4, 11, 2], [28, 24, 22, 20, 19, 6, 10, 4, 11, 2], [27, 26, 21, 18, 19, 6, 15, 4, 11, 2]]
theorem list2_eq : choices 2 (List.finRange 10) [] = list2 := by decide +kernel
theorem count2 : (zeroOne (all 2)).card = 65 ∧ (threeColours (all 2)).card = 192 :=
  count_of lists2 list2_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def list4 : List (List (Fin 30)) := [[29, 24, 22, 16, 7, 17, 5, 13, 9, 0], [29, 25, 22, 8, 12, 17, 5, 13, 9, 0], [28, 24, 23, 16, 7, 19, 5, 13, 9, 0], [28, 25, 23, 8, 12, 19, 5, 13, 9, 0], [27, 24, 22, 20, 7, 17, 5, 15, 9, 0], [27, 26, 23, 8, 12, 17, 5, 15, 9, 0], [27, 24, 23, 8, 18, 19, 5, 15, 9, 0], [28, 24, 22, 20, 7, 6, 14, 15, 9, 0], [28, 26, 23, 8, 12, 6, 14, 15, 9, 0], [29, 24, 22, 8, 18, 6, 14, 15, 9, 0], [29, 26, 21, 16, 7, 17, 5, 13, 11, 0], [28, 25, 21, 20, 7, 19, 5, 13, 11, 0], [29, 25, 21, 8, 18, 19, 5, 13, 11, 0], [28, 26, 23, 16, 7, 6, 10, 13, 11, 0], [28, 25, 22, 20, 7, 6, 10, 13, 11, 0], [29, 25, 22, 8, 18, 6, 10, 13, 11, 0], [27, 26, 21, 20, 7, 17, 5, 15, 11, 0], [27, 26, 23, 8, 18, 6, 10, 15, 11, 0], [28, 26, 21, 20, 7, 6, 14, 15, 11, 0], [29, 26, 21, 8, 18, 6, 14, 15, 11, 0], [29, 24, 22, 16, 7, 17, 10, 13, 3, 1], [29, 25, 22, 8, 12, 17, 10, 13, 3, 1], [28, 24, 23, 16, 7, 19, 10, 13, 3, 1], [28, 25, 23, 8, 12, 19, 10, 13, 3, 1], [27, 24, 22, 20, 7, 17, 10, 15, 3, 1], [27, 26, 23, 8, 12, 17, 10, 15, 3, 1], [27, 24, 23, 8, 18, 19, 10, 15, 3, 1], [29, 26, 21, 8, 12, 17, 14, 15, 3, 1], [28, 24, 21, 20, 7, 19, 14, 15, 3, 1], [29, 24, 21, 8, 18, 19, 14, 15, 3, 1], [29, 24, 22, 16, 7, 17, 14, 4, 9, 1], [29, 25, 22, 8, 12, 17, 14, 4, 9, 1], [28, 24, 23, 16, 7, 19, 14, 4, 9, 1], [28, 25, 23, 8, 12, 19, 14, 4, 9, 1], [27, 26, 23, 16, 7, 17, 10, 4, 11, 1], [27, 25, 22, 20, 7, 17, 10, 4, 11, 1], [27, 25, 23, 8, 18, 19, 10, 4, 11, 1], [29, 26, 21, 16, 7, 17, 14, 4, 11, 1], [28, 25, 21, 20, 7, 19, 14, 4, 11, 1], [29, 25, 21, 8, 18, 19, 14, 4, 11, 1], [29, 26, 21, 16, 12, 17, 5, 13, 3, 2], [28, 25, 21, 20, 12, 19, 5, 13, 3, 2], [29, 24, 21, 16, 18, 19, 5, 13, 3, 2], [28, 26, 23, 16, 12, 6, 10, 13, 3, 2], [28, 25, 22, 20, 12, 6, 10, 13, 3, 2], [29, 24, 22, 16, 18, 6, 10, 13, 3, 2], [27, 26, 21, 20, 12, 17, 5, 15, 3, 2], [27, 24, 21, 20, 18, 19, 5, 15, 3, 2], [27, 24, 22, 20, 18, 6, 10, 15, 3, 2], [28, 26, 21, 20, 12, 6, 14, 15, 3, 2], [27, 26, 23, 16, 12, 17, 5, 4, 9, 2], [27, 25, 22, 20, 12, 17, 5, 4, 9, 2], [27, 24, 23, 16, 18, 19, 5, 4, 9, 2], [28, 26, 23, 16, 12, 6, 14, 4, 9, 2], [28, 25, 22, 20, 12, 6, 14, 4, 9, 2], [29, 24, 22, 16, 18, 6, 14, 4, 9, 2], [27, 25, 21, 20, 18, 19, 5, 4, 11, 2], [27, 26, 23, 16, 18, 6, 10, 4, 11, 2], [27, 25, 22, 20, 18, 6, 10, 4, 11, 2], [29, 26, 21, 16, 18, 6, 14, 4, 11, 2]]
theorem list4_eq : choices 4 (List.finRange 10) [] = list4 := by decide +kernel
theorem count4 : (zeroOne (all 4)).card = 60 ∧ (threeColours (all 4)).card = 168 :=
  count_of lists4 list4_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def list5 : List (List (Fin 30)) := [[26, 23, 27, 16, 7, 19, 5, 13, 9, 0], [25, 23, 27, 8, 18, 19, 5, 13, 9, 0], [25, 23, 27, 20, 7, 6, 17, 13, 9, 0], [25, 24, 27, 8, 12, 6, 17, 13, 9, 0], [26, 23, 27, 20, 7, 14, 5, 15, 9, 0], [26, 24, 27, 8, 12, 14, 5, 15, 9, 0], [26, 28, 22, 8, 12, 19, 5, 15, 9, 0], [29, 23, 22, 8, 18, 19, 5, 15, 9, 0], [29, 23, 22, 20, 7, 6, 17, 15, 9, 0], [29, 24, 22, 8, 12, 6, 17, 15, 9, 0], [26, 28, 21, 16, 7, 19, 5, 13, 11, 0], [25, 28, 21, 8, 18, 19, 5, 13, 11, 0], [26, 24, 27, 16, 7, 6, 10, 13, 11, 0], [25, 24, 27, 8, 18, 6, 10, 13, 11, 0], [29, 24, 21, 16, 7, 6, 17, 13, 11, 0], [25, 28, 21, 20, 7, 6, 17, 13, 11, 0], [26, 28, 21, 20, 7, 14, 5, 15, 11, 0], [29, 24, 21, 8, 18, 14, 5, 15, 11, 0], [26, 28, 22, 20, 7, 6, 10, 15, 11, 0], [29, 24, 22, 8, 18, 6, 10, 15, 11, 0], [26, 23, 27, 16, 7, 19, 10, 13, 3, 1], [25, 23, 27, 8, 18, 19, 10, 13, 3, 1], [29, 23, 21, 16, 7, 19, 17, 13, 3, 1], [25, 28, 21, 8, 12, 19, 17, 13, 3, 1], [26, 23, 27, 20, 7, 14, 10, 15, 3, 1], [26, 24, 27, 8, 12, 14, 10, 15, 3, 1], [26, 28, 22, 8, 12, 19, 10, 15, 3, 1], [29, 23, 22, 8, 18, 19, 10, 15, 3, 1], [29, 23, 21, 20, 7, 14, 17, 15, 3, 1], [29, 24, 21, 8, 12, 14, 17, 15, 3, 1], [25, 23, 27, 20, 7, 14, 17, 4, 9, 1], [25, 24, 27, 8, 12, 14, 17, 4, 9, 1], [29, 23, 22, 16, 7, 19, 17, 4, 9, 1], [25, 28, 22, 8, 12, 19, 17, 4, 9, 1], [26, 24, 27, 16, 7, 14, 10, 4, 11, 1], [25, 24, 27, 8, 18, 14, 10, 4, 11, 1], [26, 28, 22, 16, 7, 19, 10, 4, 11, 1], [25, 28, 22, 8, 18, 19, 10, 4, 11, 1], [29, 24, 21, 16, 7, 14, 17, 4, 11, 1], [25, 28, 21, 20, 7, 14, 17, 4, 11, 1], [26, 28, 21, 16, 12, 19, 5, 13, 3, 2], [29, 23, 21, 16, 18, 19, 5, 13, 3, 2], [26, 24, 27, 16, 12, 6, 10, 13, 3, 2], [25, 23, 27, 20, 18, 6, 10, 13, 3, 2], [29, 24, 21, 16, 12, 6, 17, 13, 3, 2], [25, 28, 21, 20, 12, 6, 17, 13, 3, 2], [26, 28, 21, 20, 12, 14, 5, 15, 3, 2], [29, 23, 21, 20, 18, 14, 5, 15, 3, 2], [26, 28, 22, 20, 12, 6, 10, 15, 3, 2], [29, 23, 22, 20, 18, 6, 10, 15, 3, 2], [26, 24, 27, 16, 12, 14, 5, 4, 9, 2], [25, 23, 27, 20, 18, 14, 5, 4, 9, 2], [26, 28, 22, 16, 12, 19, 5, 4, 9, 2], [29, 23, 22, 16, 18, 19, 5, 4, 9, 2], [29, 24, 22, 16, 12, 6, 17, 4, 9, 2], [25, 28, 22, 20, 12, 6, 17, 4, 9, 2], [29, 24, 21, 16, 18, 14, 5, 4, 11, 2], [25, 28, 21, 20, 18, 14, 5, 4, 11, 2], [29, 24, 22, 16, 18, 6, 10, 4, 11, 2], [25, 28, 22, 20, 18, 6, 10, 4, 11, 2]]
theorem list5_eq : choices 5 (List.finRange 10) [] = list5 := by decide +kernel
theorem count5 : (zeroOne (all 5)).card = 60 ∧ (threeColours (all 5)).card = 144 :=
  count_of lists5 list5_eq (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The table of 057zzas.** -/
theorem counts : Counts := fun n => by
  fin_cases n
  · exact count2
  · exact count4
  · exact count5

/-! ### Copies -/

section
variable {V : Type} [Fintype V] [DecidableEq V] (f : Fin 30 ≃ V) (T : Finset (Finset (Fin 30)))

theorem zeroOne_copy : (zeroOne (T.image (Finset.image f))).card = (zeroOne T).card := by
  have key : ∀ S : Finset (Fin 30), S.image f ∈ zeroOne (T.image (Finset.image f)) ↔ S ∈ zeroOne T := fun S => by
    simp only [mem_zero, forall_mem_image]
    refine forall₂_congr fun t _ => ?_
    rw [← image_inter _ _ f.injective, card_image_of_injective _ f.injective]
  have back : ∀ S : Finset V, (S.image f.symm).image f = S := fun S => by rw [image_image]; simp
  symm
  refine card_bij (fun S _ => S.image f) (fun S h => (key S).2 h) (fun S _ S' _ e => image_injective f.injective e) fun S h => ⟨S.image f.symm, (key _).1 (by rw [back]; exact h), back S⟩

theorem colours_copy : (threeColours (T.image (Finset.image f))).card = (threeColours T).card := by
  have key : ∀ c : V → Fin 3, c ∈ threeColours (T.image (Finset.image f)) ↔ c ∘ f ∈ threeColours T := fun c => by
    simp only [mem_three, forall_mem_image]
    refine forall₂_congr fun t _ => forall₂_congr fun v _ => forall₂_congr fun w _ => ?_
    rw [f.injective.ne_iff]; rfl
  refine card_bij (fun c _ => c ∘ f) (fun c h => (key c).1 h) (fun c _ c' _ e => f.surjective.injective_comp_right e) fun c h => ⟨c ∘ f.symm, (key _).2 (by rw [Function.comp_assoc]; simpa using h), by rw [Function.comp_assoc]; simp⟩
end

/-- **The three patterns are different.** -/
theorem different (n n' : Fin 3) (h : IsCopy (all (pattern n)) (pattern n')) : n = n' := by
  obtain ⟨f, e⟩ := h
  have a := colours_copy f (all (pattern n'))
  rw [← e, (counts n).2, (counts n').2] at a
  clear e; revert n n'; decide

end TwoPartitions
