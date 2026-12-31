import TwoHoles.Eleven
import TwoHoles.Rows

/-! # Twelve bases (052d, section 4): the counts (9) and (10) -/

open Classical TriangleRules OddHoles StarBases
open scoped InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace TwoHoles
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 5 → V} {x : V → E}

/-! ### Bases that meet the ring -/

lemma cn_card {u v : V} (h : G.Adj u v) : (cn G u v).card = {t ∈ bases G | u ∈ t ∧ v ∈ t}.card := by
  have h1 := r_eq h
  unfold away r mult at h1
  rw [← Finset.card_filter_add_card_filter_not (s := {t ∈ bases G | u ∈ t}) (fun t => v ∈ t), Finset.filter_filter, Finset.filter_filter] at h1
  omega

/-- The bases that are disjoint from the ring. -/
noncomputable def free (G : SimpleGraph V) (c : Fin 5 → V) : Finset (Finset V) := {t ∈ bases G | ∀ i, c i ∉ t}

/-- **`D = T - ∑ rᵢ + ∑ eᵢ`**. -/
lemma free_card (h4 : NoFourCycle G) (hc : Ring G c) : (free G c).card + ∑ i, r G (c i) = (bases G).card + ∑ i, ee G c i := by
  have h1 : ∑ i, r G (c i) = ∑ t ∈ bases G, (Finset.univ.filter fun i => c i ∈ t).card := by
    simp only [r, mult, Finset.card_filter]; exact Finset.sum_comm
  have h2 : ∑ i, ee G c i = ∑ t ∈ bases G, (Finset.univ.filter fun i => c i ∈ t ∧ c (i + 1) ∈ t).card := by
    have : ∀ i, ee G c i = {t ∈ bases G | c i ∈ t ∧ c (i + 1) ∈ t}.card := fun i => cn_card (hc.adj i)
    simp only [this, Finset.card_filter]; exact Finset.sum_comm
  have h3 : (free G c).card = ∑ t ∈ bases G, if ∀ i, c i ∉ t then 1 else 0 := by rw [free, Finset.card_filter]
  rw [h1, h2, h3, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have key : ∀ I : Finset (Fin 5), (∀ i ∈ I, ∀ j ∈ I, i ≠ j → j = i + 1 ∨ j = i + 4) →
      (if I = ∅ then 1 else 0) + I.card = 1 + (I.filter fun i => i + 1 ∈ I).card := by decide
  have := key (Finset.univ.filter fun i => c i ∈ t) (fun i hi j hj hij => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact (hc.adj_iff h4 i j).1 (adj_of ht hi hj fun e => hij (hc.inj e)))
  rw [Finset.filter_filter] at this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.filter_eq_empty_iff, forall_const] at this
  convert this using 3

/-- The bases that meet the ring in `c i` only: **`hᵢ = rᵢ - eᵢ₋₁ - eᵢ`**. -/
lemma alone_card (h4 : NoFourCycle G) (hc : Ring G c) (i : Fin 5) :
    {t ∈ bases G | c i ∈ t ∧ c (i + 1) ∉ t ∧ c (i + 4) ∉ t}.card + ee G c i + ee G c (i + 4) = r G (c i) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
  obtain ⟨n1, n2, n3, n4, n12, n13, n14, n23, n24, n34⟩ := ix_ne i
  have e := (ix i).2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 := r_eq a1
  have h2 : away G (c i) (c (i + 1)) = {t ∈ bases G | c i ∈ t ∧ c (i + 1) ∉ t ∧ c (i + 4) ∉ t}.card + {t ∈ bases G | c i ∈ t ∧ c (i + 4) ∈ t}.card := by
    unfold away
    rw [← Finset.card_filter_add_card_filter_not (s := {t ∈ bases G | c i ∈ t ∧ c (i + 1) ∉ t}) (fun t => c (i + 4) ∉ t), Finset.filter_filter, Finset.filter_filter]
    congr 2
    · ext t; simp only [Finset.mem_filter]; tauto
    · ext t; simp only [Finset.mem_filter, not_not]
      refine ⟨fun h => ⟨h.1, h.2.1.1, h.2.2⟩, fun h => ⟨h.1, ⟨h.2.1, fun h' => ?_⟩, h.2.2⟩⟩
      have := (hc.chord h4 (i + 1)).2
      rw [(ix i).2.2.1] at this
      exact this (adj_of h.1 h' h.2.2 fun q => n14 (hc.inj q))
  have h3 : ee G c (i + 4) = {t ∈ bases G | c i ∈ t ∧ c (i + 4) ∈ t}.card := by
    rw [← cn_card a5.symm]; unfold ee; rw [e, cn_comm]
  have h4' : ee G c i = (cn G (c i) (c (i + 1))).card := rfl
  omega

/-! ### Private and shared members of `Fᵢ` -/

/-- The private members of `Fᵢ`. -/
noncomputable def pri (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : Finset V := {u ∈ only G c i | r G u ≤ 1}

/-- The shared members of `Fᵢ`. -/
noncomputable def sha (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : Finset V := {u ∈ only G c i | 2 ≤ r G u}

lemma pri_sha (i : Fin 5) : (pri G c i).card + (sha G c i).card = (only G c i).card := by
  rw [pri, sha, ← Finset.card_filter_add_card_filter_not (s := only G c i) (fun u => r G u ≤ 1)]
  congr 3; ext u; exact (not_le (a := r G u) (b := 1)).symm

/-- The members of the ring joined to `u`. -/
noncomputable def pat (G : SimpleGraph V) (c : Fin 5 → V) (u : V) : Finset (Fin 5) := {j | G.Adj u (c j)}

lemma pat_only {i : Fin 5} {u : V} (h : u ∈ only G c i) : pat G c u = {i} := by
  rw [only, Finset.mem_filter] at h
  ext j
  simp only [pat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun a => by by_contra hj; exact h.2 j hj a, fun e => e ▸ (mem_near.1 h.1).2.1⟩

lemma pat_thirds (h4 : NoFourCycle G) (hc : Ring G c) {i : Fin 5} {u : V} (h : u ∈ thirds G c i) : pat G c u = {i, i + 1} := by
  rw [thirds, Finset.mem_filter] at h
  have hu := (mem_near.1 (third_near h4 hc (.inl rfl) h.1 h.2)).1
  have h1 := mem_cn.1 h.1
  have o := hc.outside h4 (u := u) (by simpa using hu) i h1.1
  have o' := hc.outside h4 (u := u) (by simpa using hu) (i + 1) h1.2
  rw [(ix i).2.1, (ix i).2.2.1] at o'
  ext j
  simp only [pat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · intro a
    rcases ix_cases i j with rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd a o.1
    · exact absurd a o.2
    · exact absurd a o'.2
  · rintro (rfl | rfl)
    exacts [h1.1, h1.2]

/-- A member of `Fᵢ` lies in a base disjoint from the ring. -/
lemma only_free {i : Fin 5} {u : V} (h : u ∈ only G c i) : ∃ t ∈ free G c, u ∈ t := by
  rw [only, Finset.mem_filter, mem_near, away_pos] at h
  obtain ⟨⟨h1, h2, t, ht, h3, h5⟩, h6⟩ := h
  refine ⟨t, Finset.mem_filter.2 ⟨ht, fun j hj => ?_⟩, h3⟩
  by_cases e : j = i
  · exact h5 (e ▸ hj)
  · exact h6 j e (adj_of ht h3 hj (h1 j).symm)

/-- **The key step of section 4**: if every pentagon meets every odd hole, a base disjoint from `c` contains at most one private member of the sets `Fᵢ`. -/
lemma one_private (hd : HolesDecide (orthGraph x)) (h : IsKS x) (all : ∀ c', Ring (orthGraph x) c' → Meets (orthGraph x) c')
    (hc : Ring (orthGraph x) c) {t : Finset V} (ht : t ∈ free (orthGraph x) c) {i j : Fin 5} {u v : V} (hu : u ∈ pri (orthGraph x) c i)
    (hv : v ∈ pri (orthGraph x) c j) (ut : u ∈ t) (vt : v ∈ t) : u = v := by
  have h4 := noFourCycle (ks_rays h)
  by_contra huv
  rw [free, Finset.mem_filter] at ht
  have uv := adj_of ht.1 ut vt huv
  have main : ∀ (i : Fin 5) (u v : V), (∀ l, c l ≠ u) → (∀ l, c l ≠ v) → u ∈ t → v ∈ t → (orthGraph x).Adj u v → r (orthGraph x) u ≤ 1 → r (orthGraph x) v ≤ 1 →
      (orthGraph x).Adj u (c i) → (orthGraph x).Adj v (c (i + 2)) → False := by
    intro i u v nu nv ut vt uv ru rv au av
    obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
    obtain ⟨n1, n2, n3, n4, n12, n13, n14, n23, n24, n34⟩ := ix_ne i
    have ring : Ring (orthGraph x) ![c i, c (i + 1), c (i + 2), v, u] := by
      refine ⟨?_, ?_⟩
      · have e1 := fun h => n1 (hc.inj h); have e2 := fun h => n2 (hc.inj h); have e3 := fun h => n12 (hc.inj h)
        rw [← List.nodup_ofFn]
        simp only [List.ofFn_succ, List.ofFn_zero]
        simp [nu, nv, uv.ne']
        exact ⟨⟨e1, e2⟩, e3⟩
      · intro l; fin_cases l
        exacts [a1, a2, av.symm, uv.symm, au]
    have := no_private_edge hd h ring (all _ ring) 3
    change 2 ≤ r (orthGraph x) v ∨ 2 ≤ r (orthGraph x) u at this
    omega
  have next : ∀ (i : Fin 5) (u v : V), (∀ l, c l ≠ u) → (∀ l, c l ≠ v) → (orthGraph x).Adj u v →
      (orthGraph x).Adj u (c i) → (orthGraph x).Adj v (c (i + 1)) → False := fun i u v nu nv uv au av =>
    nu (i + 1) (h4 (c i) v (nv i) _ _ (hc.adj i) av au.symm uv.symm)
  obtain ⟨hu, ru⟩ := Finset.mem_filter.1 hu
  obtain ⟨hv, rv⟩ := Finset.mem_filter.1 hv
  obtain ⟨nu, au, -⟩ := mem_near.1 (Finset.mem_filter.1 hu).1
  obtain ⟨nv, av, -⟩ := mem_near.1 (Finset.mem_filter.1 hv).1
  rcases ix_cases i j with rfl | rfl | rfl | rfl | rfl
  · exact ht.2 _ (mem_of_two h4 ht.1 ut vt huv au.symm av.symm)
  · exact next i u v nu nv uv au av
  · exact main i u v nu nv ut vt uv ru rv au av
  · exact main (i + 3) v u nv nu vt ut uv.symm rv ru av (by rw [(ix i).2.2.2.2.2.2.2.2.2.1]; exact au)
  · exact next (i + 4) v u nv nu uv.symm av (by rw [(ix i).2.2.2.2.2.2.2.2.2.2.2.2.1]; exact au)

/-- The private members of all `Fᵢ` together: at most `D`. -/
lemma pri_le (hd : HolesDecide (orthGraph x)) (h : IsKS x) (all : ∀ c', Ring (orthGraph x) c' → Meets (orthGraph x) c')
    (hc : Ring (orthGraph x) c) : ∑ i, (pri (orthGraph x) c i).card ≤ (free (orthGraph x) c).card := by
  rw [← Finset.card_biUnion]
  · have ex : ∀ u ∈ Finset.univ.biUnion (pri (orthGraph x) c), ∃ t ∈ free (orthGraph x) c, u ∈ t := fun u hu => by
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hu
      exact only_free (Finset.mem_filter.1 hi).1
    choose! g hg using ex
    refine Finset.card_le_card_of_injOn g (fun u hu => (hg u hu).1) fun u hu v hv e => ?_
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hu
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hv
    exact one_private hd h all hc (hg u hu).1 hi hj (hg u hu).2 (by rw [e]; exact (hg v hv).2)
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu hv
    have := (pat_only (Finset.mem_filter.1 hu).1).symm.trans (pat_only (Finset.mem_filter.1 hv).1)
    exact hij (Finset.singleton_injective this)

/-- The shared rays outside the ring: `∑ (shared in Fᵢ) + ∑ aᵢ ≤ 3T - n - ∑ (rᵢ - 1)`, if every ray lies in a base. -/
lemma sha_le (h4 : NoFourCycle G) (hc : Ring G c) (cov : ∀ v, 1 ≤ r G v) :
    ∑ i, (sha G c i).card + ∑ i, (thirds G c i).card + Fintype.card V + ∑ i, r G (c i) ≤ 3 * (bases G).card + 5 := by
  let W : Fin 5 × Bool → Finset V := fun q => if q.2 then sha G c q.1 else thirds G c q.1
  let P : Fin 5 × Bool → Finset (Fin 5) := fun q => if q.2 then {q.1} else {q.1, q.1 + 1}
  have hP : Function.Injective P := by decide
  have hW : ∀ q, ∀ u ∈ W q, pat G c u = P q ∧ 2 ≤ r G u ∧ u ∉ Finset.univ.image c := by
    rintro ⟨i, b⟩ u hu
    cases b
    · have hu : u ∈ thirds G c i := hu
      have h2 := Finset.mem_filter.1 hu
      exact ⟨pat_thirds h4 hc hu, h2.2, by simpa using (mem_near.1 (third_near h4 hc (.inl rfl) h2.1 h2.2)).1⟩
    · have hu : u ∈ sha G c i := hu
      have h2 := Finset.mem_filter.1 hu
      exact ⟨pat_only h2.1, h2.2, by simpa using (mem_near.1 (Finset.mem_filter.1 h2.1).1).1⟩
  have h1 : (Finset.univ.biUnion W).card = ∑ i, (sha G c i).card + ∑ i, (thirds G c i).card := by
    rw [Finset.card_biUnion]
    · rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp [W]
    · intro q _ q' _ hq
      rw [Function.onFun, Finset.disjoint_left]
      exact fun u hu hu' => hq (hP ((hW q u hu).1.symm.trans (hW q' u hu').1))
  have h2 : ∑ v, r G v = 3 * (bases G).card := by
    have : ∑ v, r G v = ∑ t ∈ bases G, t.card := by
      simp only [r, mult, Finset.card_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => by simp
    rw [this, Finset.sum_const_nat fun t ht => (mem_bases.1 ht).card_eq, mul_comm]
  have h3 : ∑ i, r G (c i) = ∑ v ∈ Finset.univ.image c, r G v := (Finset.sum_image fun i _ j _ e => hc.inj e).symm
  have h5 : (Finset.univ.image c).card = 5 := by rw [Finset.card_image_of_injective _ hc.inj]; rfl
  have h6 : (Finset.univ.image c)ᶜ.card + (Finset.univ.biUnion W).card ≤ ∑ v ∈ (Finset.univ.image c)ᶜ, r G v := by
    have : (Finset.univ.biUnion W).card = ((Finset.univ.image c)ᶜ.filter fun v => v ∈ Finset.univ.biUnion W).card := by
      congr 1; ext u; rw [Finset.mem_filter, Finset.mem_compl]
      refine ⟨fun hu => ⟨?_, hu⟩, fun hu => hu.2⟩
      obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.1 hu
      exact (hW q u hq).2.2
    rw [this, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with hu
    · obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.1 hu
      exact (hW q u hq).2.1
    · exact cov u
  have h7 := Finset.sum_add_sum_compl (Finset.univ.image c) (r G)
  have h8 := Finset.card_add_card_compl (Finset.univ.image c)
  omega

/-- For (10): `fᵢ ≤ (counted twice in kᵢ) + 2 hᵢ + (private)`. -/
lemma only_le (h4 : NoFourCycle G) (hc : Ring G c) (i : Fin 5) :
    (only G c i).card ≤ {u ∈ only G c i | 2 ≤ away G u (c i)}.card + 2 * (r G (c i) - ee G c i - ee G c (i + 4)) + (pri G c i).card := by
  have ha := alone_card h4 hc i
  set A := {t ∈ bases G | c i ∈ t ∧ c (i + 1) ∉ t ∧ c (i + 4) ∉ t} with hA
  obtain ⟨n1, n2, n3, n4, -⟩ := ix_ne i
  have hm : (A.biUnion fun t => t.erase (c i)).card ≤ A.card * 2 := by
    refine Finset.card_biUnion_le_card_mul _ _ _ fun t ht => ?_
    rw [hA, Finset.mem_filter] at ht
    rw [Finset.card_erase_of_mem ht.2.1, (mem_bases.1 ht.1).card_eq]
  have sub : only G c i ⊆ {u ∈ only G c i | 2 ≤ away G u (c i)} ∪ (A.biUnion fun t => t.erase (c i)) ∪ pri G c i := by
    intro u hu
    simp only [Finset.mem_union]
    have hu' := Finset.mem_filter.1 hu
    have au := (mem_near.1 hu'.1).2.1
    by_cases h1 : 2 ≤ away G u (c i)
    · exact .inl (.inl (Finset.mem_filter.2 ⟨hu, h1⟩))
    · have q := r_eq au
      rcases Finset.eq_empty_or_nonempty (cn G u (c i)) with h0 | ⟨w, hw⟩
      · right; rw [h0, Finset.card_empty] at q
        exact Finset.mem_filter.2 ⟨hu, by omega⟩
      · left; right
        rw [mem_cn] at hw
        have hb := base_of au hw.1.symm hw.2.symm
        refine Finset.mem_biUnion.2 ⟨{u, c i, w}, ?_, Finset.mem_erase.2 ⟨au.ne, by simp⟩⟩
        rw [hA, Finset.mem_filter]
        have no : ∀ j ≠ i, c j ∉ ({u, c i, w} : Finset V) := fun j hj hm =>
          hu'.2 j hj (adj_of hb (by simp) hm ((mem_near.1 hu'.1).1 j).symm)
        exact ⟨hb, by simp, no _ n1.symm, no _ n4.symm⟩
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have := Finset.card_union_le {u ∈ only G c i | 2 ≤ away G u (c i)} (A.biUnion fun t => t.erase (c i))
  omega

/-- Section 4 for a pentagon that is numbered well. -/
lemma no_all_numbered (hd : HolesDecide (orthGraph x)) (h : IsKS x) (h12 : (bases (orthGraph x)).card = 12) (hn : 29 ≤ Fintype.card V)
    (cov : ∀ v, 1 ≤ r (orthGraph x) v) (hc : Ring (orthGraph x) c)
    (top : ∀ i, r (orthGraph x) (c i) ≤ r (orthGraph x) (c 0)) (dir : r (orthGraph x) (c 4) ≤ r (orthGraph x) (c 1)) : ¬∀ c', Ring (orthGraph x) c' → Meets (orthGraph x) c' := by
  intro all
  have tr := all c hc
  have h4 := noFourCycle (ks_rays h)
  have kk := kap_le h4 hc
  have fr := free_card h4 hc
  have s1 := sha_le h4 hc cov
  have p1 := pri_le hd h all hc
  have ps := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => pri_sha (G := orthGraph x) (c := c) i
  rw [Finset.sum_add_distrib] at ps
  rw [h12] at fr s1
  have an := away_next hc
  have ap := away_prev hc
  have aa : (fun i => away (orthGraph x) (c (i + 1)) (c i)) = fun i => r (orthGraph x) (c (i + 1)) - ee (orthGraph x) c i := funext fun i => by have := an i; omega
  have aa' : (fun i => away (orthGraph x) (c (i + 4)) (c i)) = fun i => r (orthGraph x) (c (i + 4)) - ee (orthGraph x) c (i + 4) := funext fun i => by have := ap i; omega
  have kc : ∀ i, k (orthGraph x) (c i) ≤ Check.lim (fun i => r (orthGraph x) (c i)) (ee (orthGraph x) c) (kap (orthGraph x) c) i := by
    intro i
    have f := four h (c i)
    have f' := fun q => five h (v := c i) q
    have q1 : ee (orthGraph x) c i = 0 → k (orthGraph x) (c i) + k (orthGraph x) (c (i + 1)) + 4 ≤ 12 := fun e => by
      rw [← h12]; exact pair h (hc.adj i) (Finset.card_eq_zero.1 e)
    have q4 : ee (orthGraph x) c (i + 4) = 0 → k (orthGraph x) (c (i + 4)) + k (orthGraph x) (c i) + 4 ≤ 12 := fun e => by
      rw [← h12]; refine pair h (hc.edges i).2.2.2.2 (Finset.card_eq_zero.1 ?_)
      unfold ee at e; rwa [(ix i).2.2.2.2.2.2.2.2.2.2.2.2.1] at e
    have k1 := kk (i + 1); have k4 := kk (i + 4)
    rw [h12] at f f'
    unfold Check.lim Check.capk
    beta_reduce
    refine le_min ?_ (le_min ?_ ?_)
    · split_ifs with q
      · have := f' q; omega
      · omega
    · split_ifs with q
      · have := q1 q; omega
      · omega
    · split_ifs with q
      · have := q4 q; omega
      · omega
  refine Check.no_row (r := fun i => r (orthGraph x) (c i)) (e := ee (orthGraph x) c) (a := fun i => (thirds (orthGraph x) c i).card)
    (f := fun i => (only (orthGraph x) c i).card) (κ := kap (orthGraph x) c) (t := tt x c) ?_ ?_
  · refine ⟨top, dir, fun i => cov _, fun i => ?_, ee_le h4 hc, ee_two h4 hc, fun i => Finset.card_filter_le _ _, by omega, fun i => ?_, fun i => ?_, fun i => ?_, fun i e => ?_,
      by omega, by omega, ?_⟩
    · have := no_private_edge hd h hc tr i
      have := cov (c i); have := cov (c (i + 1)); omega
    · have := an i; have := ap i
      unfold kap bb; omega
    · have := kap_ge hd h hc tr i
      have := an i; have := ap i; omega
    · have f := four h (c i)
      have f' := fun q => five h (v := c i) q
      have := kk i
      rw [h12] at f f'
      exact ⟨by omega, fun q => by have := f' q; omega⟩
    · have := pair h (hc.adj i) (Finset.card_eq_zero.1 e)
      have := kk i; have := kk (i + 1); omega
    · refine le_trans (Finset.sum_le_sum fun i _ => ?_) (p1.trans (by omega))
      have := only_le h4 hc i
      have := kk i
      have := kc i
      omega
  · have T := three hd h hc tr
    refine ⟨tt_nonneg, fun i => (tt_lt h hc i).le, four_eq h hc, Kp x c, Km x c, fun i => ?_, fun i => (T i).2.2⟩
    have p := (T (i + 4)).1
    have m := (T (i + 1)).2.1
    rw [(ix i).2.2.2.2.2.2.2.2.2.2.2.2.1] at p
    rw [(ix i).2.2.2.1] at m
    have a1 := congrFun aa i
    have a2 := congrFun aa' i
    beta_reduce at a1 a2
    have := Kp_le h hc i
    have := Km_le h hc i
    rw [a1] at *
    rw [a2] at *
    exact ⟨p, m, by assumption, by assumption⟩

/-- **052d, section 4.**  Twelve bases, at least 29 rays, every ray in a base, a pentagon: not every pentagon meets every odd hole. -/
theorem no_all_twelve (hd : HolesDecide (orthGraph x)) (h : IsKS x) (h12 : (bases (orthGraph x)).card = 12) (hn : 29 ≤ Fintype.card V)
    (cov : ∀ v, 1 ≤ r (orthGraph x) v) (hc : Ring (orthGraph x) c) : ¬∀ c', Ring (orthGraph x) c' → Meets (orthGraph x) c' := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => r (orthGraph x) (c i)) Finset.univ_nonempty
  have hc1 : Ring (orthGraph x) fun i => c (i + j) :=
    ⟨fun a b e => add_right_cancel (hc.inj e), fun i => by have := hc.adj (i + j); rwa [add_right_comm] at this⟩
  by_cases hd' : r (orthGraph x) (c (4 + j)) ≤ r (orthGraph x) (c (1 + j))
  · exact no_all_numbered hd h h12 hn cov hc1 (fun i => by simpa using hj (i + j) (Finset.mem_univ _)) hd'
  · have hc2 : Ring (orthGraph x) fun i => c (-i + j) :=
      ⟨fun a b e => neg_injective (add_right_cancel (hc.inj e)), fun i => by
        have := hc1.adj (-(i + 1))
        rw [(by decide : ∀ i : Fin 5, -(i + 1) + 1 = -i) i] at this
        exact this.symm⟩
    exact no_all_numbered hd h h12 hn cov hc2 (fun i => by simpa using hj (-i + j) (Finset.mem_univ _)) (not_le.1 hd').le

end TwoHoles
