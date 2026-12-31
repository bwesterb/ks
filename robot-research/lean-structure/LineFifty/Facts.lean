import LineFifty.Line
import LineFifty.Table

/-!
# What the cited results give on a line (as `HigherCounts.Facts` and `HigherCounts.Combine`)
-/

open Classical TriangleRules

namespace LineFifty

open HigherCounts hiding mem_mlists lo mlists check text proved rows slack Good Codes
open NoFourfold (Shared through)
open ReflectedRepairs (ex OfType surplus pOne)
open EndPrices (IsShared zz mm qq kk partners bases mem_bases)
open EndpointCaps (Sh mem_Sh)
open ThreeLoose (numExtra)

theorem mem_mlists {W : Type} {c m : W → ℕ} : ∀ l : List W, (∀ v ∈ l, lo (c v) ≤ m v ∧ m v + zc (c v) ≤ 4) → l.map m ∈ mlists (l.map c)
  | [], _ => by simp [mlists]
  | v :: l, h => by
    have h1 := h v (by simp)
    simp only [List.map_cons, mlists, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨m v - lo (c v), by omega, l.map m, mem_mlists l fun u hu => h u (List.mem_cons_of_mem _ hu), by rw [Nat.sub_add_cancel h1.1]⟩

section
variable {L : Bases} {y : Fin 29 → E} (D : Good L) (Y : Sys L y)

local notation "𝔾" => orthGraph y
local notation "𝕋" => List.toFinset L

include D Y

theorem not_partner {v u : Fin 29} {t : Finset (Fin 29)} (ht : t ∈ L) (hv : v ∈ t) (hu : u ∈ t) : ¬Partner 𝔾 v u := fun h =>
  (EndPrices.partner_iff.1 h).2 ⟨t, by rw [Y.eq]; simpa using ht, hv, hu⟩

theorem mates_eq {v : Fin 29} (hv : v ∈ cen L) : zz 𝔾 v = code L v / 10 + code L v % 10 := by
  rw [← D.mates v hv]
  unfold zz zl
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 29).filter _)]
  congr 1; ext u
  simp only [EndPrices.mates, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter, List.mem_finRange, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true, isShared D Y]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1.1.symm, h3⟩, ?_⟩
    by_contra hn
    refine h2 (EndPrices.partner_iff.2 ⟨h1, ?_⟩)
    rintro ⟨t, ht, a, b⟩
    rw [Y.eq] at ht
    exact hn ⟨t, by simpa using ht, a, b⟩
  · rintro ⟨⟨h1, h2⟩, t, ht, a, b⟩
    have hb : t ∈ bases 𝔾 := by rw [Y.eq]; simpa using ht
    exact ⟨⟨(mem_bases.1 hb).1 (Finset.mem_coe.2 a) (Finset.mem_coe.2 b) (Ne.symm h1), not_partner D Y ht a b⟩, h2⟩

theorem tri_iff {v : Fin 29} (hv : v ∈ cen L) : code L v / 10 = 2 ↔ ManyMates.Tri y v := by
  have h := D.triple v hv
  rw [← decide_eq_true_iff (p := code L v / 10 = 2), ← h]
  unfold triL ManyMates.Tri
  rw [List.any_eq_true, Y.eq]
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, mem_thr, List.mem_toFinset,
    isShared D Y]
  exact ⟨fun ⟨t, ⟨a, b⟩, c⟩ => ⟨t, a, b, fun u hu => (c u).resolve_left (not_not.2 hu)⟩, fun ⟨t, a, b, c⟩ => ⟨t, ⟨a, b⟩, fun u => or_iff_not_imp_left.2 fun h => c u (not_not.1 h)⟩⟩

/-- A base of a centre without other centres. -/
theorem lonely {v u : Fin 29} {t : Finset (Fin 29)} (h : ReflectedRepairs.cm 𝕋 t v = 0) (hu : u ∈ t) (uv : u ≠ v) : ∀ r ∈ bases 𝔾, u ∈ r → t ∈ bases 𝔾 → r = t := by
  intro r hr ur ht
  rw [Y.eq] at hr ht
  by_contra hn
  exact uv (cm_zero h (Finset.mem_filter.2 ⟨hu, two_through hn hr ht ur hu⟩))

theorem codes (C : Named) (h20 : ∀ v ∈ cen L, code L v = 20 → 1 ≤ mm 𝔾 v) : Codes y (code L) := by
  have S := flat12 D Y
  have hT : ∀ t ∈ 𝕋, (𝔾).IsNClique 3 t := fun t ht => mem_bases.1 (by rw [Y.eq]; exact ht)
  have hG : GraphUncolourable 𝔾 𝕋 := by have := Y.ks.uncol; rw [← Y.eq]; exact this
  have hc : ReflectedRepairs.RayCritical 𝔾 𝕋 := by have := critical C.twelve S (by simp); rwa [Y.eq] at this
  refine ⟨fun v hv => D.codes v ((isShared D Y).1 hv), fun v hv => mates_eq D Y ((isShared D Y).1 hv), fun v hv => tri_iff D Y ((isShared D Y).1 hv), fun v hv => ?_, fun v hv => ?_⟩
  · have hv := (isShared D Y).1 hv
    have ty := type D v hv
    have h1 := D.codes v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with h | h | h | h | h
    · obtain ⟨⟨s, t, st, th, c1, c2⟩, -⟩ := ty
      rw [h] at c1 c2
      have ms : s ∈ through 𝕋 v := by rw [th]; simp
      have mt : t ∈ through 𝕋 v := by rw [th]; simp
      obtain ⟨sT, vs⟩ := FlatBudget.mem_through.1 ms
      obtain ⟨tT, vt⟩ := FlatBudget.mem_through.1 mt
      rw [← Y.eq] at sT tT
      rw [h]
      refine two_extra C.forcing S (by simp) sT tT st vs vt (fun u hu uv r hr ur => ?_) fun r hr vr => ?_
      · rcases (show u ∈ s ∨ u ∈ t by simpa using hu) with h | h
        exacts [Or.inl (lonely D Y c1 h uv r hr ur sT), Or.inr (lonely D Y c2 h uv r hr ur tT)]
      · rw [Y.eq] at hr
        have : r ∈ through 𝕋 v := FlatBudget.mem_through.2 ⟨hr, vr⟩
        rw [th] at this; simpa using this
    · rw [h, ← ex_eq D Y]
      exact BlockedCandidates.active_le hT hG hc ty.1 ty.2 (by rw [h])
    · rw [h]; exact Nat.zero_le _
    · rw [h]; exact h20 v hv h
    · rw [h]; exact Nat.zero_le _
  · have h1 := load_eq S C.load (by simp) v
    have h2 := (isShared D Y).1 hv
    rw [numBases_eq' D Y, mem_cen.1 h2] at h1; omega

theorem privates (C : Named) (v : Fin 29) (hv : ¬IsShared 𝔾 v) : 1 ≤ mm 𝔾 v ∧ kk 𝔾 v ≤ 5 := by
  have S := flat12 D Y
  have hG : GraphUncolourable 𝔾 𝕋 := by have := Y.ks.uncol; rw [← Y.eq]; exact this
  have hc : ReflectedRepairs.RayCritical 𝔾 𝕋 := by have := critical C.twelve S (by simp); rwa [Y.eq] at this
  have h1 := D.one_two v (List.mem_finRange v)
  have h2 : (thr L v).length = 1 := h1.resolve_right fun h => hv ((isShared D Y).2 (mem_cen.2 h))
  refine ⟨?_, ?_⟩
  · rw [← ex_eq D Y]; exact ReflectedRepairs.private_pos hG hc (by rw [card_through D, h2])
  · have h1 := load_eq S C.load (by simp) v
    rw [numBases_eq' D Y, h2] at h1; omega

/-- **`E ≥ 24`** (046b, a theorem of `SinksCandidates`). -/
theorem least24 (C : Named) : 24 ≤ numExtra 𝔾 := by
  have S := flat12 D Y
  have hT : ∀ t ∈ 𝕋, (𝔾).IsNClique 3 t := fun t ht => mem_bases.1 (by rw [Y.eq]; exact ht)
  have hG : GraphUncolourable 𝔾 𝕋 := by have := Y.ks.uncol; rw [← Y.eq]; exact this
  have hc : ReflectedRepairs.RayCritical 𝔾 𝕋 := by have := critical C.twelve S (by simp); rwa [Y.eq] at this
  have h := (SinksCandidates.the_table_critical y 𝔾 𝕋 Y.ks.embedding hT (flat D) hG hc).1
  have e : ∀ s : Finset (Fin 29), (∀ v, v ∈ s) → s.card = 29 := fun s hs => by rw [Finset.eq_univ_iff_forall.2 hs]; simp
  have h2 := h (e _ fun v => by obtain ⟨t, ht, hv⟩ := covered D Y v; simp only [Finset.mem_biUnion, id]; exact ⟨t, ht, hv⟩) (by rw [List.toFinset_card_of_nodup D.nodup, D.length])
  have e1 : numExtra 𝔾 = FlatBudget.numExtra 𝔾 𝕋 := by
    unfold numExtra FlatBudget.numExtra
    refine SimpleGraph.Iso.card_edgeFinset_eq ⟨Equiv.refl _, fun {v u} => ?_⟩
    change (FlatBudget.extraGraph 𝔾 𝕋).Adj v u ↔ Partner 𝔾 v u
    symm
    rw [EndPrices.partner_iff, Y.eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun t ht a b => h2 ⟨t, ht, a, b⟩⟩, covered D Y v, covered D Y u⟩
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h1, fun ⟨t, ht, a, b⟩ => h2 t ht a b⟩
  rw [e1]; exact h2

/-- **A centre of code 20 without extra neighbours**: its base of three centres is redundant. -/
theorem twenty {v : Fin 29} (hv : v ∈ cen L) (h : code L v = 20) (h0 : mm 𝔾 v = 0) :
    ∃ B ∈ L, (∀ u ∈ B, u ∈ cen L) ∧ GraphUncolourable 𝔾 ((bases 𝔾).erase B) := by
  have S := flat12 D Y
  obtain ⟨⟨s, t, st, th, c1, c2⟩, -⟩ := type D v hv
  rw [h] at c1 c2
  have ms : s ∈ through 𝕋 v := by rw [th]; simp
  have mt : t ∈ through 𝕋 v := by rw [th]; simp
  obtain ⟨sT, vs⟩ := FlatBudget.mem_through.1 ms
  obtain ⟨tT, vt⟩ := FlatBudget.mem_through.1 mt
  have sL : s ∈ L := by simpa using sT
  rw [← Y.eq] at sT tT
  refine ⟨s, sL, fun u hu => ?_, by convert redundant S sT tT st vs vt (fun r hr vr => by
    rw [Y.eq] at hr
    have : r ∈ through 𝕋 v := FlatBudget.mem_through.2 ⟨hr, vr⟩
    rw [th] at this; simpa using this) (fun u hu uv r hr ur => lonely D Y c2 hu uv r hr ur tT) h0⟩
  · by_cases uv : u = v
    · rwa [uv]
    · have h3 := (mem_bases.1 sT).card_eq
      have e : FlatBudget.sharedIn 𝕋 s = s := by
        refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
        have h4 : v ∈ FlatBudget.sharedIn 𝕋 s := Finset.mem_filter.2 ⟨vs, (shared_iff D).2 hv⟩
        have h5 := cm_card h4
        omega
      rw [← e] at hu
      exact (shared_iff D).1 (Finset.mem_filter.1 hu).2

end

/-- **It is enough to treat the rays `0, …, 28`.** -/
theorem atLeast_of {i n : ℕ} (D : Good (line i)) (h : ∀ y : Fin 29 → E, Sys (line i) y → n ≤ numExtra (orthGraph y)) : AtLeast i n := by
  intro V _ x hx hV ⟨e, he⟩
  have hb : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).2 ⟨e.injective, by simp [hV]⟩
  let ε := Equiv.ofBijective e hb
  let y : Fin 29 → E := fun i => x (e i)
  let φ : orthGraph y ≃g orthGraph x := ⟨ε, by
    intro a b
    exact ⟨fun h => ⟨fun h' => h.1 (by rw [h']), h.2⟩, fun h => ⟨fun h' => h.1 (e.injective h'), h.2⟩⟩⟩
  have ks : IsKS y := by
    refine ⟨fun v => hx.ne_zero _, fun v w h => hx.not_parallel _ _ fun h' => h (e.injective h'), fun c hc => ?_⟩
    obtain ⟨u, v, w, h1, h2, h3, h4⟩ := hx.uncolourable (e '' c) (by
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
      exact hc v hv w hw fun h' => h (by rw [h']))
    obtain ⟨u, rfl⟩ := hb.2 u; obtain ⟨v, rfl⟩ := hb.2 v; obtain ⟨w, rfl⟩ := hb.2 w
    exact ⟨u, v, w, fun h => h1 (by rw [h]), fun h => h2 (by rw [h]), fun h => h3 (by rw [h]), h4.1, h4.2.1, h4.2.2.1, fun h => h4.2.2.2.1 ⟨u, h, rfl⟩, fun h => h4.2.2.2.2.1 ⟨v, h, rfl⟩,
      fun h => h4.2.2.2.2.2 ⟨w, h, rfl⟩⟩
  have eq : bases (orthGraph y) = (line i).toFinset := by
    ext t
    have h1 : t ∈ bases (orthGraph y) ↔ t.map e ∈ bases (orthGraph x) := by
      rw [mem_bases, mem_bases, SimpleGraph.isNClique_iff, SimpleGraph.isNClique_iff, Finset.card_map]
      refine and_congr_left fun _ => ⟨fun h => ?_, fun h a ha b hb hab => ?_⟩
      · rintro _ ha _ hb hab
        obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
        obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
        exact φ.map_adj_iff.2 (h ha' hb' fun h' => hab (by rw [h']))
      · have h' : (orthGraph x).Adj (e a) (e b) := h (Finset.mem_coe.2 (Finset.mem_map_of_mem e ha)) (Finset.mem_coe.2 (Finset.mem_map_of_mem e hb)) fun h' => hab (e.injective h')
        exact φ.map_adj_iff.1 h'
    rw [h1]
    have h2 : t.map e ∈ bases (orthGraph x) ↔ t.map e ∈ (line i).toFinset.map (Finset.mapEmbedding e).toEmbedding := by
      have : bases (orthGraph x) = (line i).toFinset.map (Finset.mapEmbedding e).toEmbedding := he
      rw [this]
    rw [h2]
    exact Finset.mem_map' (Finset.mapEmbedding e).toEmbedding
  have h1 := h y ⟨ks, eq⟩
  have e1 : numExtra (orthGraph y) = numExtra (orthGraph x) := by unfold numExtra; exact (extraIso φ).card_edgeFinset_eq
  have e2 := edges (flat12 D ⟨ks, eq⟩)
  have e3 : (orthGraph y).edgeFinset.card = (orthGraph x).edgeFinset.card := φ.card_edgeFinset_eq
  omega

section
variable {L : Bases} {y : Fin 29 → E} (D : Good L) (Y : Sys L y)

local notation "𝔾" => orthGraph y
local notation "𝕋" => List.toFinset L

include D Y

theorem sum_cen' (f : Fin 29 → ℕ) : ((cen L).map f).sum = ∑ v ∈ Sh 𝔾, f v := (sum_cen D Y f).symm

/-- **066i on the line**: the condition `ends`. -/
theorem ends_holds (HM : OrdinaryMatching) (C : Codes y (code L)) : ends (codesOf L) ((cen L).map (mm 𝔾)) ((cen L).map (qq 𝔾)) = true := by
  have S := flat12 D Y
  unfold ends codesOf
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, s3_eq, sum_cen' D Y, sum_cen' D Y]
  refine ⟨even_sum, Finset.sum_eq_zero fun v hv => ite_eq_left ?_⟩
  have hv := mem_Sh.1 hv
  by_cases h0 : qq 𝔾 v = 0
  · exact Or.inl h0
  · obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    have p : Partner 𝔾 v u := (Finset.mem_filter.1 h1).2
    have c : Covered y := ⟨Y.ks, by simp, S.twelve, fun v => by
      obtain ⟨t, ht, hv⟩ := covered D Y v; exact ⟨t, by rw [Y.eq]; exact ht, hv⟩⟩
    have e := ((HM y c).2 v u hv h2 p).1
    have m := C.mates v hv; have k := C.mem v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at k
    unfold SmallEnd at e
    omega

/-- The private rays. -/
theorem sum_pr (P : Privates y) : (∑ v with ¬IsShared 𝔾 v, (pr (mm 𝔾 v) : ℝ)) = 22 * 289060 - 133860 * pOne 𝔾 𝕋 + 77840 * surplus 𝔾 𝕋 := by
  have h0 := card_priv D Y
  have e1 : surplus 𝔾 𝕋 = ∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v - 2) := by
    unfold surplus; rw [sum_priv D Y]; exact Finset.sum_congr rfl fun v _ => by rw [ex_eq D Y]
  have e2 : pOne 𝔾 𝕋 = ∑ v with ¬IsShared 𝔾 v, if mm 𝔾 v = 1 then 1 else 0 := by
    unfold pOne; rw [Finset.card_filter, sum_priv D Y]; exact Finset.sum_congr rfl fun v _ => by rw [ex_eq D Y]
  have h : ∑ v with ¬IsShared 𝔾 v, (pr (mm 𝔾 v) + 133860 * if mm 𝔾 v = 1 then 1 else 0) = ∑ v with ¬IsShared 𝔾 v, (289060 + 77840 * (mm 𝔾 v - 2)) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have := P v (Finset.mem_filter.1 hv).2
    have : mm 𝔾 v = 1 ∨ mm 𝔾 v = 2 ∨ mm 𝔾 v = 3 := by omega
    rcases this with h | h | h <;> rw [h] <;> rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← e1, ← e2, Finset.sum_const, h0, smul_eq_mul] at h
  have h' : ((∑ v with ¬IsShared 𝔾 v, pr (mm 𝔾 v) : ℕ) : ℝ) + 133860 * pOne 𝔾 𝕋 = 22 * 289060 + 77840 * surplus 𝔾 𝕋 := by exact_mod_cast h
  push_cast at h'
  linarith

/-- **The end of the proof**: the check, the condition for the `q`, and the necessary inequality. -/
theorem refute (A : Acyclic L) (C : Codes y (code L)) (hp : ∀ v, ¬IsShared 𝔾 v → 1 ≤ mm 𝔾 v ∧ kk 𝔾 v ≤ 5) {tab : ℕ → ℕ → ℕ → ℕ} {cd : List ℕ → List ℕ → List ℕ → Bool}
    (ck : check cd tab L (numExtra 𝔾) = true) (hc : cd (codesOf L) ((cen L).map (mm 𝔾)) ((cen L).map (qq 𝔾)) = true)
    (hI : Privates y → (10 : ℝ) ^ 7 ≤ ∑ v ∈ Sh 𝔾, (tab (code L v) (mm 𝔾 v) (qq 𝔾 v) : ℝ) + ∑ v with ¬IsShared 𝔾 v, (pr (mm 𝔾 v) : ℝ)
      + 15850 * (Turns.untouched y (EndPrices.bases 𝔾) : ℝ) + 94500) : False := by
  obtain ⟨n1, n2, n3⟩ := numbers D Y fun v hv => (hp v hv).1
  have h22 : 22 ≤ ∑ v with ¬IsShared 𝔾 v, mm 𝔾 v := by
    have := Finset.card_nsmul_le_sum (Finset.univ.filter fun v => ¬IsShared 𝔾 v) (mm 𝔾) 1 fun v hv => (hp v (Finset.mem_filter.1 hv).2).1
    rwa [card_priv D Y] at this
  have lm : ∀ v ∈ cen L, lo (code L v) ≤ mm 𝔾 v ∧ mm 𝔾 v + zc (code L v) ≤ 4 := fun v hv => by
    have hv := (isShared D Y).2 hv
    have := C.load v hv; have := C.mates v hv; unfold kk at *; unfold zc
    exact ⟨C.low v hv, by omega⟩
  have r := mem_rowsOf (E := numExtra 𝔾) (mem_mlists (cen L) lm) n1 h22 (by omega) (by omega) (two_holds D Y A (fun v hv => (hp v hv).1) fun v hv => (lm v hv).1)
  unfold check at ck
  rw [List.all_eq_true] at ck
  have c1 := ck _ r
  rw [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at c1
  obtain ⟨H1, c2⟩ := c1
  dsimp only at H1
  have c3 := c2 ((cen L).map (qq 𝔾)) (mem_qlists (cen L) fun v hv => by
    have hv := (isShared D Y).2 hv
    have := C.load v hv; have := C.mates v hv; unfold kk at *; unfold zc
    exact ⟨EndPrices.qq_le v, by omega⟩)
  have c4 := c3
  rw [hc, Bool.not_true, Bool.false_or, Nat.blt_eq] at c4
  have e1 : surplus 𝔾 𝕋 = ∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v - 2) := by
    unfold surplus; rw [sum_priv D Y]; exact Finset.sum_congr rfl fun v _ => by rw [ex_eq D Y]
  have P : Privates y := fun v hv => by
    have h1 := Finset.single_le_sum (f := fun v => mm 𝔾 v - 2) (fun _ _ => Nat.zero_le _) (show v ∈ Finset.univ.filter fun v => ¬IsShared 𝔾 v from Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)
    rw [← e1] at h1
    have := (hp v hv).2; unfold kk at this
    exact ⟨(hp v hv).1, by omega, by omega⟩
  have I := hI P
  have hU := U_eq (flat12 D Y)
  have hs : (Sh 𝔾).card = 7 := by
    have := sum_cen D Y fun _ => 1
    rw [Finset.sum_const, smul_eq_mul, mul_one] at this
    rw [this]; simp [D.seven]
  have zS : ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) = (((codesOf L).map zc).sum : ℕ) := by
    unfold codesOf; rw [List.map_map, sum_cen' D Y]; push_cast
    exact Finset.sum_congr rfl fun v hv => by rw [C.mates v (mem_Sh.1 hv)]; simp [zc]
  have tS : ∑ v ∈ Sh 𝔾, (tab (code L v) (mm 𝔾 v) (qq 𝔾 v) : ℝ) = (s3 tab (codesOf L) ((cen L).map (mm 𝔾)) ((cen L).map (qq 𝔾)) : ℕ) := by
    unfold codesOf; rw [s3_eq, sum_cen' D Y]; push_cast; rfl
  have mS : ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) = (((cen L).map (mm 𝔾)).sum : ℕ) := by rw [sum_cen' D Y]; push_cast; rfl
  have qS : ∑ v ∈ Sh 𝔾, (qq 𝔾 v : ℝ) = (((cen L).map (qq 𝔾)).sum : ℕ) := by rw [sum_cen' D Y]; push_cast; rfl
  rw [hs, zS, mS, qS] at hU
  rw [tS, sum_pr D Y P, hU] at I
  have eD : 44 + surplus 𝔾 𝕋 + ((cen L).map (mm 𝔾)).sum - 2 * numExtra 𝔾 = pOne 𝔾 𝕋 := by omega
  unfold upper lower at c4
  dsimp only at c4
  rw [eD] at c4
  have c5 : ((2 * s3 tab (codesOf L) ((cen L).map (mm 𝔾)) ((cen L).map (qq 𝔾)) + 14777940 + 155680 * surplus 𝔾 𝕋 : ℕ) : ℝ) <
    ((20000000 + (31700 * (numExtra 𝔾 + ((cen L).map (mm 𝔾)).sum) + 15850 * (((cen L).map (qq 𝔾)).sum + ((codesOf L).map zc).sum) + 267720 * pOne 𝔾 𝕋) : ℕ) : ℝ) := by
    exact_mod_cast c4
  push_cast at c5 I
  linarith

end

end LineFifty
