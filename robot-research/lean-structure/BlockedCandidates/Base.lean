import BlockedCandidates.Save

/-!
# The savings of one base sum to the entry of the table
-/

open MeasureTheory
open scoped InnerProductSpace

namespace BlockedCandidates

open Classical TriangleRules ReflectedRepairs SinksCandidates
open NoFourfold (Covered Shared through)
open FlatBudget TakeOver PatternRule
open SixCycles (savS savS_nonneg star_savS)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

lemma others {t : Finset V} (h : t.card = 3) {v : V} (hv : v ∈ t) : ∃ a w, v ≠ a ∧ v ≠ w ∧ a ≠ w ∧ t = {v, a, w} := by
  obtain ⟨a, w, haw, e⟩ := Finset.card_eq_two.1 (show (t.erase v).card = 2 by rw [Finset.card_erase_of_mem hv, h])
  have ha : a ∈ t.erase v := by rw [e]; simp
  have hw : w ∈ t.erase v := by rw [e]; simp
  exact ⟨a, w, (Finset.ne_of_mem_erase ha).symm, (Finset.ne_of_mem_erase hw).symm, haw, by rw [← Finset.insert_erase hv, e]⟩

lemma far_le (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) {a : V} {t : Finset V} (ta : t ∈ through T a) (sa : Shared T a) : far T t a ≤ 2 := by
  obtain ⟨p, q, hpq, h⟩ := Finset.card_eq_two.1 (le_antisymm (hF a) (shared_iff.1 sa))
  have : t = p ∨ t = q := by rw [h] at ta; simpa using ta
  rcases this with rfl | rfl
  · rw [far_eq hT hpq.symm (h.trans (Finset.pair_comm _ _))]; exact HighMultiplicity.cm_le_two hT sa (by rw [h]; simp)
  · rw [far_eq hT hpq h]; exact HighMultiplicity.cm_le_two hT sa (by rw [h]; simp)

section
variable (hS : SavingsTable) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T)
include hS hT hF

/-- One private ray with `m = 1`; the two others in the order of the list `singles`. -/
lemma single_num (b : Bool) {v a w : V} {t : Finset V} (ht : t ∈ T) (e : t = {v, a, w}) (aw : a ≠ w)
    (sv : ¬Shared T v) (ord : ¬Shared T a ∨ (Shared T a ∧ Shared T w ∧ far T t a ≤ far T t w)) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    (tab b (sharedIn T t).card (sInf {i | ∃ v ∈ sharedIn T t, i = far T t v}) ((sharedIn T t).sup (far T t)) 1 : ℝ) ≤
      own b θ + save b (kind T t a) (JJ θ) + save b (kind T t w) (JJ (Real.pi / 2 - θ)) := by
  have C := (hS b).1
  have at' : a ∈ t := by rw [e]; simp
  have wt : w ∈ t := by rw [e]; simp
  have fl := fun (u : V) (ut : u ∈ t) (su : Shared T u) => far_le hT hF (mem_through.2 ⟨ht, ut⟩) su
  have use : ∀ r ∈ singles, (if b then (r.2.2.2 : ℝ) else r.2.2.1) ≤ own b θ + save b r.1 (JJ θ) + save b r.2.1 (JJ (Real.pi / 2 - θ)) :=
    fun r hr => C r hr θ hθ
  rcases ord with sa | ⟨sa, sw, le⟩
  · by_cases sw : Shared T w
    · have s : sharedIn T t = {w} := by
        unfold sharedIn; rw [e]; ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩
          exacts [absurd h sv, absurd h sa, rfl]
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), sw⟩
      have i1 : {i | ∃ v ∈ ({w} : Finset V), i = far T t v} = {far T t w} := by ext i; simp
      have := fl w wt sw
      unfold kind kd
      rw [if_neg sa, if_pos sw, s, i1, csInf_singleton, Finset.sup_singleton, Finset.card_singleton, if_pos rfl]
      generalize far T t w = i at *
      interval_cases i
      · have := use (.many, .one 0, 114641, 103767) (by simp [singles]); cases b <;> simpa [tab] using this
      · have := use (.many, .one 1, 145865, 133206) (by simp [singles]); cases b <;> simpa [tab] using this
      · have := use (.many, .one 2, 187901, 155626) (by simp [singles]); cases b <;> simpa [tab] using this
    · have s : sharedIn T t = ∅ := by
        unfold sharedIn; rw [e, Finset.filter_eq_empty_iff]; intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      unfold kind
      rw [if_neg sa, if_neg sw, s, Finset.card_empty]
      have := use (.many, .many, 187901, 120221) (by simp [singles]); cases b <;> simpa [tab] using this
  · have s : sharedIn T t = {a, w} := by
      unfold sharedIn; rw [e]; ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩
        exacts [absurd h sv, Or.inl rfl, Or.inr rfl]
      · rintro (rfl | rfl)
        exacts [⟨Or.inr (Or.inl rfl), sa⟩, ⟨Or.inr (Or.inr rfl), sw⟩]
    have i1 : sInf {i | ∃ v ∈ ({a, w} : Finset V), i = far T t v} = far T t a := by
      have : {i | ∃ v ∈ ({a, w} : Finset V), i = far T t v} = {far T t a, far T t w} := by ext i; simp
      rw [this]
      exact le_antisymm (Nat.sInf_le (by simp)) (le_csInf ⟨_, Or.inl rfl⟩ (by rintro _ (rfl | rfl); exacts [le_rfl, le]))
    have := fl w wt sw
    unfold kind kd
    rw [if_pos sa, if_pos sw, s, i1, Finset.sup_insert, Finset.sup_singleton, sup_eq_right.2 le, Finset.card_pair aw, if_neg (by norm_num), if_neg (by norm_num)]
    generalize far T t w = j at *
    generalize far T t a = i at *
    interval_cases j <;> interval_cases i
    · have := use (.two 0, .two 0, 71451, 71959) (by simp [singles]); cases b <;> simpa [tab] using this
    · have := use (.two 0, .two 1, 89991, 113995) (by simp [singles]); cases b <;> simpa [tab] using this
    · have := use (.two 1, .two 1, 132027, 156031) (by simp [singles]); cases b <;> simpa [tab] using this
    · have := use (.two 0, .two 2, 114641, 155626) (by simp [singles]); cases b <;> simpa [tab] using this
    · have := use (.two 1, .two 2, 144353, 185339) (by simp [singles]); cases b <;> simpa [tab] using this
    · have := use (.two 2, .two 2, 187901, 228887) (by simp [singles]); cases b <;> simpa [tab] using this

/-- Two private rays `v`, `v'` with `m = 1`. -/
lemma double_num (b : Bool) {v v' a : V} {t : Finset V} (ht : t ∈ T) (e : t = {v, a, v'})
    (sv : ¬Shared T v) (sv' : ¬Shared T v') {θ θ' : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) (hθ' : θ' ∈ Set.Icc 0 (Real.pi / 2)) :
    (tab b (sharedIn T t).card (sInf {i | ∃ v ∈ sharedIn T t, i = far T t v}) ((sharedIn T t).sup (far T t)) 2 : ℝ) ≤
      own b θ + own b θ' + max 0 (LL θ' - JJ (Real.pi / 2 - θ) / 2) / 2 +
      max 0 (LL θ - JJ (Real.pi / 2 - θ') / 2) / 2 + max (save b (kind T t a) (JJ θ)) (save b (kind T t a) (JJ θ')) := by
  have at' : a ∈ t := by rw [e]; simp
  have use := fun r hr => (hS b).2.1 r hr θ hθ θ' hθ'
  by_cases sa : Shared T a
  · have s : sharedIn T t = {a} := by
      unfold sharedIn; rw [e]; ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩
        exacts [absurd h sv, rfl, absurd h sv']
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), sa⟩
    have i1 : {i | ∃ v ∈ ({a} : Finset V), i = far T t v} = {far T t a} := by ext i; simp
    have := far_le hT hF (mem_through.2 ⟨ht, at'⟩) sa
    unfold kind kd
    rw [if_pos sa, s, i1, csInf_singleton, Finset.sup_singleton, Finset.card_singleton, if_pos rfl]
    generalize far T t a = i at *
    interval_cases i
    · have := use (.one 0, 153147, 196246) (by simp [doubles]); cases b <;> simpa [tab] using this
    · have := use (.one 1, 178553, 239143) (by simp [doubles]); cases b <;> simpa [tab] using this
    · have := use (.one 2, 215703, 279084) (by simp [doubles]); cases b <;> simpa [tab] using this
  · have s : sharedIn T t = ∅ := by
      unfold sharedIn; rw [e, Finset.filter_eq_empty_iff]; intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    unfold kind
    rw [if_neg sa, s, Finset.card_empty]
    have := use (.many, 215703, 216050) (by simp [doubles]); cases b <;> simpa [tab] using this

/-- Three private rays with `m = 1`. -/
lemma triple_num (b : Bool) {t : Finset V} (st : ∀ v ∈ t, ¬Shared T v) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    (tab b (sharedIn T t).card (sInf {i | ∃ v ∈ sharedIn T t, i = far T t v}) ((sharedIn T t).sup (far T t)) 3 : ℝ) ≤
      3 * (own b θ + LL θ / 2 - (JJ θ + JJ (Real.pi / 2 - θ)) / 8) := by
  have s : sharedIn T t = ∅ := by unfold sharedIn; rw [Finset.filter_eq_empty_iff]; exact st
  rw [s, Finset.card_empty]
  have := (hS b).2.2 θ hθ; cases b <;> simpa [tab] using this

/-- **The rays of a base save together the entry of the table.** -/
theorem base_save (hx : IsEmbedding G x) (b : Bool) {t : Finset V} (ht : t ∈ T) (hm : ∀ v ∈ priv T, 1 ≤ ex G T v) :
    ∃ h : V → ℝ, (∀ a ∈ t, Ok b G T x a t (h a)) ∧ (saving b G T t : ℝ) ≤ ∑ a ∈ t, h a := by
  have c3 := (hT t ht).card_eq
  set O := t.filter fun v => (through T v).card = 1 ∧ ex G T v = 1 with hO
  have mO : ∀ {v}, v ∈ O ↔ v ∈ t ∧ (through T v).card = 1 ∧ ex G T v = 1 := fun {v} => by rw [hO, Finset.mem_filter]
  have sv : saving b G T t = tab b (sharedIn T t).card (sInf {i | ∃ v ∈ sharedIn T t, i = far T t v}) ((sharedIn T t).sup (far T t)) O.card := rfl
  rw [sv]
  rcases Finset.eq_empty_or_nonempty O with h | ⟨v, hv⟩
  · exact ⟨fun _ => 0, fun a ha => ok_zero hx hT b ht ha, by rw [h]; simp [tab]⟩
  obtain ⟨vt, pv, v1⟩ := mO.1 hv
  have nv : ¬Shared T v := (priv_of pv).2
  have q2 : (sharedIn T t).card ≤ 2 := by
    have := Finset.card_le_card (show sharedIn T t ⊆ t.erase v from fun u hu => Finset.mem_erase.2
      ⟨fun e => nv (e ▸ (Finset.mem_filter.1 hu).2), (Finset.mem_filter.1 hu).1⟩)
    rwa [Finset.card_erase_of_mem vt, c3] at this
  have take := fun {a : V} (at' : a ∈ t) (ha : a ∉ O) {J : ℝ} (hJ : Offer G T x a t J) =>
    ok_take hx hT b ht at' hm (fun h1 h2 => ha (mO.2 ⟨at', h1, h2⟩)) q2 hJ
  have z1 : ∀ {v}, v ∈ O → ∃ z, ext G T v = {z} := fun hv => Finset.card_eq_one.1 (mO.1 hv).2.2
  obtain ⟨a, w, va, vw, aw, e⟩ := others c3 vt
  have sum3 : ∀ (h : V → ℝ) {v a w : V}, v ≠ a → v ≠ w → a ≠ w → t = {v, a, w} → ∑ u ∈ t, h u = h v + h a + h w := fun h v a w va vw aw e => by
    rw [e, Finset.sum_insert (by simp [va, vw]), Finset.sum_pair aw]; ring
  -- one private ray with `m = 1`
  have one : ∀ {a w : V}, v ≠ a → v ≠ w → a ≠ w → t = {v, a, w} → a ∉ O → w ∉ O →
      (¬Shared T a ∨ (Shared T a ∧ Shared T w ∧ far T t a ≤ far T t w)) →
      ∃ h : V → ℝ, (∀ a ∈ t, Ok b G T x a t (h a)) ∧ (tab b (sharedIn T t).card (sInf {i | ∃ v ∈ sharedIn T t, i = far T t v})
        ((sharedIn T t).sup (far T t)) O.card : ℝ) ≤ ∑ a ∈ t, h a := by
    intro a w va vw aw e ha hw ord
    have at' : a ∈ t := by rw [e]; simp
    have wt : w ∈ t := by rw [e]; simp
    obtain ⟨z, hz⟩ := z1 hv
    obtain ⟨θ, hθ, l1, l2, o1, o2⟩ := offers hx hT ht e va vw aw pv hz
    have c : O.card = 1 := Finset.card_eq_one.2 ⟨v, Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun u hu => by
      have := (mO.1 hu).1; rw [e] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      exacts [rfl, absurd hu ha, absurd hu hw]⟩⟩
    refine ⟨fun u => if u = v then own b θ + 0 else if u = a then save b (kind T t a) (JJ θ) else save b (kind T t w) (JJ (Real.pi / 2 - θ)), ?_, ?_⟩
    · intro u hu
      have := hu; rw [e] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · simp only [if_true]; exact ok_own hx hT b ht hu pv v1 l1 l2 (savS_nonneg _ _)
      · simp only [if_neg va.symm, if_true]; exact take hu ha o1
      · simp only [if_neg vw.symm, if_neg aw.symm]; exact take hu hw o2
    · rw [sum3 _ va vw aw e, c]
      simp only [if_true, if_neg va.symm, if_neg vw.symm, if_neg aw.symm, add_zero]
      exact single_num hS hT hF b ht e aw nv ord hθ
  -- two of them
  have two : ∀ {a v' : V}, v ≠ a → v ≠ v' → a ≠ v' → t = {v, a, v'} → a ∉ O → v' ∈ O →
      ∃ h : V → ℝ, (∀ a ∈ t, Ok b G T x a t (h a)) ∧ (tab b (sharedIn T t).card (sInf {i | ∃ v ∈ sharedIn T t, i = far T t v})
        ((sharedIn T t).sup (far T t)) O.card : ℝ) ≤ ∑ a ∈ t, h a := by
    intro a v' va vv av e ha hv'
    have at' : a ∈ t := by rw [e]; simp
    obtain ⟨vt', pv', v1'⟩ := mO.1 hv'
    obtain ⟨z, hz⟩ := z1 hv
    obtain ⟨z', hz'⟩ := z1 hv'
    obtain ⟨θ, hθ, l1, l2, o1, o2⟩ := offers hx hT ht e va vv av pv hz
    obtain ⟨θ', hθ', l1', l2', o1', o2'⟩ := offers hx hT ht (v := v') (a := a) (w := v) (by rw [e]; ext; simp; tauto) av.symm vv.symm va.symm pv' hz'
    have c : O.card = 2 := by
      have : O = {v, v'} := by
        ext u; rw [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hu
          have := (mO.1 hu).1; rw [e] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          exacts [Or.inl rfl, absurd hu ha, Or.inr rfl]
        · rintro (rfl | rfl) <;> assumption
      rw [this, Finset.card_pair vv]
    refine ⟨fun u => if u = v then own b θ + max 0 (LL θ - JJ (Real.pi / 2 - θ') / 2) / 2 else
      if u = a then max (save b (kind T t a) (JJ θ)) (save b (kind T t a) (JJ θ')) else own b θ' + max 0 (LL θ' - JJ (Real.pi / 2 - θ) / 2) / 2, ?_, ?_⟩
    · intro u hu
      have := hu; rw [e] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · simp only [if_true]; exact ok_own hx hT b ht hu pv v1 l1 l2 (sav_one hx hT ht hu pv v1 l1 o2')
      · simp only [if_neg va.symm, if_true]
        rcases max_choice (save b (kind T t u) (JJ θ)) (save b (kind T t u) (JJ θ')) with h | h <;> rw [h]
        exacts [take hu ha o1, take hu ha o1']
      · simp only [if_neg vv.symm, if_neg av.symm]; exact ok_own hx hT b ht hu pv' v1' l1' l2' (sav_one hx hT ht hu pv' v1' l1' o2)
    · rw [sum3 _ va vv av e, c]
      simp only [if_true, if_neg va.symm, if_neg vv.symm, if_neg av.symm]
      have := double_num hS hT hF b ht e nv (priv_of pv').2 hθ hθ'
      linarith
  have e' : t = {v, w, a} := by rw [e]; ext; simp; tauto
  by_cases ha : a ∈ O <;> by_cases hw : w ∈ O
  · -- three of them
    obtain ⟨at', pa, a1⟩ := mO.1 ha
    obtain ⟨wt, pw, w1⟩ := mO.1 hw
    obtain ⟨z, hz⟩ := z1 hv
    obtain ⟨z', hz'⟩ := z1 ha
    obtain ⟨z'', hz''⟩ := z1 hw
    obtain ⟨θ, hθ, l1, l2, o1, o2⟩ := offers hx hT ht e va vw aw pv hz
    obtain ⟨φ, hφ, k1, k2, p1, p2⟩ := offers hx hT ht (v := a) (a := v) (w := w) (by rw [e]; ext; simp; tauto) va.symm aw vw pa hz'
    obtain ⟨χ, hχ, j1, j2, q1, q2'⟩ := offers hx hT ht (v := w) (a := v) (w := a) (by rw [e]; ext; simp; tauto) vw.symm aw.symm va pw hz''
    have c : O.card = 3 := by
      have : O = t := Finset.Subset.antisymm (Finset.filter_subset _ _) fun u hu => by
        rw [e] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      rw [this, c3]
    have avg : ∀ {v : V} {θ J J' : ℝ}, v ∈ t → (through T v).card = 1 → ex G T v = 1 → mass (Lo G T x v) = LL θ → Offer G T x v t J → Offer G T x v t J' →
        (LL θ - (J + J') / 4) / 2 ≤ savS G T x v t := fun {v θ J J'} vt pv v1 l o o' => by
      have a1 := sav_one hx hT ht vt pv v1 l o
      have a2 := sav_one hx hT ht vt pv v1 l o'
      have := le_max_right 0 (LL θ - J / 2)
      have := le_max_right 0 (LL θ - J' / 2)
      linarith
    refine ⟨fun u => if u = v then own b θ + (LL θ - (JJ φ + JJ χ) / 4) / 2 else
      if u = a then own b φ + (LL φ - (JJ θ + JJ (Real.pi / 2 - χ)) / 4) / 2 else
        own b χ + (LL χ - (JJ (Real.pi / 2 - θ) + JJ (Real.pi / 2 - φ)) / 4) / 2, ?_, ?_⟩
    · intro u hu
      have := hu; rw [e] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · simp only [if_true]; exact ok_own hx hT b ht hu pv v1 l1 l2 (avg hu pv v1 l1 p1 q1)
      · simp only [if_neg va.symm, if_true]; exact ok_own hx hT b ht hu pa a1 k1 k2 (avg hu pa a1 k1 o1 q2')
      · simp only [if_neg vw.symm, if_neg aw.symm]; exact ok_own hx hT b ht hu pw w1 j1 j2 (avg hu pw w1 j1 o2 p2)
    · rw [sum3 _ va vw aw e, c]
      simp only [if_true, if_neg va.symm, if_neg vw.symm, if_neg aw.symm]
      have st : ∀ u ∈ t, ¬Shared T u := fun u hu => by
        rw [e] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        exacts [nv, (priv_of pa).2, (priv_of pw).2]
      have := triple_num hS hT hF b st hθ
      have := triple_num hS hT hF b st hφ
      have := triple_num hS hT hF b st hχ
      linarith
  · exact two vw va aw.symm e' hw ha
  · exact two va vw aw e ha hw
  · by_cases sa : Shared T a
    · by_cases sw : Shared T w
      · rcases le_total (far T t a) (far T t w) with h | h
        · exact one va vw aw e ha hw (Or.inr ⟨sa, sw, h⟩)
        · exact one vw va aw.symm e' hw ha (Or.inr ⟨sw, sa, h⟩)
      · exact one vw va aw.symm e' hw ha (Or.inl sw)
    · exact one va vw aw e ha hw (Or.inl sa)
end

end BlockedCandidates
