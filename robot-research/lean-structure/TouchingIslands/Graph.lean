import TouchingIslands.Statement

/-! # Single failures in a graph without a four-cycle -/

open Classical TriangleRules OneMistake

namespace TouchingIslands
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {S S' : Set V} {F F' : Finset V}

lemma Sys.adj (h : Sys G T) {t : Finset V} (ht : t ∈ T) {v w : V} (hv : v ∈ t) (hw : w ∈ t) (hne : v ≠ w) : G.Adj v w :=
  (h.tri t ht).isClique hv hw hne

/-- Two joined vertices have at most one common neighbour. -/
lemma Sys.unique (h : Sys G T) {a b c d : V} (ac : a ≠ c) (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) : b = d := by
  by_contra hbd
  exact h.noRing a b c d ac hbd h1 h2 h3 h4

/-- Two members of a base determine the base. -/
lemma Sys.base_unique (h : Sys G T) {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) {v w : V} (hne : v ≠ w) (h1 : v ∈ s) (h2 : w ∈ s)
    (h3 : v ∈ t) (h4 : w ∈ t) : s = t := by
  have sub : ∀ s ∈ T, ∀ t ∈ T, v ∈ s → w ∈ s → v ∈ t → w ∈ t → s ⊆ t := by
    intro s hs t ht h1 h2 h3 h4 z hz
    obtain ⟨u, hu, hu'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {v, w}) (t := t) (by
      rw [(h.tri t ht).card_eq, Finset.card_pair hne]; norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu'
    by_cases zv : z = v
    · rwa [zv]
    by_cases zw : z = w
    · rwa [zw]
    rw [h.unique hne (h.adj hs h1 hz (Ne.symm zv)) (h.adj hs hz h2 zw) (h.adj ht h4 hu (Ne.symm hu'.2)) (h.adj ht hu h3 hu'.1)]
    exact hu
  exact Finset.Subset.antisymm (sub s hs t ht h1 h2 h3 h4) (sub t ht s hs h3 h4 h1 h2)

lemma common_le (h : Sys G T) {v w : V} (hne : v ≠ w) : common T {v, w} ≤ 1 := by
  unfold common
  rw [Finset.card_le_one]
  intro s hs t ht
  simp only [Finset.mem_filter, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hs ht
  exact h.base_unique hs.1 ht.1 hne hs.2.1 hs.2.2 ht.2.1 ht.2.2

section
variable (hS : SingleFailure G T S F)
include hS

lemma SingleFailure.miss : F ∈ T ∧ ∀ v ∈ F, v ∉ S := by
  have : F ∈ failing T S := by rw [hS.one.fails]; exact Finset.mem_singleton_self F
  exact Finset.mem_filter.1 this

lemma SingleFailure.met {t : Finset V} (ht : t ∈ T) (hne : t ≠ F) : ∃ v ∈ t, v ∈ S := by
  by_contra hn
  push Not at hn
  have : t ∈ failing T S := Finset.mem_filter.2 ⟨ht, hn⟩
  rw [hS.one.fails] at this
  exact hne (Finset.mem_singleton.1 this)

/-- **Single failures are maximal**: a vertex in a base that is not selected is joined to a selected one. -/
theorem SingleFailure.blocked (h : Sys G T) {v : V} (hv : v ∈ used T) (hvS : v ∉ S) : ∃ z ∈ S, G.Adj v z := by
  obtain ⟨t, ht, hvt⟩ := hv
  by_cases e : t = F
  · subst e
    by_contra hn
    push Not at hn
    obtain ⟨s, hs, hs'⟩ := h.uncol (insert v S) (by
      rintro a (rfl | ha) b (rfl | hb)
      · exact G.irrefl
      · exact hn b hb
      · exact fun k => hn a ha k.symm
      · exact hS.one.indep a ha b hb)
    by_cases st : s = t
    · subst st; exact hs' v hvt (Set.mem_insert _ _)
    · obtain ⟨z, hz, hzS⟩ := hS.met hs st
      exact hs' z hz (Set.mem_insert_of_mem _ hzS)
  · obtain ⟨z, hz, hzS⟩ := hS.met ht e
    exact ⟨z, hzS, h.adj ht hvt hz (by rintro rfl; exact hvS hzS)⟩

/-- Maximality as a statement on sets. -/
theorem SingleFailure.maximal (h : Sys G T) {D : Set V} (hD : D ⊆ used T) (hi : Indep G D) (hSD : S ⊆ D) : D = S := by
  refine Set.Subset.antisymm (fun v hv => ?_) hSD
  by_contra hn
  obtain ⟨z, hz, a⟩ := hS.blocked h (hD hv) hn
  exact hi v hv z (hSD hz) a

/-- **At least two members.** -/
theorem SingleFailure.two (h : Sys G T) (s : V) : ∃ z ∈ S, z ≠ s := by
  by_contra hn
  push Not at hn
  obtain ⟨hF, hm⟩ := hS.miss
  obtain ⟨a, b, c, ab, ac, bc, e⟩ := Finset.card_eq_three.1 (h.tri F hF).card_eq
  have ma : a ∈ F := by rw [e]; simp
  have mb : b ∈ F := by rw [e]; simp
  have mc : c ∈ F := by rw [e]; simp
  have bl : ∀ v ∈ F, G.Adj v s ∧ s ∈ S := by
    intro v hv
    obtain ⟨z, hz, k⟩ := hS.blocked h ⟨F, hF, hv⟩ (hm v hv)
    have := hn z hz; subst this; exact ⟨k, hz⟩
  exact h.noRing a s b c ab (by rintro rfl; exact hm s mc (bl a ma).2) (bl a ma).1 (bl b mb).1.symm (h.adj hF mb mc bc)
    (h.adj hF mc ma (Ne.symm ac))

end

lemma mem_through {t : Finset V} {v : V} : t ∈ through T v ↔ t ∈ T ∧ v ∈ t := by simp [through]

lemma mult_pos {v : V} (hv : v ∈ used T) : 1 ≤ mult T v := by
  obtain ⟨t, ht, h⟩ := hv
  exact Finset.card_pos.2 ⟨t, mem_through.2 ⟨ht, h⟩⟩

/-- The bases through `x` all contain `y`, but for one. -/
lemma mult_of {B : Finset V} {x y : V} (hB : B ∈ T) (hx : x ∈ B) (hy : y ∉ B) (h : ∀ t ∈ T, x ∈ t → t ≠ B → y ∈ t) :
    mult T x = common T {x, y} + 1 := by
  unfold mult common
  rw [show through T x = insert B {t ∈ T | {x, y} ⊆ t} by
    ext t
    simp only [mem_through, Finset.mem_insert, Finset.mem_filter, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    constructor
    · rintro ⟨a, b⟩
      by_cases e : t = B
      · exact .inl e
      · exact .inr ⟨a, b, h t a b e⟩
    · rintro (rfl | ⟨a, b, -⟩)
      · exact ⟨hB, hx⟩
      · exact ⟨a, b⟩]
  rw [Finset.card_insert_of_notMem]
  simp [Finset.insert_subset_iff, hy]

lemma mult_all {x y : V} (h : ∀ t ∈ T, x ∈ t → y ∈ t) : mult T x = common T {x, y} := by
  unfold mult common
  congr 1
  ext t
  simp only [mem_through, Finset.mem_filter, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b, h t a b⟩, fun ⟨a, b, _⟩ => ⟨a, b⟩⟩

lemma common_comm (x y : V) : common T {x, y} = common T {y, x} := by rw [Finset.pair_comm]

lemma Transfer.symm {x y : V} (h : Transfer G T F F' x y) : Transfer G T F' F y x :=
  ⟨h.adj.symm, ⟨h.mem.2, h.mem.1⟩, h.disjoint.symm, by
    rw [common_comm y x]; rcases h.kind with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact .inl ⟨b, a, c⟩
    · exact .inr ⟨b, a, c⟩⟩

section Two
variable (h : Sys G T) (hS : SingleFailure G T S F) (hS' : SingleFailure G T S' F')
include h hS hS'

/-- A vertex that is given up is joined to a new one. -/
lemma exists_partner {v : V} (hv : v ∈ S) (hv' : v ∉ S') : ∃ w ∈ S', w ∉ S ∧ G.Adj v w := by
  obtain ⟨w, hw, a⟩ := hS'.blocked h (hS.sub hv) hv'
  exact ⟨w, hw, fun k => hS.one.indep v hv w k a, a⟩

/-- Every base through `x` other than the newly missed one contains the only vertex that replaces `x`. -/
lemma partner_mem {x y : V} (hx : x ∈ S) (hx' : x ∉ S') (hu : ∀ w ∈ S', w ∉ S → G.Adj x w → w = y) {t : Finset V} (ht : t ∈ T)
    (hxt : x ∈ t) (hne : t ≠ F') : y ∈ t := by
  obtain ⟨z, hz, hzS⟩ := hS'.met ht hne
  have a : G.Adj x z := h.adj ht hxt hz (by rintro rfl; exact hx' hzS)
  rwa [← hu z hzS (fun k => hS.one.indep x hx z k a) a]

/-- The common normal of the exchanged pair would lie in both bases. -/
lemma disjoint_of {x y : V} (hy : y ∈ F) (hx : x ∈ F') (a : G.Adj x y) (hxS : x ∈ S) (hyS : y ∈ S') : Disjoint F F' := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨hF, m⟩ := hS.miss
  obtain ⟨hF', m'⟩ := hS'.miss
  have zx : z ≠ x := by rintro rfl; exact m _ hz hxS
  have zy : z ≠ y := by rintro rfl; exact m' _ hz' hyS
  obtain ⟨u, hu, hu'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {y, z}) (t := F) (by
    rw [(h.tri F hF).card_eq, Finset.card_pair (Ne.symm zy)]; norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu'
  have := h.unique (Ne.symm zy) (h.adj hF hy hu (Ne.symm hu'.1)) (h.adj hF hu hz hu'.2) (h.adj hF' hz' hx zx) a
  subst this
  exact m _ hu hxS

/-- **The exchange theorem.**  If the vertices that change form a matching, they form a perfect one, between `S \ S'` and `S' \ S`; every
exchanged pair is silent, except for one transfer if the missed base changes. -/
theorem exchange (hM : Matched G (symmDiff S S')) :
    (∀ v ∈ symmDiff S S', ∃! w, w ∈ symmDiff S S' ∧ G.Adj v w) ∧
    (F = F' → ∀ x ∈ S \ S', ∀ y ∈ S' \ S, G.Adj x y → Silent G T x y) ∧
    (F ≠ F' → ∃ x ∈ S \ S', ∃ y ∈ S' \ S, Transfer G T F F' x y ∧
      ∀ x' ∈ S \ S', ∀ y' ∈ S' \ S, G.Adj x' y' → (x' = x ∧ y' = y) ∨ Silent G T x' y') := by
  have uS : ∀ x ∈ S \ S', ∀ y ∈ S' \ S, G.Adj x y → ∀ w ∈ S', w ∉ S → G.Adj x w → w = y := fun x hx y hy a w hw hw' b =>
    hM x (.inl hx) w (.inr ⟨hw, hw'⟩) y (.inr hy) b a
  have uS' : ∀ x ∈ S \ S', ∀ y ∈ S' \ S, G.Adj x y → ∀ w ∈ S, w ∉ S' → G.Adj y w → w = x := fun x hx y hy a w hw hw' b =>
    hM y (.inr hy) w (.inl ⟨hw, hw'⟩) x (.inl hx) b a.symm
  obtain ⟨hF, m⟩ := hS.miss
  obtain ⟨hF', m'⟩ := hS'.miss
  -- a pair that touches neither outside base is silent
  have silent : ∀ x ∈ S \ S', ∀ y ∈ S' \ S, G.Adj x y → x ∉ F' → y ∉ F → Silent G T x y := by
    intro x hx y hy a hxF hyF
    have e1 := mult_all (T := T) (x := x) (y := y) fun t ht hxt =>
      partner_mem h hS hS' hx.1 hx.2 (uS x hx y hy a) ht hxt (by rintro rfl; exact hxF hxt)
    have e2 := mult_all (T := T) (x := y) (y := x) fun t ht hyt =>
      partner_mem h hS' hS hy.1 hy.2 (uS' x hx y hy a) ht hyt (by rintro rfl; exact hyF hyt)
    have := mult_pos (hS.sub hx.1)
    have := common_le h a.ne
    rw [common_comm y x] at e2
    exact ⟨a, by omega, by omega, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro v (hv | hv)
    · obtain ⟨w, h1, h2, h3⟩ := exists_partner h hS hS' hv.1 hv.2
      exact ⟨w, ⟨.inr ⟨h1, h2⟩, h3⟩, fun w' hw' => hM v (.inl hv) w' hw'.1 w (.inr ⟨h1, h2⟩) hw'.2 h3⟩
    · obtain ⟨w, h1, h2, h3⟩ := exists_partner h hS' hS hv.1 hv.2
      exact ⟨w, ⟨.inl ⟨h1, h2⟩, h3⟩, fun w' hw' => hM v (.inr hv) w' hw'.1 w (.inl ⟨h1, h2⟩) hw'.2 h3⟩
  · rintro rfl x hx y hy a
    exact silent x hx y hy a (fun k => m x k hx.1) fun k => m' y k hy.1
  · intro hne
    obtain ⟨y, hyF, hyS⟩ := hS'.met hF hne
    have hy : y ∈ S' \ S := ⟨hyS, m y hyF⟩
    obtain ⟨x, hx1, hx2, a'⟩ := exists_partner h hS' hS hy.1 hy.2
    have hx : x ∈ S \ S' := ⟨hx1, hx2⟩
    have a := a'.symm
    -- the partner lies in the other missed base
    have hxF : x ∈ F' := by
      by_contra hn
      obtain ⟨t, ht, k⟩ := h.uncol (insert y (S \ {x})) (by
        rintro u (rfl | hu) v (rfl | hv)
        · exact G.irrefl
        · intro k
          by_cases c : v ∈ S'
          · exact hS'.one.indep u hyS v c k
          · exact hv.2 (uS' x hx u hy a v hv.1 c k)
        · intro k
          by_cases c : u ∈ S'
          · exact hS'.one.indep u c v hyS k
          · exact hu.2 (uS' x hx v hy a u hu.1 c k.symm)
        · exact hS.one.indep u hu.1 v hv.1)
      by_cases c : t = F
      · subst c; exact k y hyF (Set.mem_insert _ _)
      obtain ⟨z, hz, hzS⟩ := hS.met ht c
      by_cases zx : z = x
      · subst zx
        exact k y (partner_mem h hS hS' hx.1 hx.2 (uS z hx y hy a) ht hz (by rintro rfl; exact hn hz)) (Set.mem_insert _ _)
      · exact k z hz (Set.mem_insert_of_mem _ ⟨hzS, zx⟩)
    have e1 := mult_of (T := T) hF' hxF (fun k => m' _ k hyS) fun t ht hxt c => partner_mem h hS hS' hx.1 hx.2 (uS x hx y hy a) ht hxt c
    have e2 := mult_of (T := T) hF hyF (fun k => m _ k hx1) fun t ht hyt c => partner_mem h hS' hS hy.1 hy.2 (uS' x hx y hy a) ht hyt c
    rw [common_comm y x] at e2
    have := common_le h a.ne
    refine ⟨x, hx, y, hy, ⟨a, ⟨hyF, hxF⟩, disjoint_of h hS hS' hyF hxF a hx1 hyS, by omega⟩, fun x' hx' y' hy' a'' => ?_⟩
    by_cases c : x' = x
    · subst c; exact .inl ⟨rfl, uS x' hx' y hy a y' hy'.1 hy'.2 a''⟩
    refine .inr (silent x' hx' y' hy' a'' (fun k => hS.one.indep x' hx'.1 x hx1 (h.adj hF' k hxF c)) fun k => ?_)
    have : y' = y := by
      by_contra d
      exact hS'.one.indep y' hy'.1 y hyS (h.adj hF k hyF d)
    subst this
    exact c (uS' x hx y' hy a x' hx'.1 hx'.2 a''.symm)

end Two

/-- **At most two missed bases** among single failures that differ inside one matched set. -/
theorem two_missed (h : Sys G T) {K : Set V} (hM : Matched G K) {S₁ S₂ S₃ : Set V} {F₁ F₂ F₃ : Finset V} (h1 : SingleFailure G T S₁ F₁)
    (h2 : SingleFailure G T S₂ F₂) (h3 : SingleFailure G T S₃ F₃) (k2 : symmDiff S₁ S₂ ⊆ K) (k3 : symmDiff S₁ S₃ ⊆ K) :
    F₁ = F₂ ∨ F₁ = F₃ ∨ F₂ = F₃ := by
  by_contra hn
  push Not at hn
  obtain ⟨n12, n13, n23⟩ := hn
  have mono : ∀ {A : Set V}, A ⊆ K → Matched G A := fun hA v hv y hy y' hy' => hM v (hA hv) y (hA hy) y' (hA hy')
  obtain ⟨x, hx, y, hy, t, -⟩ := (exchange h h1 h2 (mono k2)).2.2 n12
  obtain ⟨x', hx', y', hy', t', -⟩ := (exchange h h1 h3 (mono k3)).2.2 n13
  obtain ⟨f1, -⟩ := h1.miss
  have e : y' = y := by
    by_contra c
    have a := h.adj f1 t.mem.1 t'.mem.1 (Ne.symm c)
    exact hy'.2 (hM y (k2 (.inr hy)) x (k2 (.inl hx)) y' (k3 (.inr hy')) t.adj.symm a ▸ hx.1)
  subst e
  have e : x' = x := hM y' (k2 (.inr hy)) x' (k3 (.inl hx')) x (k2 (.inl hx)) t'.adj.symm t.adj.symm
  subst e
  -- `x'` lies in both `F₂` and `F₃`; each contains `y'` or is the other
  have := partner_mem h h1 h2 hx.1 hx.2 (fun w hw hw' b => hM x' (k2 (.inl hx)) w (k2 (.inr ⟨hw, hw'⟩)) y' (k2 (.inr hy)) b t.adj) h3.miss.1
    t'.mem.2 (Ne.symm n23)
  exact h3.miss.2 y' this hy'.1

end TouchingIslands
