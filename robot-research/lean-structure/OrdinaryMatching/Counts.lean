import ThreeWings.Numbers
import OrdinaryMatching.Frame

/-!
# What the generator of forms uses: `h`, `f`, `5 - h - f` (066g, section 1)

READ THIS.  For any `Frame` with 29 rays: `ordinary_seven`: seven rays in two bases; `ordinary_split`: `2 + h + f + (ordinary interiors) = 7`; for any `Frame`: `mates_sides`: the ordinary mates of `x` are as
many as the sides at its plane with a mate of `x`, so `h > 0` there exactly if `x` has an ordinary mate; `paired_once`: a paired plane ray is on at most one side; `none_repeated`: `f = 0` if both ends have an ordinary mate (066g).
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold hiding sides triples
open CommonMate
open TwoHighStars (sharedMates needB Geo sides triples untouched Groups axial base_private)

namespace OrdinaryMatching

open Place

variable {V : Type} [Fintype V] {G : SimpleGraph V} {place : V → Place} {l : Fin 3 → V → ℝ} {x y : V}

/-- Seven rays are in two bases: `36 = 29 + 7`. -/
theorem ordinary_seven (flat : ∀ v, 1 ≤ mul G v ∧ mul G v ≤ 2) (hc : (bases G).card = 12) (hn : Fintype.card V = 29) : (Finset.univ.filter fun v => mul G v = 2).card = 7 := by
  have h := ThreeWings.sum_mul G
  have e : ∀ v, mul G v = 1 + if mul G v = 2 then 1 else 0 := fun v => by have := flat v; split_ifs <;> omega
  rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_add_distrib, ← Finset.card_filter, hc] at h
  simp only [Finset.sum_const, Finset.card_univ, hn, smul_eq_mul] at h
  omega

/-- The other base of a ray in two bases. -/
theorem other_base {v : V} (h : mul G v = 2) (t : Finset V) : ∃ t' ∈ bases G, v ∈ t' ∧ t' ≠ t := by
  obtain ⟨t', h1, h2⟩ := Finset.exists_mem_ne (s := (bases G).filter fun t => v ∈ t) (by have : ((bases G).filter fun t => v ∈ t).card = 2 := h; omega) t
  exact ⟨t', (Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h1).2, h2⟩

theorem two_of {v : V} {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) (st : s ≠ t) (vs : v ∈ s) (vt : v ∈ t) : 2 ≤ mul G v := by
  rw [← Finset.card_pair st]
  refine Finset.card_le_card ?_
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter]; exact ⟨⟨hs, vs⟩, ht, vt⟩

theorem third_base {v : V} (h : mul G v ≤ 2) {r s t : Finset V} (hr : r ∈ bases G) (hs : s ∈ bases G) (ht : t ∈ bases G) (vr : v ∈ r) (vs : v ∈ s) (vt : v ∈ t) (rs : r ≠ s) (rt : r ≠ t) : s = t := by
  by_contra st
  have : ({r, s, t} : Finset (Finset V)).card ≤ mul G v := Finset.card_le_card (by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter]; exact ⟨⟨hr, vr⟩, ⟨hs, vs⟩, ht, vt⟩)
  rw [Finset.card_eq_three.2 ⟨r, s, t, rs, rt, st, rfl⟩] at this
  omega

/-- The common base of an axis and a plane ray, and the axis is not on the other bases of that ray. -/
theorem Frame.link (F : Frame G place l x y) {v : V} (h : Paired G x y v) : ∃ t ∈ bases G, v ∈ t ∧ (∃ w ∈ t, ∃ j, place w = axis j) ∧
    ∀ t' ∈ bases G, v ∈ t' → t' ≠ t → (∀ j, place v ≠ axis j) → ∀ w ∈ t', ∀ j, place w ≠ axis j := by
  have key : ∀ {a b : V}, (∀ w j, place w = axis j → w = a ∨ w = b) → (∀ v, G.Adj a v → G.Adj b v → False) → (∃ j, place a = axis j) → (∃ j, place b = axis j) → Together G a v →
      ∃ t ∈ bases G, v ∈ t ∧ (∃ w ∈ t, ∃ j, place w = axis j) ∧ ∀ t' ∈ bases G, v ∈ t' → t' ≠ t → (∀ j, place v ≠ axis j) → ∀ w ∈ t', ∀ j, place w ≠ axis j := by
    rintro a b on nc ⟨ja, pa⟩ ⟨jb, pb⟩ ⟨t, ht, a_t, vt⟩
    refine ⟨t, ht, vt, ⟨a, a_t, ja, pa⟩, fun t' ht' vt' ne hv w hw j pw => ?_⟩
    have av : a ≠ v := by rintro rfl; exact hv ja pa
    rcases on w j pw with rfl | rfl
    · exact ne (base_eq F.geo.sq ht' ht av hw vt' a_t vt)
    · have bv : w ≠ v := by rintro rfl; exact hv j pw
      exact nc v (mem_adj ht a_t vt av) (mem_adj ht' hw vt' bv)
  rcases h with h | h
  · exact key (fun w j pw => F.on_axis pw) F.no_common ⟨0, F.first⟩ ⟨1, F.second⟩ h
  · exact key (fun w j pw => (F.on_axis pw).symm) (fun v a b => F.no_common v b a) ⟨1, F.second⟩ ⟨0, F.first⟩ h

/-- **A paired plane ray is on at most one side.** -/
theorem Frame.paired_once (F : Frame G place l x y) {v : V} (h : Paired G x y v) {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) (os : ∀ w ∈ s, ∀ j, place w ≠ axis j)
    (ot : ∀ w ∈ t, ∀ j, place w ≠ axis j) (vs : v ∈ s) (vt : v ∈ t) : s = t := by
  obtain ⟨r, hr, vr, ⟨w, hw, j, pw⟩, -⟩ := F.link h
  exact third_base (F.flat v).2 hr hs ht vr vs vt (by rintro rfl; exact os w hw j pw) (by rintro rfl; exact ot w hw j pw)

/-- **`h` counts the paired plane rays in two bases.** -/
theorem Frame.paired_card (F : Frame G place l x y) :
    (pairedSides G place x y).card = (Finset.univ.filter fun v => mul G v = 2 ∧ (∃ i s, place v = plane i s) ∧ Paired G x y v).card := by
  symm
  have ch : ∀ v, ∃ t, mul G v = 2 ∧ (∃ i s, place v = plane i s) ∧ Paired G x y v → t ∈ bases G ∧ (∀ w ∈ t, ∀ j, place w ≠ axis j) ∧ v ∈ t := fun v => by
    by_cases h : mul G v = 2 ∧ (∃ i s, place v = plane i s) ∧ Paired G x y v
    swap
    · exact ⟨∅, fun k => absurd k h⟩
    obtain ⟨m2, ⟨i, s, pv⟩, p⟩ := h
    obtain ⟨t, ht, vt, -, h2⟩ := F.link p
    obtain ⟨t', ht', vt', ne⟩ := other_base m2 t
    exact ⟨t', fun _ => ⟨ht', h2 t' ht' vt' ne fun j => by rw [pv]; exact Place.noConfusion, vt'⟩⟩
  choose f hf using ch
  refine Finset.card_bij (fun v _ => f v) (fun v hv => ?_) (fun v hv w hw e => ?_) fun t ht => ?_
  · have h := (Finset.mem_filter.1 hv).2
    obtain ⟨a, b, c⟩ := hf v h
    exact Finset.mem_filter.2 ⟨a, b, v, c, h.2⟩
  · have h := (Finset.mem_filter.1 hv).2; have h' := (Finset.mem_filter.1 hw).2
    obtain ⟨a, b, c⟩ := hf v h; obtain ⟨-, -, c'⟩ := hf w h'
    have e : f v = f w := e
    rw [← e] at c'
    obtain ⟨i, s, pv⟩ := h.2.1; obtain ⟨j, r, pw⟩ := h'.2.1
    exact one_plane F.geo a b c c' pv pw
  · obtain ⟨tb, off, v, vt, pv, p⟩ := Finset.mem_filter.1 ht
    obtain ⟨r, hr, vr, ⟨w, hw, j, pw⟩, -⟩ := F.link p
    have m2 : mul G v = 2 := le_antisymm (F.flat v).2 (two_of tb hr (by rintro rfl; exact off w hw j pw) vt vr)
    have h : mul G v = 2 ∧ (∃ i s, place v = plane i s) ∧ Paired G x y v := ⟨m2, pv, p⟩
    obtain ⟨a, b, c⟩ := hf v h
    exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, F.paired_once p a tb b off c vt⟩

/-- **`5 - h - f` ordinary interior rays.** -/
theorem Frame.ordinary_split (F : Frame G place l x y) (hn : Fintype.card V = 29) : (pairedSides G place x y).card + (repeatedFree G place x y).card + (ordinaryInner G place).card = 5 := by
  have h7 := ordinary_seven F.flat F.twelve hn
  have e2 : (Finset.univ.filter fun v => mul G v = 2 ∧ ∃ j, place v = axis j).card = 2 := by
    rw [show (Finset.univ.filter fun v => mul G v = 2 ∧ ∃ j, place v = axis j) = {x, y} from ?_, Finset.card_pair F.adj.ne]
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨_, j, hj⟩ => F.on_axis hj, by rintro (rfl | rfl); exacts [⟨F.two.1, 0, F.first⟩, ⟨F.two.2, 1, F.second⟩]⟩
  rw [F.paired_card]
  unfold repeatedFree ordinaryInner
  have : (Finset.univ.filter fun v => mul G v = 2).card = (Finset.univ.filter fun v => mul G v = 2 ∧ ∃ j, place v = axis j).card +
      (Finset.univ.filter fun v => mul G v = 2 ∧ (∃ i s, place v = plane i s) ∧ Paired G x y v).card +
      (Finset.univ.filter fun v => mul G v = 2 ∧ (∃ i s, place v = plane i s) ∧ ¬Paired G x y v).card + (Finset.univ.filter fun v => mul G v = 2 ∧ ∃ q, place v = inner q).card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases m : mul G v = 2
    · rcases h : place v with j | ⟨i, s⟩ | q <;> by_cases p : Paired G x y v <;> simp [m, p]
    · simp [m]
  omega

/-- **The ordinary mates of an axis `a` (`x` or `y`) are as many as the sides at its plane with a mate of `a`.** -/
theorem Frame.mates_sides (F : Frame G place l x y) {a : V} {i : Fin 3} (pa : place a = axis i) : sharedMates G a = ((sides G place i).filter fun t => ∃ v ∈ t, Together G a v).card := by
  have ax : a = x ∨ a = y := F.on_axis pa
  have pl : ∀ {v}, G.Adj a v → Together G a v → ∃ s, place v = plane i s := fun {v} h T => by
    rcases (F.geo.axis_adj i a pa v).1 h with ⟨j, -, hj⟩ | k
    · obtain ⟨t, ht, h1, h2⟩ := T
      exfalso
      rcases ax with rfl | rfl <;> rcases F.on_axis hj with rfl | rfl
      exacts [h.ne rfl, F.apart ht h1 h2, F.apart ht h2 h1, h.ne rfl]
    · exact k
  have ch : ∀ v, ∃ t, G.Adj a v ∧ Together G a v ∧ 2 ≤ mul G v → t ∈ sides G place i ∧ v ∈ t := fun v => by
    by_cases h : G.Adj a v ∧ Together G a v ∧ 2 ≤ mul G v
    swap
    · exact ⟨∅, fun k => absurd k h⟩
    obtain ⟨s, pv⟩ := pl h.1 h.2.1
    have p : Paired G x y v := by rcases ax with rfl | rfl; exacts [Or.inl h.2.1, Or.inr h.2.1]
    obtain ⟨t, ht, vt, -, h2⟩ := F.link p
    obtain ⟨t', ht', vt', ne⟩ := other_base (le_antisymm (F.flat v).2 h.2.2) t
    exact ⟨t', fun _ => ⟨Finset.mem_filter.2 ⟨ht', h2 t' ht' vt' ne fun j => by rw [pv]; exact Place.noConfusion, v, vt', s, pv⟩, vt'⟩⟩
  choose f hf using ch
  refine Finset.card_bij (fun v _ => f v) (fun v hv => ?_) (fun v hv w hw e => ?_) fun t ht => ?_
  · have h := (Finset.mem_filter.1 hv).2
    exact Finset.mem_filter.2 ⟨(hf v h).1, v, (hf v h).2, h.2.1⟩
  · have h := (Finset.mem_filter.1 hv).2; have h' := (Finset.mem_filter.1 hw).2
    obtain ⟨a1, c⟩ := hf v h; have c' := (hf w h').2
    have e : f v = f w := e
    rw [← e] at c'
    obtain ⟨tb, off, -⟩ := Finset.mem_filter.1 a1
    obtain ⟨s, pv⟩ := pl h.1 h.2.1; obtain ⟨r, pw⟩ := pl h'.1 h'.2.1
    exact one_plane F.geo tb off c c' pv pw
  · obtain ⟨hs, v, vt, T⟩ := Finset.mem_filter.1 ht
    obtain ⟨tb, off, -⟩ := Finset.mem_filter.1 hs
    obtain ⟨r, hr, a_r, vr⟩ := T
    have av : a ≠ v := by rintro rfl; exact off a vt i pa
    have h : G.Adj a v ∧ Together G a v ∧ 2 ≤ mul G v := ⟨mem_adj hr a_r vr av, ⟨r, hr, a_r, vr⟩, two_of tb hr (by rintro rfl; exact off a a_r i pa) vt vr⟩
    obtain ⟨a1, c⟩ := hf v h
    obtain ⟨tb', off', -⟩ := Finset.mem_filter.1 a1
    have p : Paired G x y v := by rcases ax with rfl | rfl; exacts [Or.inl h.2.1, Or.inr h.2.1]
    exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, F.paired_once p tb' tb off' off c vt⟩

/-- **Two sides at the same plane have no common interior ray.** -/
theorem Frame.sides_apart (F : Frame G place l x y) (h2 : (sides G place 2).card ≤ 1) {i : Fin 3} {s t : Finset V} (hs : s ∈ sides G place i) (ht : t ∈ sides G place i) (st : s ≠ t) {v : V} (vs : v ∈ s)
    (vt : v ∈ t) {q : Fin 4} (pv : place v = inner q) : False := by
  by_cases i2 : i = 2
  · subst i2; exact st (Finset.card_le_one.1 h2 _ hs _ ht)
  obtain ⟨c, pc, -⟩ := F.axis_ray i2
  obtain ⟨sb, -, n, hn, r, pn⟩ := Finset.mem_filter.1 hs
  obtain ⟨tb, -, m, hm, r', pm⟩ := Finset.mem_filter.1 ht
  have nv : n ≠ v := by rintro rfl; rw [pn] at pv; cases pv
  have mv : m ≠ v := by rintro rfl; rw [pm] at pv; cases pv
  have nm : n ≠ m := by rintro rfl; exact st (base_eq F.geo.sq sb tb nv hn vs hm vt)
  exact F.geo.square c n v m (by rintro rfl; rw [pc] at pv; cases pv) nm ((F.geo.axis_plane pc pn).2 rfl) (mem_adj sb hn vs nv) (mem_adj tb hm vt mv).symm ((F.geo.axis_plane pc pm).2 rfl).symm

/-- The two sides of a repeated free normal. -/
theorem Frame.free_sides (F : Frame G place l x y) {n : V} {i : Fin 3} {s : Bool} (pn : place n = plane i s) (h2 : mul G n = 2) (free : ¬Paired G x y n) :
    ∃ t ∈ sides G place i, ∃ t' ∈ sides G place i, t ≠ t' ∧ n ∈ t ∧ n ∈ t' := by
  obtain ⟨t, ht, nt, -⟩ := other_base h2 ∅
  obtain ⟨t', ht', nt', ne⟩ := other_base h2 t
  have side : ∀ {r}, r ∈ bases G → n ∈ r → r ∈ sides G place i := fun {r} hr nr => Finset.mem_filter.2 ⟨hr, F.off (fun k => free (Or.inl ⟨r, hr, k, nr⟩)) fun k => free (Or.inr ⟨r, hr, k, nr⟩), n, nr, s, pn⟩
  exact ⟨t, side ht nt, t', side ht' nt', ne.symm, nt, nt'⟩

/-- **066g: `f = 0`** if both ends have an ordinary mate: every free plane ray is private. -/
theorem Frame.none_repeated (F : Frame G place l x y) (s2 : ∀ i, (sides G place i).card ≤ 2) (h2 : (sides G place 2).card ≤ 1) (hx : 1 ≤ sharedMates G x) (hy : 1 ≤ sharedMates G y) :
    repeatedFree G place x y = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.2 fun n hn => ?_
  obtain ⟨-, m2, ⟨i, s, pn⟩, free⟩ := Finset.mem_filter.1 hn
  obtain ⟨t, ht, t', ht', tt, nt, nt'⟩ := F.free_sides pn m2 free
  have key : ∀ {a : V}, place a = axis i → (∀ {v}, Together G a v → Paired G x y v) → 1 ≤ sharedMates G a → False := fun {a} pa pr h => by
    rw [F.mates_sides pa] at h
    obtain ⟨r, hr⟩ := Finset.card_pos.1 h
    obtain ⟨hr, v, vr, T⟩ := Finset.mem_filter.1 hr
    obtain ⟨rb, off, w, wr, s', pw⟩ := Finset.mem_filter.1 hr
    -- the mate `v` is the plane ray of `r`
    have av : a ≠ v := by rintro rfl; exact off a vr i pa
    have pv : ∃ s, place v = plane i s := by
      obtain ⟨b, hb, ab, vb⟩ := T
      rcases (F.geo.axis_adj i a pa v).1 (mem_adj hb ab vb av) with ⟨j, -, hj⟩ | k
      exacts [absurd hj (off v vr j), k]
    have ne : ∀ {b}, n ∈ b → b ≠ r := fun {b} nb e => by
      subst e
      obtain ⟨s1, pv⟩ := pv
      exact free (one_plane F.geo rb off nb vr pn pv ▸ pr T)
    have : ({t, t', r} : Finset (Finset V)).card ≤ (sides G place i).card := Finset.card_le_card (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨ht, ht', hr⟩)
    rw [Finset.card_eq_three.2 ⟨t, t', r, tt, ne nt, ne nt', rfl⟩] at this
    have := s2 i; omega
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact key F.first Or.inl hx
  · exact key F.second Or.inr hy
  · exact tt (Finset.card_le_one.1 h2 _ ht _ ht')

end OrdinaryMatching
