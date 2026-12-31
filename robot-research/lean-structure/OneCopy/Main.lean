import OneCopy.Generated
import OneCopy.Position
import YuOh.Statement

/-! # At most one copy of the thirteen rays through 31 (049zze, 049zzf) -/

open TriangleRules BowTies BalancedCuts
open scoped Classical InnerProductSpace

namespace OneCopy

variable {U V : E ≃ₗᵢ[ℝ] E} {X W Q : Finset Ray}

/-! ### The budget (049zze, section 3) -/

/-- The common normals `S` that belong to `X`: the set `J`. -/
noncomputable def commons (U V : E ≃ₗᵢ[ℝ] E) (X : Finset Ray) : Finset Ray := X.filter (Common U V)

/-- `W`: both copies with `J`. -/
noncomputable def whole_ (U V : E ≃ₗᵢ[ℝ] E) (X : Finset Ray) : Finset Ray := copy U ∪ copy V ∪ commons U V X

theorem whole_sub (h : Setting U V X) : whole_ U V X ⊆ X := Finset.union_subset (Finset.union_subset h.left h.right) (Finset.filter_subset _ _)

theorem loose_sub : loose U V W ⊆ W ∪ (copy U ∪ copy V) := fun p hp => by
  rcases Finset.mem_union.1 (Finset.mem_filter.1 hp).1 with h | h
  exacts [Finset.mem_union_right _ (Finset.mem_union_left _ (body_copy h)), Finset.mem_union_right _ (Finset.mem_union_right _ (body_copy h))]

theorem loose_whole : loose U V (whole_ U V X) ⊆ whole_ U V X := fun p hp => by
  rcases Finset.mem_union.1 (loose_sub hp) with h | h
  exacts [h, Finset.mem_union_left _ h]

/-- **A ray of `X` outside `W` meets at most one of the bodies that are loose in `W`.** -/
theorem touch_one {r p q : Ray} (hr : r ∈ X) (hn : r ∉ whole_ U V X) (hp : p ∈ loose U V (whole_ U V X)) (hq : q ∈ loose U V (whole_ U V X)) (h1 : Orth rep p r) (h2 : Orth rep q r) : p = q := by
  by_contra pq
  have up : ∀ {p}, p ∈ loose U V (whole_ U V X) → p ∈ loose U V (copy U ∪ copy V) := fun hp => by
    obtain ⟨m, n⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨m, fun ⟨a, ha, b, hb, B⟩ => n ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_left _ hb, B⟩⟩
  exact hn (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hr, fun k => hn (Finset.mem_union_left _ k), p, up hp, q, up hq, pq, orth_symm h1, orth_symm h2⟩))

/-- A covering base of a loose body, first a ray outside `W`. -/
theorem outside_base (h : Setting U V X) {p : Ray} (hp : p ∈ loose U V (whole_ U V X)) : ∃ a ∈ X, a ∉ whole_ U V X ∧ ∃ b ∈ X, Base rep p a b := by
  obtain ⟨m, n⟩ := Finset.mem_filter.1 hp
  obtain ⟨a, ha, b, hb, B⟩ : Covered rep X p := (Finset.mem_union.1 m).elim (h.coveredLeft p) (h.coveredRight p)
  by_cases k : a ∈ whole_ U V X
  · exact ⟨b, hb, fun k' => n ⟨a, k, b, k', B⟩, a, ha, B.swap⟩
  · exact ⟨a, ha, k, b, hb, B⟩

/-- **The budget is not negative.** -/
theorem budget (h : Setting U V X) : (whole_ U V X).card + (loose U V (whole_ U V X)).card ≤ X.card := by
  have hb := fun p (hp : p ∈ loose U V (whole_ U V X)) => outside_base h hp
  choose! a h1 h2 b h3 B using hb
  have := Finset.card_le_card_of_injOn (s := loose U V (whole_ U V X)) (t := X \ whole_ U V X) a (fun p hp => Finset.mem_sdiff.2 ⟨h1 p hp, h2 p hp⟩)
    fun p hp q hq e => touch_one (h1 p hp) (h2 p hp) hp hq (B p hp).1 (e ▸ (B q hq).1)
  have := Finset.card_sdiff_add_card_eq_card (whole_sub h)
  omega

/-- **Without a spare position** every further ray is the common normal of a loose body and a ray of `W`. -/
theorem no_spare (h : Setting U V X) (e : (whole_ U V X).card + (loose U V (whole_ U V X)).card = X.card) :
    ∀ r ∈ X, r ∈ whole_ U V X ∨ ∃ p ∈ loose U V (whole_ U V X), ∃ w ∈ whole_ U V X, Base rep r p w := by
  have hb := fun p (hp : p ∈ loose U V (whole_ U V X)) => outside_base h hp
  choose! a h1 h2 b h3 B using hb
  have inj : Set.InjOn a (loose U V (whole_ U V X)) := fun p hp q hq e => touch_one (h1 p hp) (h2 p hp) hp hq (B p hp).1 (e ▸ (B q hq).1)
  have im : (loose U V (whole_ U V X)).image a = X \ whole_ U V X := by
    refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr; exact Finset.mem_sdiff.2 ⟨h1 p hp, h2 p hp⟩
    · have := Finset.card_sdiff_add_card_eq_card (whole_sub h)
      rw [Finset.card_image_of_injOn inj]; omega
  have ex : ∀ r ∈ X, r ∉ whole_ U V X → ∃ p ∈ loose U V (whole_ U V X), a p = r := fun r hr hn => by
    have : r ∈ X \ whole_ U V X := Finset.mem_sdiff.2 ⟨hr, hn⟩
    rw [← im] at this
    exact Finset.mem_image.1 this
  intro r hr
  by_cases k : r ∈ whole_ U V X
  · exact Or.inl k
  obtain ⟨p, hp, rfl⟩ := ex r hr k
  refine Or.inr ⟨p, hp, b p, ?_, (B p hp).rot⟩
  by_contra n
  obtain ⟨q, hq, e'⟩ := ex (b p) (h3 p hp) n
  have : q = p := touch_one (h3 p hp) n hq hp (e' ▸ (B q hq).1) (B p hp).2.1
  exact perp_ne (B p hp).2.2 (this ▸ e')

/-- **The units** (049zze, section 4; 049zzf, section 1): outside a closed set that contains `W`, the family `X` has at most `|X| - |W| - |F'|` units. -/
theorem units (h : Setting U V X) (hQ : Closed Q) (hW : whole_ U V X ⊆ Q) :
    Units (loose U V (whole_ U V X)) (X \ Q) (X.card - (whole_ U V X).card - (loose U V (whole_ U V X)).card) := by
  let F := loose U V (whole_ U V X)
  let P := F.filter fun p => ∃ a b, Base rep p a b ∧ a ∈ X \ Q ∧ b ∈ X \ Q
  have hb := fun p (hp : p ∈ F) => outside_base h hp
  choose! r h1 h2 r' h3 B using hb
  have hp := fun p (hp : p ∈ P) => (Finset.mem_filter.1 hp).2
  choose! a b Bp ha hb using hp
  have nW : ∀ {v}, v ∈ X \ Q → v ∈ X ∧ v ∉ whole_ U V X := fun hv => ⟨(Finset.mem_sdiff.1 hv).1, fun k => (Finset.mem_sdiff.1 hv).2 (hW k)⟩
  have PF : ∀ {p}, p ∈ P → p ∈ F := fun hp => (Finset.mem_filter.1 hp).1
  have c1 := Finset.card_le_card_of_injOn (s := F \ P) (t := (X ∩ Q) \ whole_ U V X) r (fun p hp => by
      obtain ⟨hF, hn⟩ := Finset.mem_sdiff.1 hp
      refine Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨h1 p hF, ?_⟩, h2 p hF⟩
      by_contra k
      have hp' : p ∈ Q := hW (loose_whole hF)
      refine hn (Finset.mem_filter.2 ⟨hF, r p, r' p, B p hF, Finset.mem_sdiff.2 ⟨h1 p hF, k⟩, Finset.mem_sdiff.2 ⟨h3 p hF, fun k' => k ?_⟩⟩)
      exact hQ (r p) p hp' (r' p) k' (B p hF).rot)
    fun p hp q hq e => touch_one (h1 p (Finset.mem_sdiff.1 hp).1) (h2 p (Finset.mem_sdiff.1 hp).1) (Finset.mem_sdiff.1 hp).1 (Finset.mem_sdiff.1 hq).1 (B p (Finset.mem_sdiff.1 hp).1).1 (e ▸ (B q (Finset.mem_sdiff.1 hq).1).1)
  have c2 : (F \ P).card + P.card = F.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have c3 := Finset.card_sdiff_add_card_eq_card (Finset.subset_inter (whole_sub h) hW)
  have c4 := Finset.card_sdiff_add_card_inter X Q
  have c5 := budget h
  refine ⟨P, Finset.filter_subset _ _, a, b, fun p hp => ⟨Bp p hp, ha p hp, hb p hp⟩, fun p hp q hq pq => ?_, ?_⟩
  · have one : ∀ {v}, v ∈ X \ Q → Orth rep p v → Orth rep q v → False := fun hv o1 o2 => pq (touch_one (nW hv).1 (nW hv).2 (PF hp) (PF hq) o1 o2)
    exact ⟨fun e => one (ha p hp) (Bp p hp).1 (e ▸ (Bp q hq).1), fun e => one (ha p hp) (Bp p hp).1 (e ▸ (Bp q hq).2.1), fun e => one (hb p hp) (Bp p hp).2.1 (e ▸ (Bp q hq).2.1)⟩
  · show _ ≤ X.card - (whole_ U V X).card - F.card + P.card
    have c5 : (whole_ U V X).card + F.card ≤ X.card := c5
    have c1 : (F \ P).card ≤ ((X ∩ Q) \ whole_ U V X).card := c1
    generalize P.card = p at *
    generalize F.card = f at *
    omega

/-! ### The position (049zze) -/

theorem colour_down {Y : Finset Ray} (h : Colourable Y) (s : X ⊆ Y) : Colourable X := h.elim fun c hc => ⟨_, restrict s hc⟩

theorem colour_outside (h : Colourable (Q ∪ (X \ Q))) : Colourable X := colour_down h fun v hv => by
  by_cases k : v ∈ Q
  exacts [Finset.mem_union_left _ k, Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hv, k⟩)]

theorem card_whole {g : E ≃ₗᵢ[ℝ] E} (p : Position U V g) : (whole_ U V X).card = 23 + (commons U V X).card ∧ (loose U V (whole_ U V X)).card = 4 := by
  constructor
  · rw [whole_, Finset.card_union_of_disjoint, card_union p]
    exact Finset.disjoint_right.2 fun r hr => (Finset.mem_filter.1 hr).2.1
  · rw [whole_, loose_eq (J := commons U V X) p fun r hr => (common_iff p).1 (Finset.mem_filter.1 hr).2, card_FL]

/-- **049zze**: two different copies with covered bodies in a family without a colouring are in the position `Y`, `R Y`, and `|X| ≥ 30 + |X ∩ S|`. -/
theorem one_position (hP : Positions) (h : Setting U V X) (hc : ¬Colourable X) (hne : copy U ≠ copy V) : Final U V ∧ 30 + (commons U V X).card ≤ X.card := by
  have b := budget h
  have hX := h.card
  obtain ⟨k, hk⟩ : ∃ k, (whole_ U V X).card + (loose U V (whole_ U V X)).card + k = 31 := ⟨31 - ((whole_ U V X).card + (loose U V (whole_ U V X)).card), by omega⟩
  obtain ⟨p0, p1, p3⟩ := hP U V hne (descriptions h) (commons U V X) (fun r hr => (Finset.mem_filter.1 hr).2) _ k rfl hk
  by_cases k0 : k = 0
  · exact absurd (p0 k0 X (no_spare h (by omega))) hc
  obtain ⟨Q, cQ, colQ, t1, t2⟩ := p1 (by omega)
  have hU := units h cQ.closed cQ.sub
  have hF : loose U V (whole_ U V X) ⊆ Q := loose_whole.trans cQ.sub
  have big : 3 ≤ X.card - (whole_ U V X).card - (loose U V (whole_ U V X)).card := by
    by_contra lt
    refine hc (colour_outside (Q := Q) ?_)
    by_cases k1 : k = 1
    · exact spare cQ.closed hF Finset.disjoint_sdiff (hU.mono (k' := 1) (by omega)) colQ (fun _ => t1 k1) (fun e => by omega) (by omega)
    · exact spare cQ.closed hF Finset.disjoint_sdiff (hU.mono (k' := 2) (by omega)) colQ (fun e => by omega) (fun _ => t2 (by omega)) le_rfl
  have fin := p3 (by omega)
  obtain ⟨g, hg⟩ := fin.position
  have := card_whole (X := X) hg
  exact ⟨fin, by omega⟩

/-- **The final position**: `|A ∩ B| = 3`, 23 rays, four loose bodies whatever common normals are added, four common normals. -/
theorem final_numbers (h : Final U V) : (copy U ∩ copy V).card = 3 ∧ (copy U ∪ copy V).card = 23 ∧ (∀ J : Finset Ray, (∀ r ∈ J, Common U V r) → (loose U V (copy U ∪ copy V ∪ J)).card = 4) ∧
    ∃ S : Finset Ray, S.card = 4 ∧ ∀ r, r ∈ S ↔ Common U V r := by
  obtain ⟨g, hg⟩ := h.position
  exact ⟨card_inter hg, card_union hg, fun J hJ => by rw [loose_eq hg fun r hr => (common_iff hg).1 (hJ r hr), card_FL], rays g SL, card_SL, fun r => (common_iff hg).symm⟩

/-- 049zze: two disjoint copies are impossible. -/
theorem not_disjoint (hP : Positions) (h : Setting U V X) (hc : ¬Colourable X) : ¬Disjoint (copy U) (copy V) := by
  intro d
  have ne : copy U ≠ copy V := fun e => by
    have h1 := card_copy (U := U)
    rw [← e, disjoint_self] at d
    rw [d] at h1
    simp at h1
  have := (final_numbers (one_position hP h hc ne).1).1
  rw [Finset.disjoint_iff_inter_eq_empty.1 d] at this
  simp at this

/-! ### At most one copy (049zzf) -/

/-- **Theorem of 049zzf**: at most 31 rays without a KS colouring contain at most one copy of the thirteen rays with its four bodies covered. -/
theorem one_copy (hI : Inputs) (h : Setting U V X) (hc : ¬Colourable X) : copy U = copy V := by
  by_contra hne
  obtain ⟨fin, h30⟩ := one_position hI.positions h hc hne
  have hX := h.card
  obtain ⟨g, hg⟩ := fin.position
  obtain ⟨cW, cF⟩ := card_whole (X := X) hg
  obtain ⟨Q, cQ, T, C⟩ := hI.dense U V fin (commons U V X) (fun r hr => (Finset.mem_filter.1 hr).2) (by omega) _ rfl
  have hU := (units h cQ.closed cQ.sub).mono (k' := 4 - (commons U V X).card) (by omega)
  exact hc (colour_outside (dense cQ.closed (loose_whole.trans cQ.sub) T (by omega) C Finset.disjoint_sdiff hU))

/-! ### For a family of vectors -/

variable {ι : Type} {x : ι → E}

/-- The line of a member of the family. -/
noncomputable def line (hx : IsRays x) (v : ι) : Ray := Projectivization.mk ℝ (x v) (hx.ne_zero v)

theorem line_orth (hx : IsRays x) {v w : ι} : Orth rep (line hx v) (line hx w) ↔ Orth x v w := by
  obtain ⟨r, hr, e⟩ := rep_mk (hx.ne_zero v)
  obtain ⟨s, hs, e'⟩ := rep_mk (hx.ne_zero w)
  rw [Orth, Orth, line, line, e, e', inner_smul_left, inner_smul_right]
  simp [hr, hs]

theorem line_injective (hx : IsRays x) : Function.Injective (line hx) := fun v w e => by
  by_contra n
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ (hx.ne_zero v) (hx.ne_zero w)).1 e
  exact hx.not_parallel w v (Ne.symm n) a ha.symm

theorem line_base (hx : IsRays x) {a b d : ι} : Base rep (line hx a) (line hx b) (line hx d) ↔ Base x a b d := by rw [Base, Base, line_orth, line_orth, line_orth]

theorem line_eq (hx : IsRays x) {v : ι} {z : ℤ × ℤ × ℤ} (gz : Good (whole z)) (h : ∃ r : ℝ, x v = r • U (Interval.toE z)) : line hx v = pt U (whole z) := by
  obtain ⟨r, h⟩ := h
  have e : Interval.toE z = vec (whole z) := by ext i; fin_cases i <;> simp [Interval.toE, vec, whole, Num.val]
  obtain ⟨s, hs, e1⟩ := rep_mk (hx.ne_zero v)
  obtain ⟨t, ht, e2⟩ := rep_pt (U := U) gz
  by_contra n
  refine rep_rays.not_parallel _ _ (Ne.symm n) (s * r * t⁻¹) ?_
  rw [line, e1, h, e, e2, smul_smul, smul_smul]
  congr 1; field_simp

/-- The rays of a system of thirteen are a copy, its bodies the bodies. -/
theorem copy_lines (hx : IsRays x) {f : Fin 13 → ι} (h : YuOh.Copy x f U) : (∀ r, r ∈ copy U ↔ ∃ i, line hx (f i) = r) ∧ ∀ r, r ∈ rays U bodyV ↔ ∃ i, line hx (f (YuOh.diag i)) = r := by
  have gz : ∀ i, Good (whole (YuOh.cube i)) := by decide +kernel
  have key : ∀ i, line hx (f i) = pt U (whole (YuOh.cube i)) := fun i => line_eq hx (gz i) (h i)
  constructor
  · intro r
    rw [copy, mem_rays]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨i, rfl⟩ := (by decide +kernel : ∀ v ∈ YV, ∃ i, whole (YuOh.cube i) = v) v hv
      exact ⟨i, key i⟩
    · rintro ⟨i, rfl⟩; exact ⟨_, (by decide +kernel : ∀ i, whole (YuOh.cube i) ∈ YV) i, (key i).symm⟩
  · intro r
    rw [mem_rays]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨i, rfl⟩ := (by decide +kernel : ∀ v ∈ bodyV, ∃ i, whole (YuOh.cube (YuOh.diag i)) = v) v hv
      exact ⟨i, key _⟩
    · rintro ⟨i, rfl⟩; exact ⟨_, (by decide +kernel : ∀ i, whole (YuOh.cube (YuOh.diag i)) ∈ bodyV) i, (key _).symm⟩

/-- **At most one copy, for a family of vectors**: `S` has at most 31 different rays and no KS colouring; `W`, `W'` are systems of Yu and Oh's thirteen rays in `S` whose body diagonals `K`, `K'` are in bases of `S`. -/
theorem family (hI : Inputs) (hx : IsRays x) {S : Finset ι} (hS : S.card ≤ 31) (hc : ¬∃ c, IsColouring x S c) {K W K' W' : Set S} (h : YuOh.IsYuOh (only x S) K W) (h' : YuOh.IsYuOh (only x S) K' W')
    (hK : ∀ v ∈ K, Covered x S v) (hK' : ∀ v ∈ K', Covered x S v) : W = W' := by
  obtain ⟨f, U, c1, rfl, rfl⟩ := h
  obtain ⟨f', V, c2, rfl, rfl⟩ := h'
  have hx' := isRays_only hx S
  have ln : ∀ v : S, line hx' v = line hx v.1 := fun v => rfl
  obtain ⟨m1, b1⟩ := copy_lines hx' c1
  obtain ⟨m2, b2⟩ := copy_lines hx' c2
  have im : ∀ v : S, line hx' v ∈ S.image (line hx) := fun v => Finset.mem_image.2 ⟨v.1, v.2, rfl⟩
  have cov : ∀ v : S, Covered x S v → Covered rep (S.image (line hx)) (line hx' v) := by
    rintro v ⟨a, ha, b, hb, B⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, _, Finset.mem_image_of_mem _ hb, (line_base hx).2 B⟩
  have set : Setting U V (S.image (line hx)) := by
    refine ⟨fun r hr => ?_, fun r hr => ?_, Finset.card_image_le.trans hS, fun r hr => ?_, fun r hr => ?_⟩
    · obtain ⟨i, rfl⟩ := (m1 r).1 hr; exact im _
    · obtain ⟨i, rfl⟩ := (m2 r).1 hr; exact im _
    · obtain ⟨i, rfl⟩ := (b1 r).1 hr; exact cov _ (hK _ ⟨i, rfl⟩)
    · obtain ⟨i, rfl⟩ := (b2 r).1 hr; exact cov _ (hK' _ ⟨i, rfl⟩)
  have e := one_copy hI set fun ⟨c, hcol⟩ => hc ⟨{v | v ∈ S ∧ line hx v ∈ c}, mkCol (fun v hv => hv.1) (fun a ha b hb o => apart rep_rays hcol ha.2 hb.2 ((line_orth hx).2 o)) fun a ha b hb d hd B =>
    (meet hcol (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb) (Finset.mem_image_of_mem _ hd) ((line_base hx).2 B)).imp (fun h => ⟨ha, h⟩) (Or.imp (fun h => ⟨hb, h⟩) fun h => ⟨hd, h⟩)⟩
  have inj := line_injective hx'
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    have := (m1 _).2 ⟨i, rfl⟩
    rw [e] at this
    obtain ⟨j, hj⟩ := (m2 _).1 this
    exact ⟨j, inj hj⟩
  · rintro ⟨i, rfl⟩
    have := (m2 _).2 ⟨i, rfl⟩
    rw [← e] at this
    obtain ⟨j, hj⟩ := (m1 _).1 this
    exact ⟨j, inj hj⟩

/-- In particular if every ray of the family is in a base. -/
theorem covered_family (hI : Inputs) (hx : IsRays x) {S : Finset ι} (hS : S.card ≤ 31) (hA : AllCovered x S) (hc : ¬∃ c, IsColouring x S c) {K W K' W' : Set S} (h : YuOh.IsYuOh (only x S) K W) (h' : YuOh.IsYuOh (only x S) K' W') :
    W = W' := family hI hx hS hc h h' (fun v _ => hA v.1 v.2) fun v _ => hA v.1 v.2

end OneCopy
