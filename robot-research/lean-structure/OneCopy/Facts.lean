import OneCopy.Geometry

/-! # The three facts on `Y`, `C` and `Z` (049zze, section 1) -/

open TriangleRules BowTies BalancedCuts

namespace OneCopy

variable {U : E ≃ₗᵢ[ℝ] E}

def zero3 : Vec := (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)

theorem good_Z : ∀ v ∈ YV ++ CV, Good v := by decide +kernel
theorem good_L : ∀ v ∈ LV, Good v := by decide +kernel
theorem good_Y {v : Vec} (h : v ∈ YV) : Good v := good_Z v (List.mem_append_left _ h)
theorem good_C {v : Vec} (h : v ∈ CV) : Good v := good_Z v (List.mem_append_right _ h)
theorem body_YV {v : Vec} (h : v ∈ bodyV) : v ∈ YV := List.mem_append_right _ h

theorem body_copy {p : Ray} (h : p ∈ rays U bodyV) : p ∈ copy U := by obtain ⟨v, hv, e⟩ := mem_rays.1 h; exact mem_rays.2 ⟨v, body_YV hv, e⟩
theorem copy_big {p : Ray} (h : p ∈ copy U) : p ∈ big U := by obtain ⟨v, hv, e⟩ := mem_rays.1 h; exact mem_rays.2 ⟨v, List.mem_append_left _ hv, e⟩
theorem C_big {p : Ray} (h : p ∈ rays U CV) : p ∈ big U := by obtain ⟨v, hv, e⟩ := mem_rays.1 h; exact mem_rays.2 ⟨v, List.mem_append_right _ hv, e⟩
theorem big_cases {p : Ray} (h : p ∈ big U) : p ∈ copy U ∨ p ∈ rays U CV := by
  obtain ⟨v, hv, e⟩ := mem_rays.1 h
  exact (List.mem_append.1 hv).imp (fun h => mem_rays.2 ⟨v, h, e⟩) fun h => mem_rays.2 ⟨v, h, e⟩

/-- `v` is a multiple of a member of `L`. -/
def InList (L : List Vec) (v : Vec) : Prop := ∃ w ∈ L, cross v w = zero3
instance (L : List Vec) : DecidablePred (InList L) := fun _ => inferInstanceAs (Decidable (∃ w ∈ L, _))

/-- From a table of cross products: the common normal of two rays. -/
theorem normal_in {L1 L2 L : List Vec} (g1 : ∀ v ∈ L1, Good v) (g2 : ∀ v ∈ L2, Good v) (g : ∀ v ∈ L, Good v) (h : ∀ v ∈ L1, ∀ w ∈ L2, cross v w = zero3 ∨ Good (cross v w) ∧ InList L (cross v w))
    {p q r : Ray} (hp : p ∈ rays U L1) (hq : q ∈ rays U L2) (pq : p ≠ q) (h1 : Orth rep r p) (h2 : Orth rep r q) : r ∈ rays U L := by
  obtain ⟨v, hv, rfl⟩ := mem_rays.1 hp
  obtain ⟨w, hw, rfl⟩ := mem_rays.1 hq
  rcases h v hv w hw with k | ⟨k, u, hu, e⟩
  · exact absurd ((pt_eq (g1 v hv) (g2 w hw)).2 k) pq
  · exact mem_rays.2 ⟨u, hu, by rw [normal_pt (g1 v hv) (g2 w hw) k h1 h2]; exact ((pt_eq k (g u hu)).2 e).symm⟩

theorem good_YV : ∀ v ∈ YV, Good v := fun _ h => good_Y h
theorem good_CV : ∀ v ∈ CV, Good v := fun _ h => good_C h
theorem good_B : ∀ v ∈ bodyV, Good v := fun _ h => good_Y (body_YV h)

/-! ### Fact 1 -/

/-- The common normal of two bodies lies in `Y`; so an exterior ray is at a right angle to at most one body. -/
theorem two_bodies {p q r : Ray} (hp : p ∈ rays U bodyV) (hq : q ∈ rays U bodyV) (pq : p ≠ q) (h1 : Orth rep r p) (h2 : Orth rep r q) : r ∈ copy U :=
  normal_in good_B good_B good_YV (by decide +kernel) hp hq pq h1 h2

theorem one_body {p q r : Ray} (hr : r ∉ copy U) (hp : p ∈ rays U bodyV) (hq : q ∈ rays U bodyV) (h1 : Orth rep r p) (h2 : Orth rep r q) : p = q := by
  by_contra k; exact hr (two_bodies hp hq k h1 h2)

/-- **The bodies are the only rays of `Y` in no base of `Y`.** -/
theorem covered_iff {p : Ray} (hp : p ∈ copy U) : Covered rep (copy U) p ↔ p ∉ rays U bodyV := by
  obtain ⟨v, hv, rfl⟩ := mem_rays.1 hp
  constructor
  · rintro ⟨a, ha, b, hb, h1, h2, h3⟩ h
    obtain ⟨w, hw, e⟩ := mem_rays.1 h
    obtain ⟨a, ha', rfl⟩ := mem_rays.1 ha
    obtain ⟨b, hb', rfl⟩ := mem_rays.1 hb
    clear ha hb
    have ha := ha'
    have hb := hb'
    rw [← e, orth_pt (good_B w hw) (good_Y ha)] at h1
    rw [← e, orth_pt (good_B w hw) (good_Y hb)] at h2
    rw [orth_pt (good_Y ha) (good_Y hb)] at h3
    exact (by decide +kernel : ∀ w ∈ bodyV, ∀ a ∈ YV, ∀ b ∈ YV, dot w a = ⟨0, 0⟩ → dot w b = ⟨0, 0⟩ → dot a b ≠ ⟨0, 0⟩) w hw a ha b hb h1 h2 h3
  · intro h
    rcases (by decide +kernel : ∀ v ∈ YV, v ∈ bodyV ∨ ∃ a ∈ YV, ∃ b ∈ YV, dot v a = ⟨0, 0⟩ ∧ dot v b = ⟨0, 0⟩ ∧ dot a b = ⟨0, 0⟩) v hv with k | ⟨a, ha, b, hb, h1, h2, h3⟩
    · exact absurd (mem_rays.2 ⟨v, k, rfl⟩) h
    · exact ⟨_, mem_rays.2 ⟨a, ha, rfl⟩, _, mem_rays.2 ⟨b, hb, rfl⟩, (orth_pt (good_Y hv) (good_Y ha)).2 h1, (orth_pt (good_Y hv) (good_Y hb)).2 h2, (orth_pt (good_Y ha) (good_Y hb)).2 h3⟩

/-! ### Fact 2 -/

theorem two_old {p q r : Ray} (hp : p ∈ copy U) (hq : q ∈ copy U) (pq : p ≠ q) (h1 : Orth rep r p) (h2 : Orth rep r q) : r ∈ big U :=
  normal_in good_YV good_YV good_Z (by decide +kernel) hp hq pq h1 h2

/-- An exterior ray at a right angle to two members of `Y` belongs to `C`. -/
theorem two_old_C {p q r : Ray} (hr : r ∉ copy U) (hp : p ∈ copy U) (hq : q ∈ copy U) (pq : p ≠ q) (h1 : Orth rep r p) (h2 : Orth rep r q) : r ∈ rays U CV :=
  (big_cases (two_old hp hq pq h1 h2)).resolve_left hr

/-- The members of `C` are exterior. -/
theorem C_outside {r : Ray} (h : r ∈ rays U CV) : r ∉ copy U := by
  intro k
  obtain ⟨v, hv, rfl⟩ := mem_rays.1 h
  obtain ⟨w, hw, e⟩ := mem_rays.1 k
  exact (by decide +kernel : ∀ w ∈ YV, ∀ v ∈ CV, cross w v ≠ zero3) w hw v hv ((pt_eq (good_Y hw) (good_C hv)).1 e)

/-- **Each member of `C` is at a right angle to just two members of `Y`**, a body and one more, at a right angle to each other. -/
theorem C_two {r : Ray} (h : r ∈ rays U CV) : ∃ b ∈ rays U bodyV, ∃ f ∈ copy U, f ∉ rays U bodyV ∧ Orth rep b f ∧ ∀ p ∈ copy U, Orth rep r p ↔ p = b ∨ p = f := by
  obtain ⟨v, hv, rfl⟩ := mem_rays.1 h
  obtain ⟨b, hb, f, hf, h1, h2, h3⟩ := (by decide +kernel : ∀ v ∈ CV, ∃ b ∈ bodyV, ∃ f ∈ YV, (∀ w ∈ bodyV, cross w f ≠ zero3) ∧ dot b f = ⟨0, 0⟩ ∧ ∀ p ∈ YV, dot v p = ⟨0, 0⟩ ↔ p = b ∨ p = f) v hv
  refine ⟨_, mem_rays.2 ⟨b, hb, rfl⟩, _, mem_rays.2 ⟨f, hf, rfl⟩, fun k => ?_, (orth_pt (good_B b hb) (good_Y hf)).2 h2, fun p hp => ?_⟩
  · obtain ⟨w, hw, e⟩ := mem_rays.1 k
    exact h1 w hw ((pt_eq (good_B w hw) (good_Y hf)).1 e)
  · obtain ⟨p, hp', rfl⟩ := mem_rays.1 hp
    clear hp
    have hp := hp'
    rw [orth_pt (good_C hv) (good_Y hp), h3 p hp]
    have inj := (by decide +kernel : ∀ v ∈ YV, ∀ w ∈ YV, cross v w = zero3 → v = w)
    exact or_congr ⟨fun e => by rw [e], fun e => inj p hp b (body_YV hb) ((pt_eq (good_Y hp) (good_B b hb)).1 e)⟩ ⟨fun e => by rw [e], fun e => inj p hp f hf ((pt_eq (good_Y hp) (good_Y hf)).1 e)⟩

/-- No two members of `C` are at a right angle. -/
theorem C_apart {p q : Ray} (hp : p ∈ rays U CV) (hq : q ∈ rays U CV) : ¬Orth rep p q := by
  obtain ⟨v, hv, rfl⟩ := mem_rays.1 hp
  obtain ⟨w, hw, rfl⟩ := mem_rays.1 hq
  rw [orth_pt (good_C hv) (good_C hw)]
  exact (by decide +kernel : ∀ v ∈ CV, ∀ w ∈ CV, dot v w ≠ ⟨0, 0⟩) v hv w hw

/-! ### Fact 3 -/

/-- **Every ray of `Z` has at least two neighbours in `Z`.** -/
theorem two_neighbours {p : Ray} (hp : p ∈ big U) (a : Ray) : ∃ q ∈ big U, Orth rep p q ∧ q ≠ a := by
  obtain ⟨v, hv, rfl⟩ := mem_rays.1 hp
  obtain ⟨q, hq, r, hr, h1, h2, h3⟩ := (by decide +kernel : ∀ v ∈ YV ++ CV, ∃ q ∈ YV ++ CV, ∃ r ∈ YV ++ CV, dot v q = ⟨0, 0⟩ ∧ dot v r = ⟨0, 0⟩ ∧ cross q r ≠ zero3) v hv
  by_cases e : pt U q = a
  · exact ⟨_, mem_rays.2 ⟨r, hr, rfl⟩, (orth_pt (good_Z v hv) (good_Z r hr)).2 h2, fun e' => h3 ((pt_eq (good_Z q hq) (good_Z r hr)).1 (e.trans e'.symm))⟩
  · exact ⟨_, mem_rays.2 ⟨q, hq, rfl⟩, (orth_pt (good_Z v hv) (good_Z q hq)).2 h1, e⟩

/-! ### The normal of a body and a member of `C` -/

theorem body_C {p q r : Ray} (hp : p ∈ rays U bodyV) (hq : q ∈ rays U CV) (h1 : Orth rep r p) (h2 : Orth rep r q) (hr : r ∉ copy U) : r ∈ rays U LV := by
  have : r ∈ rays U (YV ++ LV) := normal_in good_B good_CV (fun v h => (List.mem_append.1 h).elim good_Y (good_L v)) (by decide +kernel) hp hq (fun e => C_outside hq (e ▸ body_copy hp)) h1 h2
  obtain ⟨v, hv, rfl⟩ := mem_rays.1 this
  exact (List.mem_append.1 hv).elim (fun h => absurd (mem_rays.2 ⟨v, h, rfl⟩) hr) fun h => mem_rays.2 ⟨v, h, rfl⟩

/-! ### Numbers -/

theorem card_rays {L : List Vec} (g : ∀ v ∈ L, Good v) (h : L.Pairwise fun v w => cross v w ≠ zero3) : (rays U L).card = L.length := by
  classical
  have hn : L.Nodup := h.imp_of_mem fun {a b} ha _ k e => k (by rw [e]; simp only [cross, Num.sub, Num.mul, zero3, Prod.mk.injEq, Num.mk.injEq]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring)
  rw [rays, Finset.card_image_of_injOn, List.toFinset_card_of_nodup hn]
  intro v hv w hw e
  have hv : v ∈ L := by simpa using hv
  have hw : w ∈ L := by simpa using hw
  by_contra k
  have e1 := (pt_eq (g v hv) (g w hw)).1 e
  have e2 := (pt_eq (g w hw) (g v hv)).1 e.symm
  haveI : Std.Symm (fun v w : Vec => cross v w = zero3 → cross w v = zero3 → v = w) := ⟨fun _ _ h a b => (h b a).symm⟩
  refine k (List.Pairwise.forall_of_forall (R := fun v w => cross v w = zero3 → cross w v = zero3 → v = w) (fun _ _ _ _ => rfl) (h.imp fun h a _ => absurd a h) hv hw e1 e2)

theorem card_copy : (copy U).card = 13 := card_rays good_YV (by decide +kernel)
theorem card_body : (rays U bodyV).card = 4 := card_rays good_B (by decide +kernel)

end OneCopy
