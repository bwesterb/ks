import OneCopy.Position
import YuOh.Inner

/-! # Moving a pair of copies (049zze, section 2): orthogonal maps, interchange, symmetries of the cube -/

open TriangleRules BowTies BalancedCuts
open scoped Classical InnerProductSpace

namespace OneCopy

variable {U V U' V' g : E ≃ₗᵢ[ℝ] E} {X : Finset Ray}

/-- The action on lines. -/
noncomputable def move (g : E ≃ₗᵢ[ℝ] E) (p : Ray) : Ray := Projectivization.mk ℝ (g (rep p)) (by simpa using p.rep_nonzero)

theorem move_orth {p q : Ray} : Orth rep (move g p) (move g q) ↔ Orth rep p q := by
  obtain ⟨r, hr, e⟩ := rep_mk (v := g (rep p)) (by simpa using p.rep_nonzero)
  obtain ⟨s, hs, e'⟩ := rep_mk (v := g (rep q)) (by simpa using q.rep_nonzero)
  rw [Orth, Orth, move, move, e, e', inner_smul_left, inner_smul_right, g.inner_map_map]
  simp [hr, hs]

theorem ray_eq {p q : Ray} {r : ℝ} (h : rep p = r • rep q) : p = q := by
  by_contra n
  exact rep_rays.not_parallel _ _ (Ne.symm n) r h

theorem move_injective : Function.Injective (move g) := fun p q h => by
  obtain ⟨r, hr, e⟩ := rep_mk (v := g (rep p)) (by simpa using p.rep_nonzero)
  obtain ⟨s, hs, e'⟩ := rep_mk (v := g (rep q)) (by simpa using q.rep_nonzero)
  have h1 : r • g (rep p) = s • g (rep q) := by rw [← e, ← e']; exact congrArg rep h
  rw [← map_smul, ← map_smul] at h1
  have h1 := g.injective h1
  exact ray_eq (r := r⁻¹ * s) (by rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hr, one_smul])

theorem move_base {p q r : Ray} : Base rep (move g p) (move g q) (move g r) ↔ Base rep p q r := by rw [Base, Base, move_orth, move_orth, move_orth]

theorem mem_move {S : Finset Ray} {p : Ray} : move g p ∈ S.image (move g) ↔ p ∈ S :=
  ⟨fun h => by obtain ⟨q, hq, e⟩ := Finset.mem_image.1 h; exact move_injective e ▸ hq, Finset.mem_image_of_mem _⟩

theorem move_covered {S : Finset Ray} {p : Ray} : Covered rep (S.image (move g)) (move g p) ↔ Covered rep S p := by
  constructor
  · rintro ⟨a, ha, b, hb, B⟩
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha', b, hb', move_base.1 B⟩
  · rintro ⟨a, ha, b, hb, B⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, _, Finset.mem_image_of_mem _ hb, move_base.2 B⟩

theorem move_pt {v : Vec} (hv : Good v) : move g (pt U v) = pt (U.trans g) v := by
  obtain ⟨r, hr, e⟩ := rep_pt (U := U) hv
  obtain ⟨s, hs, e1⟩ := rep_pt (U := U.trans g) hv
  obtain ⟨t, ht, e2⟩ := rep_mk (v := g (rep (pt U v))) (by simpa using (pt U v).rep_nonzero)
  refine ray_eq (r := t * r * s⁻¹) ?_
  rw [move, e2, e, e1, map_smul, smul_smul, smul_smul]
  congr 1; field_simp

theorem move_rays {L : List Vec} (hL : ∀ v ∈ L, Good v) : (rays U L).image (move g) = rays (U.trans g) L := by
  ext p
  rw [Finset.mem_image, mem_rays]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨v, hv, rfl⟩ := mem_rays.1 hq
    exact ⟨v, hv, (move_pt (hL v hv)).symm⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨_, mem_rays.2 ⟨v, hv, rfl⟩, move_pt (hL v hv)⟩

theorem move_copy : (copy U).image (move g) = copy (U.trans g) := move_rays good_YV

theorem move_filter {S : Finset Ray} {p q : Ray → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ r, p r ↔ q (move g r)) : (S.filter p).image (move g) = (S.image (move g)).filter q := by
  ext r
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨a, h1, rfl⟩, (h a).1 h2⟩
  · rintro ⟨⟨a, h1, rfl⟩, h2⟩; exact ⟨a, ⟨h1, (h a).2 h2⟩, rfl⟩

theorem move_bodies (h : copy U' = (copy U).image (move g)) : rays U' bodyV = (rays U bodyV).image (move g) := by
  rw [bodies_eq, bodies_eq, h]
  exact (move_filter (S := copy U) (p := fun r => ¬Covered rep (copy U) r) (q := fun r => ¬Covered rep ((copy U).image (move g)) r) fun r => (not_congr move_covered).symm).symm

theorem move_loose (h1 : copy U' = (copy U).image (move g)) (h2 : copy V' = (copy V).image (move g)) (W : Finset Ray) : loose U' V' (W.image (move g)) = (loose U V W).image (move g) := by
  rw [loose, loose, move_bodies h1, move_bodies h2, ← Finset.image_union]
  exact (move_filter (S := rays U bodyV ∪ rays V bodyV) (p := fun r => ¬Covered rep W r) (q := fun r => ¬Covered rep (W.image (move g)) r) fun r => (not_congr move_covered).symm).symm

theorem move_common (h1 : copy U' = (copy U).image (move g)) (h2 : copy V' = (copy V).image (move g)) (r : Ray) : Common U V r ↔ Common U' V' (move g r) := by
  have e : loose U' V' (copy U' ∪ copy V') = (loose U V (copy U ∪ copy V)).image (move g) := by rw [h1, h2, ← Finset.image_union]; exact move_loose h1 h2 _
  rw [Common, Common, e, h1, h2, ← Finset.image_union, mem_move]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨p, hp, q, hq, pq, o1, o2⟩
    exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hq, fun e => pq (move_injective e), move_orth.2 o1, move_orth.2 o2⟩
  · rintro ⟨p, hp, q, hq, pq, o1, o2⟩
    obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨q, hq', rfl⟩ := Finset.mem_image.1 hq
    exact ⟨p, hp', q, hq', fun e => pq (e ▸ rfl), move_orth.1 o1, move_orth.1 o2⟩

theorem common_swap {r : Ray} : Common U V r ↔ Common V U r := by
  rw [Common, Common, loose, loose, Finset.union_comm (copy U), Finset.union_comm (rays U bodyV)]

theorem commons_swap (U V : E ≃ₗᵢ[ℝ] E) (X : Finset Ray) : commons U V X = commons V U X := by
  ext r
  rw [commons, commons, Finset.mem_filter, Finset.mem_filter, common_swap]

/-- **The same relative position**, up to an orthogonal map and interchange. -/
def Rel (U V U' V' : E ≃ₗᵢ[ℝ] E) : Prop := ∃ g : E ≃ₗᵢ[ℝ] E, copy U' = (copy U).image (move g) ∧ copy V' = (copy V).image (move g) ∨ copy V' = (copy U).image (move g) ∧ copy U' = (copy V).image (move g)

/-- **The family moves along.** -/
theorem Rel.family (h : Rel U V U' V') (hs : Setting U V X) (hc : ¬Colourable X) :
    ∃ X', Setting U' V' X' ∧ ¬Colourable X' ∧ X'.card = X.card ∧ (commons U' V' X').card = (commons U V X).card := by
  obtain ⟨g, h⟩ := h
  have hi : (X.image (move g)).card = X.card := Finset.card_image_of_injective _ move_injective
  have hc' : ¬Colourable (X.image (move g)) := fun ⟨c, h⟩ => hc ⟨{v | v ∈ X ∧ move g v ∈ c}, mkCol (fun v hv => hv.1) (fun a ha b hb o => apart rep_rays h ha.2 hb.2 (move_orth.2 o)) fun a ha b hb d hd B =>
    (meet h (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb) (Finset.mem_image_of_mem _ hd) (move_base.2 B)).imp (fun h => ⟨ha, h⟩) (Or.imp (fun h => ⟨hb, h⟩) fun h => ⟨hd, h⟩)⟩
  have key : ∀ {U' V'}, copy U' = (copy U).image (move g) → copy V' = (copy V).image (move g) → Setting U' V' (X.image (move g)) ∧ (commons U' V' (X.image (move g))).card = (commons U V X).card := by
    intro U' V' h1 h2
    refine ⟨⟨h1 ▸ Finset.image_subset_image hs.left, h2 ▸ Finset.image_subset_image hs.right, hi ▸ hs.card, fun p hp => ?_, fun p hp => ?_⟩, ?_⟩
    · rw [move_bodies h1] at hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact move_covered.2 (hs.coveredLeft q hq)
    · rw [move_bodies h2] at hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact move_covered.2 (hs.coveredRight q hq)
    · have e : commons U' V' (X.image (move g)) = (commons U V X).image (move g) := (move_filter (S := X) (p := Common U V) (q := Common U' V') (move_common h1 h2)).symm
      rw [e, Finset.card_image_of_injective _ move_injective]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, (key h1 h2).1, hc', hi, (key h1 h2).2⟩
  · obtain ⟨k1, k2⟩ := key h1 h2
    refine ⟨X.image (move g), k1.symm, hc', hi, ?_⟩
    rw [← k2, commons_swap]

theorem trans_symm_copy {h : E ≃ₗᵢ[ℝ] E} {L : List Vec} (hL : ∀ v ∈ L, Good v) (e : (copy U).image (move g) = rays h L) : copy U = rays (h.trans g.symm) L := by
  apply Finset.image_injective (move_injective (g := g))
  rw [e, move_rays hL]
  congr 1
  ext v; simp

theorem Rel.final (h : Rel U V U' V') (f : Final U' V') : Final U V := by
  obtain ⟨g, h⟩ := h
  obtain ⟨k, f⟩ := f
  refine ⟨k.trans g.symm, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases f with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · exact Or.inl ⟨trans_symm_copy good_YV (h1 ▸ f1), trans_symm_copy good_YR (h2 ▸ f2)⟩
  · exact Or.inr ⟨trans_symm_copy good_YV (h2 ▸ f1), trans_symm_copy good_YR (h1 ▸ f2)⟩
  · exact Or.inr ⟨trans_symm_copy good_YV (h2 ▸ f1), trans_symm_copy good_YR (h1 ▸ f2)⟩
  · exact Or.inl ⟨trans_symm_copy good_YV (h1 ▸ f1), trans_symm_copy good_YR (h2 ▸ f2)⟩

/-- Every final position is `Y`, `R Y`. -/
theorem Final.rel (f : Final U V) : Rel U V base matrixR := by
  obtain ⟨g, f⟩ := f
  have e1 : ∀ {W}, copy W = rays g YV → copy base = (copy W).image (move g.symm) := fun h => by
    rw [h, move_rays good_YV]; congr 1; ext v; simp
  have e2 : ∀ {W}, copy W = rays g YR → copy matrixR = (copy W).image (move g.symm) := fun h => by
    rw [h, move_rays good_YR]
    have : g.trans g.symm = base := by ext v; simp
    rw [this]
    exact copy_matrixR
  exact ⟨g.symm, f.imp (fun h => ⟨e1 h.1, e2 h.2⟩) fun h => ⟨e2 h.2, e1 h.1⟩⟩

/-! ### Symmetries of the cube -/

theorem toE_vec (z : ℤ × ℤ × ℤ) : vec (whole z) = Interval.toE z := by ext i; fin_cases i <;> simp [Interval.toE, vec, whole, Num.val]

theorem signed_copy (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : copy ((YuOh.signed σ s).trans U) = copy U := by
  have sub : copy ((YuOh.signed σ s).trans U) ⊆ copy U := by
    intro p hp
    rw [copy, YV_eq] at hp
    obtain ⟨v, hv, rfl⟩ := mem_rays.1 hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hv
    have tab : ∀ σ : Equiv.Perm (Fin 3), ∀ s : Fin 3 → Bool, ∀ z ∈ YZ, ∃ w ∈ YZ, YuOh.act σ s z = w ∨ YuOh.act σ s z = neg3 w := by decide +kernel
    obtain ⟨w, hw, e⟩ := tab σ s z hz
    have gd : ∀ z ∈ YZ, Good (whole z) := by decide +kernel
    refine mem_rays.2 ⟨whole w, by rw [YV_eq]; exact List.mem_map_of_mem hw, ?_⟩
    obtain ⟨r, hr, e1⟩ := rep_pt (U := (YuOh.signed σ s).trans U) (gd z hz)
    obtain ⟨t, ht, e2⟩ := rep_pt (U := U) (gd w hw)
    have h : (YuOh.signed σ s) (vec (whole z)) = Interval.toE (YuOh.act σ s z) := by rw [toE_vec, YuOh.signed_toE]
    rw [LinearIsometryEquiv.trans_apply, h] at e1
    rcases e with e | e
    · refine ray_eq (r := t * r⁻¹) ?_
      rw [e1, e2, e, toE_vec, smul_smul]; congr 1; field_simp
    · refine ray_eq (r := -(t * r⁻¹)) ?_
      have n : Interval.toE (neg3 w) = -Interval.toE w := by ext i; fin_cases i <;> simp [Interval.toE, neg3]
      rw [e1, e2, e, toE_vec, n, map_neg, smul_neg, smul_neg, neg_smul, neg_neg, smul_smul]; congr 1; field_simp
  exact Finset.eq_of_subset_of_card_le sub (by rw [card_copy, card_copy])

theorem base_signed (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : copy base = (copy base).image (move (YuOh.signed σ s)) := by
  rw [move_copy, ← signed_copy (U := base) σ s]; rfl

theorem neg_copy : copy ((LinearIsometryEquiv.neg ℝ).trans U) = copy U := by
  have : (LinearIsometryEquiv.neg ℝ).trans U = (YuOh.signed 1 fun _ => true).trans U := by
    ext v i
    have : (YuOh.signed 1 fun _ => true) v = -v := by
      ext k
      have e : v ((Equiv.symm (1 : Equiv.Perm (Fin 3))) k) = v k := rfl
      simp [YuOh.signed, e]
    simp [this]
  rw [this, signed_copy]

/-- `V` and its inverse. -/
theorem rel_symm (V : E ≃ₗᵢ[ℝ] E) : Rel base V base V.symm := by
  refine ⟨V.symm, Or.inr ⟨?_, ?_⟩⟩
  · rw [move_copy]; rfl
  · rw [move_copy]; congr 1; ext v; simp

theorem Rel.trans {U'' V'' : E ≃ₗᵢ[ℝ] E} (h : Rel U V U' V') (h' : Rel U' V' U'' V'') : Rel U V U'' V'' := by
  obtain ⟨g, h⟩ := h
  obtain ⟨k, h'⟩ := h'
  have e : ∀ {W W' W''}, copy W' = (copy W).image (move g) → copy W'' = (copy W').image (move k) → copy W'' = (copy W).image (move (g.trans k)) := fun {_ _ _} h1 h2 => by
    rw [h2, h1, move_copy, move_copy, move_copy]; rfl
  refine ⟨g.trans k, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨f1, f2⟩ | ⟨f1, f2⟩
  exacts [Or.inl ⟨e h1 f1, e h2 f2⟩, Or.inr ⟨e h1 f1, e h2 f2⟩, Or.inr ⟨e h1 f2, e h2 f1⟩, Or.inl ⟨e h1 f2, e h2 f1⟩]

end OneCopy
