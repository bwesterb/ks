import SmallestTwoFailures.Lists

/-!
# The families of 049zzj, section 1

`degree_list`: degrees are counted in the list of coordinates.  `copy_halfTurn`: the second copy is `Y` in the turned frame.  `families`: the statement.
-/

open scoped Classical InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open BalancedCuts OneCopy

namespace SmallestTwoFailures

variable {g h : E ≃ₗᵢ[ℝ] E} {s : Bool} {c : Fin 4 → Fin 3} {L : List Vec}

/-- The new rays. -/
def newL (s : Bool) (c : Fin 4 → Fin 3) : List Vec := [cand s 0 (c 0), cand s 1 (c 1), cand s 2 (c 2), cand s 3 (c 3)]

theorem family_eq : family s c = UT s ++ newL s c := rfl
theorem mem_newL {v : Vec} : v ∈ newL s c ↔ ∃ i, v = cand s i (c i) := by
  simp only [newL, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  · rintro ⟨i, h⟩
    fin_cases i
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]

theorem good_UT {v : Vec} (h : v ∈ UT s) : Good v := good_all s v (List.mem_append_left _ h)
theorem good_newL {v : Vec} (h : v ∈ newL s c) : Good v := by obtain ⟨i, rfl⟩ := mem_newL.1 h; exact good_cand s i _
theorem good_family {v : Vec} (h : v ∈ family s c) : Good v := (List.mem_append.1 h).elim good_UT good_newL

theorem newL_apart : (newL s c).Pairwise fun v w => cross v w ≠ zero3 := by
  have k : ∀ i j : Fin 4, i ≠ j → cross (cand s i (c i)) (cand s j (c j)) ≠ zero3 := fun i j ij => cand_apart s i _ j _ fun e => ij (congrArg Prod.fst e)
  simp only [newL, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true, List.Pairwise.nil, and_true]
  exact ⟨⟨k 0 1 (by decide), k 0 2 (by decide), k 0 3 (by decide)⟩, ⟨k 1 2 (by decide), k 1 3 (by decide)⟩, k 2 3 (by decide)⟩

theorem UT_apart : (UT s).Pairwise fun v w => cross v w ≠ zero3 := (List.pairwise_append.1 (apart_all s)).1

theorem family_apart : (family s c).Pairwise fun v w => cross v w ≠ zero3 :=
  List.pairwise_append.2 ⟨UT_apart, newL_apart, fun v hv w hw => by obtain ⟨i, rfl⟩ := mem_newL.1 hw; exact cand_new s i _ v hv⟩

/-! ### Degrees -/

theorem degree_list (hL : ∀ v ∈ L, Good v) (ha : L.Pairwise fun v w => cross v w ≠ zero3) {v : Vec} (hv : Good v) : degree (rays g L) (pt g v) = (L.filter fun w => dot v w = zeroN).length := by
  rw [degree, ← card_rays (U := g) (fun w hw => hL w (List.mem_filter.1 hw).1) (ha.sublist List.filter_sublist)]
  congr 1
  ext p
  simp only [Finset.mem_filter, mem_rays, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, o⟩; exact ⟨w, ⟨hw, (orth_pt hv (hL w hw)).1 o⟩, rfl⟩
  · rintro ⟨w, ⟨hw, o⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, (orth_pt hv (hL w hw)).2 o⟩

theorem degree_mono {X Y : Finset Ray} (h : X ⊆ Y) (p : Ray) : degree X p ≤ degree Y p := Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem degree_UT {v : Vec} (hv : v ∈ UT s) : 3 ≤ degree (rays g (UT s)) (pt g v) := by
  rw [degree_list (fun _ => good_UT) UT_apart (good_UT hv)]; exact three_nb s v hv

theorem degree_new (i : Fin 4) : degree (rays g (family s c)) (pt g (cand s i (c i))) = 2 := by
  rw [degree_list (fun _ => good_family) family_apart (good_cand s i _), family_eq, List.filter_append, List.length_append, cand_deg, List.filter_eq_nil_iff.2]
  · rfl
  · intro v hv; obtain ⟨j, rfl⟩ := mem_newL.1 hv; simpa using cand_cand s i (c i) j (c j)

/-! ### The turned frame -/

theorem pt_of_smul {v w : Vec} (hv : Good v) (hw : Good w) {r : ℝ} (r0 : r ≠ 0) (e : h (vec v) = r • g (vec w)) : pt h v = pt g w := by
  obtain ⟨a, a0, e1⟩ := rep_pt (U := h) hv
  obtain ⟨b, b0, e2⟩ := rep_pt (U := g) hw
  by_contra n
  refine rep_rays.not_parallel _ _ (Ne.symm n) (a * r * b⁻¹) ?_
  rw [e1, e2, e, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ b0, mul_one]

theorem axis_good : Good (axis s) := by cases s <;> decide +kernel

theorem vec_turned (w : Vec) : vec (turned s w) = (dot (axis s) (axis s)).val • halfTurn s (vec w) := by
  have n0 : (dot (axis s) (axis s)).val ≠ 0 := fun e => axis_good (Num.val_eq_zero.1 e)
  rw [halfTurn, Submodule.reflection_singleton_apply]
  have e1 : ⟪vec (axis s), vec w⟫_ℝ = (dot w (axis s)).val := by rw [real_inner_comm, inner_vec]
  have e2 : ((‖vec (axis s)‖ : ℝ) : ℝ) ^ 2 = (dot (axis s) (axis s)).val := by rw [← inner_vec, real_inner_self_eq_norm_sq]
  simp only [RCLike.ofReal_real_eq_id, id] at *
  rw [e1, e2, smul_sub, two_nsmul, ← add_smul, smul_smul]
  have e3 : (dot (axis s) (axis s)).val * ((dot w (axis s)).val / (dot (axis s) (axis s)).val + (dot w (axis s)).val / (dot (axis s) (axis s)).val) = ((dot w (axis s)).add (dot w (axis s))).val := by
    rw [Num.val_add]; field_simp
  rw [e3]
  simp only [turned]
  generalize (dot w (axis s)).add (dot w (axis s)) = d
  generalize dot (axis s) (axis s) = l
  ext i; fin_cases i <;> simp [vec, Num.val_sub, Num.val_mul]

theorem pt_halfTurn {v : Vec} (hv : Good v) (hw : Good (turned s v)) : pt ((halfTurn s).trans g) v = pt g (turned s v) := by
  have n0 : (dot (axis s) (axis s)).val ≠ 0 := fun e => axis_good (Num.val_eq_zero.1 e)
  refine pt_of_smul hv hw (inv_ne_zero n0) ?_
  rw [vec_turned, map_smul, smul_smul, inv_mul_cancel₀ n0, one_smul]; rfl

theorem rays_halfTurn (h1 : ∀ v ∈ L, Good v) (h2 : ∀ v ∈ L, Good (turned s v)) : rays ((halfTurn s).trans g) L = rays g (L.map (turned s)) := by
  ext p; simp only [mem_rays, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨_, ⟨v, hv, rfl⟩, (pt_halfTurn (h1 v hv) (h2 v hv)).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, pt_halfTurn (h1 v hv) (h2 v hv)⟩

theorem copy_halfTurn : copy ((halfTurn s).trans g) = rays g (YT s) := rays_halfTurn good_YV (turned_good s)

theorem union_UT : rays g YV ∪ rays g (YT s) = rays g (UT s) := (rays_append _ _).symm

theorem copies_disjoint : Disjoint (rays g YV) (rays g (YT s)) := Finset.disjoint_left.2 fun p h1 h2 => by
  obtain ⟨v, hv, rfl⟩ := mem_rays.1 h1; obtain ⟨w, hw, e⟩ := mem_rays.1 h2
  exact (List.pairwise_append.1 (UT_apart (s := s))).2.2 v hv w hw ((pt_eq (good_YV v hv) (good_UT (List.mem_append_right _ hw))).1 e.symm)

/-- **049zzj, section 1.** -/
theorem families : Families := fun g s c => by
  have gf := fun v => good_family (s := s) (c := c) (v := v)
  have sU : rays g (UT s) ⊆ rays g (family s c) := by rw [family_eq, rays_append]; exact Finset.subset_union_left
  have deg : ∀ p ∈ rays g (family s c), (∃ i, p = pt g (cand s i (c i))) ∨ 3 ≤ degree (rays g (family s c)) p := fun p hp => by
    obtain ⟨v, hv, rfl⟩ := mem_rays.1 hp
    rcases List.mem_append.1 (family_eq ▸ hv) with h | h
    · exact Or.inr ((degree_UT h).trans (degree_mono sU _))
    · obtain ⟨i, rfl⟩ := mem_newL.1 h; exact Or.inl ⟨i, rfl⟩
  have dt : degTwo (rays g (family s c)) = rays g (newL s c) := by
    ext p; rw [degTwo, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      rcases deg p h1 with ⟨i, rfl⟩ | k
      · exact mem_rays.2 ⟨_, mem_newL.2 ⟨i, rfl⟩, rfl⟩
      · omega
    · intro h; obtain ⟨v, hv, rfl⟩ := mem_rays.1 h; obtain ⟨i, rfl⟩ := mem_newL.1 hv
      exact ⟨mem_rays.2 ⟨_, List.mem_append_right _ hv, rfl⟩, degree_new i⟩
  refine ⟨?_, fun p hp => ?_, ?_, ?_, ?_, ?_, fun p hp => ?_⟩
  · rw [card_rays gf family_apart]; cases s <;> rfl
  · obtain ⟨v, hv, rfl⟩ := mem_rays.1 hp
    rw [covered_list gf (gf v hv)]
    have mU : ∀ {v}, v ∈ UT s → v ∈ family s c := fun h => List.mem_append_left _ h
    have new : ∀ i, ∃ w ∈ UT s, dot (body s i) w = zeroN ∧ dot (cand s i (c i)) w = zeroN ∧ dot (cand s i (c i)) (body s i) = zeroN := fun i => by
      obtain ⟨w, h1, h2, h3, h4, -⟩ := cand_nb s i (c i); exact ⟨w, h1, h2, h3, h4⟩
    have cm : ∀ i, cand s i (c i) ∈ family s c := fun i => List.mem_append_right _ (mem_newL.2 ⟨i, rfl⟩)
    have comm : ∀ {a b : Vec}, Good a → Good b → dot a b = zeroN → dot b a = zeroN := fun ga gb k => (orth_pt (U := g) gb ga).1 (orth_symm ((orth_pt ga gb).2 k))
    rcases List.mem_append.1 (family_eq ▸ hv) with h | h
    · rcases based s v h with ⟨a, ha, h1, b, hb, h2, h3⟩ | ⟨i, rfl⟩
      · exact ⟨a, mU ha, h1, b, mU hb, h2, h3⟩
      · obtain ⟨w, w1, w2, w3, w4⟩ := new i
        exact ⟨_, cm i, comm (good_cand s i _) (good_UT (body_mem s i)) w4, w, mU w1, w2, w3⟩
    · obtain ⟨i, rfl⟩ := mem_newL.1 h
      obtain ⟨w, w1, w2, w3, w4⟩ := new i
      exact ⟨_, mU (body_mem s i), w4, w, mU w1, w3, w2⟩
  · refine Finset.Subset.trans ?_ sU; rw [← union_UT]; exact Finset.subset_union_left
  · rw [copy_halfTurn]; refine Finset.Subset.trans ?_ sU; rw [← union_UT]; exact Finset.subset_union_right
  · rw [copy_halfTurn]; exact copies_disjoint
  · rw [dt, card_rays (fun _ => good_newL) newL_apart]; rfl
  · rcases deg p hp with ⟨i, rfl⟩ | k
    · exact Or.inl (Finset.mem_filter.2 ⟨hp, degree_new i⟩)
    · exact Or.inr k

end SmallestTwoFailures
