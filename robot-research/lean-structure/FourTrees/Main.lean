import FourTrees.Three
import FourTrees.Steer

/-!
# At least four trees for twelve bases on 29 or 30 rays

Outside results are hypotheses with a name: `TwentySix` (066f), `TwentySeven` (056ay with 056w), `TwelveBases` (056x), all from `IntegralTurns`, and
`SixUntouched.EveryPlane` (057zh), which the library `SixUntouched` derives from the searches `SixSearch` and `Earlier`.
-/

open scoped InnerProductSpace
open SimpleGraph TriangleRules FrameRings IntegralTurns
open BowTies (IsRays)
open DyadicAngles (OverTwo exists_overTwo)

namespace FourTrees

variable {V : Type} [Fintype V] {x : V → E} {O : ValuationSubring ℝ}

/-! ### The number of frames at a ray -/

/-- **Each frame at `v` costs a base of its own with a ray at a right angle to `v`**: `k_v ≤ T - (bases without a neighbour of v)`, if every ray is in a
base. -/
theorem frames_add_free (hx : IsRays x) (hc : Covered x) (v : V) : numFrames x v + (TwoThreefold.free (orthGraph x) v).card ≤ numBases x := by
  classical
  -- the base of a frame: the frame itself, or a base with the other ray of the pair
  have ex : ∀ F : Frame (orthGraph x), ∃ t : Finset V, v ∈ F → (orthGraph x).IsNClique 3 t ∧ ∃ y ∈ t, y ∈ F ∧ (orthGraph x).Adj v y ∧ (v ∈ t → t = F.1) := by
    intro F
    by_cases hv : v ∈ F
    swap; · exact ⟨∅, fun h => absurd h hv⟩
    obtain ⟨y, hy, hyv⟩ := F.exists_ne v
    have a := F.adj hv hy hyv.symm
    rcases F.2 with h | ⟨h, hn⟩
    · exact ⟨F.1, fun _ => ⟨h, y, hy, hy, a, fun _ => rfl⟩⟩
    · obtain ⟨t, ht, hyt⟩ := hc y
      refine ⟨t, fun _ => ⟨ht, y, hyt, hy, a, fun hvt => ?_⟩⟩
      -- a base with `v` and `y` would complete the pair
      exfalso
      obtain ⟨u, hu, hu'⟩ : ∃ u ∈ t, u ∉ ({v, y} : Finset V) := by
        by_contra k
        push Not at k
        have := Finset.card_le_card (show t ⊆ {v, y} from k)
        have := Finset.card_le_two (a := v) (b := y)
        have := ht.card_eq
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu'
      have e : F.1 = {v, y} := (Finset.eq_of_subset_of_card_le (by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption) (by rw [h.card_eq, Finset.card_pair hyv.symm])).symm
      obtain ⟨w, hw, k⟩ := hn u
      rw [e] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      exacts [k (ht.isClique hu hvt hu'.1), k (ht.isClique hu hyt hu'.2)]
  choose t ht using ex
  have inj : Set.InjOn t (framesAt (fun v (F : Frame (orthGraph x)) => v ∈ F) v : Set (Frame (orthGraph x))) := by
    intro F hF G hG e
    have hF := (mem_framesAt (mem := fun v (F : Frame (orthGraph x)) => v ∈ F)).1 hF
    have hG := (mem_framesAt (mem := fun v (F : Frame (orthGraph x)) => v ∈ F)).1 hG
    obtain ⟨c, y, y1, y2, y3, y4⟩ := ht F hF
    obtain ⟨-, z, z1, z2, z3, z4⟩ := ht G hG
    rw [← e] at z1 z4
    by_cases hv : v ∈ t F
    · exact Subtype.ext ((y4 hv).symm.trans (z4 hv))
    by_cases yz : y = z
    · exact frame_unique hx y3.ne hF y2 hG (yz ▸ z2)
    · obtain ⟨H, h1, h2, h3⟩ := frame_of_triangle y3 z3 (c.isClique y1 z1 yz)
      exact (frame_unique hx y3.ne hF y2 h1 h2).trans (frame_unique hx z3.ne h1 h3 hG z2)
  have sub : (framesAt (fun v (F : Frame (orthGraph x)) => v ∈ F) v).image t ⊆ TwoThreefold.bases (orthGraph x) \ TwoThreefold.free (orthGraph x) v := by
    intro s hs
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨c, y, y1, -, y3, -⟩ := ht F ((mem_framesAt (mem := fun v (F : Frame (orthGraph x)) => v ∈ F)).1 hF)
    exact Finset.mem_sdiff.2 ⟨SixUntouched.mem_clique.2 c, fun h => (Finset.mem_filter.1 h).2 y y1 y3⟩
  have h1 := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj, Finset.card_sdiff_of_subset (show TwoThreefold.free (orthGraph x) v ⊆ TwoThreefold.bases (orthGraph x) from Finset.filter_subset _ _)] at h1
  have h2 : (TwoThreefold.free (orthGraph x) v).card ≤ (TwoThreefold.bases (orthGraph x)).card := Finset.card_le_card (Finset.filter_subset _ _)
  have h3 : (TwoThreefold.bases (orthGraph x)).card = numBases x := by unfold TwoThreefold.bases; rw [numBases_eq]
  unfold numFrames
  omega

/-- At most seven frames at each ray, from 024d as proved in `TwoThreefold`: at least five bases have no neighbour of `v`. -/
theorem frames_le_seven (hx : IsKS x) (hn : Fintype.card V ≤ 30) (hc : Covered x) (hT : numBases x = 12) (v : V) : numFrames x v ≤ 7 := by
  have h1 := frames_add_free ⟨hx.ne_zero, hx.not_parallel⟩ hc v
  have h2 := TwoThreefold.five_free hx hn v
  omega

/-- **At most six frames at each ray**, if `EveryPlane` (057zh) holds. -/
theorem frames_le_six (H : SixUntouched.EveryPlane) (hx : IsKS x) (hn : Fintype.card V ≤ 30) (hc : Covered x) (hT : numBases x = 12) (v : V) :
    numFrames x v ≤ 6 := by
  have h1 := frames_add_free ⟨hx.ne_zero, hx.not_parallel⟩ hc v
  have h2 := H x hx hn (x v) (hx.ne_zero v)
  rw [← SixUntouched.free_eq ⟨hx.ne_zero, hx.not_parallel⟩] at h2
  omega

/-! ### Section 1: what three trees force -/

omit [Fintype V] in
/-- The rays of a frame, as the set used in `Three.lean`. -/
theorem rays_eq [Fintype V] (F : Frame (orthGraph x)) : (by classical exact ({v | v ∈ F} : Finset V)) = F.1 := by
  classical
  ext v; simp [mem_frame]

/-- `D ≤ 24`, if some selection has three trees. -/
theorem total_le (hx : IsRays x) (hc : Covered x) (hT : numBases x = 12) {K : V → Frame (orthGraph x) → Prop}
    (hK : Selection (fun v F => v ∈ F) (Integral x O) K) (h3 : trees K = 3) : total x O ≤ 24 := by
  classical
  have h1 : total x O ≤ ∑ t ∈ (orthGraph x).cliqueFinset 3, ∑ v ∈ t, del x O v := by
    have e : ∀ t ∈ (orthGraph x).cliqueFinset 3, ∑ v ∈ t, del x O v = ∑ v, if v ∈ t then del x O v else 0 := fun t _ => by
      rw [← Finset.sum_filter]; congr 1; ext; simp
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨t, ht, hv⟩ := hc v
    have := Finset.single_le_sum (f := fun t : Finset V => if v ∈ t then del x O v else 0) (fun _ _ => Nat.zero_le _) (mem_cliqueFinset_iff.2 ht)
    simpa [hv] using this
  have h2 : ∑ t ∈ (orthGraph x).cliqueFinset 3, ∑ v ∈ t, del x O v ≤ ((orthGraph x).cliqueFinset 3).card • 2 := Finset.sum_le_card_nsmul _ _ _ fun t ht => by
    have h := inequality_two hx hK ⟨t, Or.inl (mem_cliqueFinset_iff.1 ht)⟩
    rw [h3] at h
    change 1 + ∑ v ∈ t, del x O v ≤ 3 at h
    omega
  rw [← numBases_eq, hT] at h2
  simp only [smul_eq_mul] at h2
  omega

/-- **Section 1.**  A system without a colouring, each ray in a base, exactly twelve bases, 29 rays and `E ≥ 26` or 30 rays and `E ≥ 27`, and three trees for
one selection: then `D = 24`, `E = n - 3`, and the hypotheses of `Three.lean` hold. -/
theorem tight (hx : IsKS x) (hc : Covered x) (hT : numBases x = 12)
    (hE : Fintype.card V = 29 ∧ 26 ≤ numExtra x ∨ Fintype.card V = 30 ∧ 27 ≤ numExtra x) {K : V → Frame (orthGraph x) → Prop}
    (hK : Selection (fun v F => v ∈ F) (Integral x O) K) (h3 : trees K = 3) :
    total x O = 24 ∧ numExtra x + 3 = Fintype.card V ∧
      ∃ S, Tight (fun v (F : Frame (orthGraph x)) => v ∈ F) S (Integral x O) := by
  classical
  have hr : IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  have f1 := formula_one hr hK
  have f2 := total_le hr hc hT hK h3
  have hD : total x O = 24 := by omega
  obtain ⟨t1, t2, t3, t4⟩ := twelve_equality hx hc hT hE hD
  obtain ⟨L⟩ := exists_axes hr
  have hI := (realSystem hr L).agrees O
  rw [← integral_eq hr L] at hI
  have three : ∀ F : Frame (orthGraph x), F.1.card = 3 → (orthGraph x).IsNClique 3 F.1 := fun F h => ⟨F.isClique, h⟩
  refine ⟨hD, t2, (realSystem hr L).Rel O, ⟨(realSystem hr L).rigid O, hI, steers (realSystem hr L) O, ?_, t1, ?_, ?_, ?_⟩⟩
  · intro F G H a b c fg gh fh a1 a2 b1 b2 c1 c2
    by_cases ab : a = b
    · exact ab ▸ b2
    by_cases ac : a = c
    · exact ac ▸ c1
    by_cases bc : b = c
    · exact absurd (frame_unique hr ab a1 (bc ▸ c2) a2 b1) fg
    obtain ⟨J, j1, j2, j3⟩ := frame_of_triangle (G.adj a2 b1 ab) (F.adj a1 c2 ac) (H.adj b2 c1 bc)
    exact absurd ((frame_unique hr ab a2 b1 j1 j2).trans (frame_unique hr bc j2 j3 b2 c1)) gh
  · intro F
    exact (congrArg Finset.card (rays_eq F)).trans_le F.card_le
  · intro F hF
    have hF' : F.1.card = 3 := (congrArg Finset.card (rays_eq F)).symm.trans hF
    refine (Finset.sum_congr (rays_eq F) fun _ _ => rfl).trans ?_
    obtain ⟨a, b, c, e, ab, ac, bc, h⟩ := t4 F.1 (three F hF')
    change ∑ v ∈ F.1, del x O v = 2
    rw [e, Finset.sum_insert (by simp [ab, ac]), Finset.sum_pair bc]
    omega
  · intro v F G hv h1 h2 h1' h2'
    have h1' := three F ((congrArg Finset.card (rays_eq F)).symm.trans h1')
    have h2' := three G ((congrArg Finset.card (rays_eq G)).symm.trans h2')
    by_contra hne
    have : 2 ≤ multiplicity x v := by
      refine Finset.one_lt_card.2 ⟨F.1, ?_, G.1, ?_, fun e => hne (Subtype.ext e)⟩
      exacts [Finset.mem_filter.2 ⟨mem_cliqueFinset_iff.2 h1', h1⟩, Finset.mem_filter.2 ⟨mem_cliqueFinset_iff.2 h2', h2⟩]
    exact absurd (t3 v this) (Nat.pos_iff_ne_zero.1 hv)

/-! ### The theorem -/

/-- **At least four trees**, for every valuation ring and every choice of the kept incidences.  No outside result is used: the bound on `E`, and for 30
rays also `k_v ≤ 6`, are hypotheses on the system. -/
theorem four_trees (hx : IsKS x) (hc : Covered x) (hT : numBases x = 12)
    (hE : Fintype.card V = 29 ∧ 26 ≤ numExtra x ∨ Fintype.card V = 30 ∧ 27 ≤ numExtra x ∧ ∀ v, numFrames x v ≤ 6)
    {K : V → Frame (orthGraph x) → Prop} (hK : Selection (fun v F => v ∈ F) (Integral x O) K) : 4 ≤ trees K := by
  by_contra hn
  have h3 : trees K = 3 := by have := ks_three_trees hx hK; omega
  have hE' : Fintype.card V = 29 ∧ 26 ≤ numExtra x ∨ Fintype.card V = 30 ∧ 27 ≤ numExtra x := hE.imp_right fun h => ⟨h.1, h.2.1⟩
  obtain ⟨hD, e, S, T⟩ := tight hx hc hT hE' hK h3
  have hF := (frames_count (x := x)).1
  have hD : ∑ v, delta (fun v (F : Frame (orthGraph x)) => v ∈ F) (Integral x O) v = 24 := hD
  rcases hE with ⟨n, -⟩ | ⟨n, -, k⟩
  · obtain ⟨a, s, h1, h2, h3⟩ := T.count ⟨K, hK⟩ (k := 5) (frames_le_seven hx (by omega) hc hT) (by omega)
    omega
  · obtain ⟨a, s, h1, h2, h3⟩ := T.count ⟨K, hK⟩ (k := 4) k (by omega)
    omega

/-- **29 rays, each in a base, exactly twelve bases, no colouring: at least four trees**, if `TwentySix` (066f) holds. -/
theorem four_trees_29 (H : TwentySix) (hx : IsKS x) (hn : Fintype.card V = 29) (hc : Covered x) (hT : numBases x = 12)
    {K : V → Frame (orthGraph x) → Prop} (hK : Selection (fun v F => v ∈ F) (Integral x O) K) : 4 ≤ trees K :=
  four_trees hx hc hT (Or.inl ⟨hn, H V x hx hn hc hT⟩) hK

/-- **30 rays, each in a base, exactly twelve bases, no colouring: at least four trees**, if `TwentySeven` (056ay, 056w) and `EveryPlane` (057zh) hold,
for a family in which **no ray can be left out**.  `TwentySeven` is only stated for such families. -/
theorem four_trees_30_critical (H : TwentySeven) (H' : SixUntouched.EveryPlane) (hx : IsKS x) (hcr : ∀ v, Needed (orthGraph x) v)
    (hn : Fintype.card V = 30) (hc : Covered x) (hT : numBases x = 12) {K : V → Frame (orthGraph x) → Prop}
    (hK : Selection (fun v F => v ∈ F) (Integral x O) K) : 4 ≤ trees K :=
  four_trees hx hc hT (Or.inr ⟨hn, H V x hx hcr hn hT, frames_le_six H' hx hn.le hc hT⟩) hK

/-- The same **for every family of 30 rays**, if `TwelveBases` (056x) holds too: then no ray can be left out (`needed_of_twelve`). -/
theorem four_trees_30 (H₀ : TwelveBases) (H : TwentySeven) (H' : SixUntouched.EveryPlane) (hx : IsKS x)
    (hn : Fintype.card V = 30) (hc : Covered x) (hT : numBases x = 12) {K : V → Frame (orthGraph x) → Prop}
    (hK : Selection (fun v F => v ∈ F) (Integral x O) K) : 4 ≤ trees K :=
  four_trees_30_critical H H' hx (needed_of_twelve H₀ hx hn.le hc hT) hn hc hT hK

open Classical in
omit [Fintype V] in
/-- **Leaving out a ray that is in a base loses a base.**  So a smaller family never keeps "exactly twelve bases" if every ray is in one. -/
theorem fewer_bases [Fintype V] {q : V} (h : ∃ t : Finset V, (orthGraph x).IsNClique 3 t ∧ q ∈ t) :
    numBases (fun v : {v // v ≠ q} => x v.1) < numBases x := by
  obtain ⟨t, ht, hq⟩ := h
  rw [numBases_eq, numBases_eq, Nat.lt_iff_add_one_le, ← Finset.card_erase_add_one (mem_cliqueFinset_iff.2 ht)]
  refine Nat.add_le_add_right (Finset.card_le_card_of_injOn (fun s => s.map (Function.Embedding.subtype _)) (fun s hs => ?_)
    fun s _ s' _ e => Finset.map_injective _ e) 1
  have hs := mem_cliqueFinset_iff.1 (Finset.mem_coe.1 hs)
  refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => ?_, mem_cliqueFinset_iff.2 ⟨?_, by rw [Finset.card_map, hs.card_eq]⟩⟩)
  · rw [← e] at hq
    obtain ⟨u, -, hu⟩ := Finset.mem_map.1 hq
    exact u.2 hu
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
    exact ⟨hab, (hs.isClique ha' hb' fun e => hab (e ▸ rfl)).2⟩

/-! ### The number of turns -/

/-- **At least `28 + E - n` integral turns, without a cycle of comparisons at any one pivot**, wherever there are at least four trees. -/
theorem count_of_four (hx : IsRays x) (hT : numBases x = 12) (O : ValuationSubring ℝ)
    (h : ∀ K, Selection (fun v (F : Frame (orthGraph x)) => v ∈ F) (Integral x O) K → 4 ≤ trees K) :
    ∃ Q ⊆ integralTurns x O, NoCycles Q ∧ 28 + numExtra x ≤ Q.card + Fintype.card V := by
  obtain ⟨K, hK⟩ := exists_kept hx O
  obtain ⟨Q, h1, h2, h3⟩ := independent_turns hx O
  have := formula_one hx hK
  have := h K hK
  exact ⟨Q, h1, h3, by omega⟩

/-- **29 rays: at least `E - 1 ≥ 25` integral turns** at every valuation ring (so 26 if `E ≥ 27` and 27 if `E ≥ 28`). -/
theorem turns_29 (H : TwentySix) (hx : IsKS x) (hn : Fintype.card V = 29) (hc : Covered x) (hT : numBases x = 12) (O : ValuationSubring ℝ) :
    ∃ Q ⊆ integralTurns x O, NoCycles Q ∧ numExtra x ≤ Q.card + 1 ∧ 25 ≤ Q.card := by
  obtain ⟨Q, h1, h2, h3⟩ := count_of_four ⟨hx.ne_zero, hx.not_parallel⟩ hT O fun K hK => four_trees_29 H hx hn hc hT hK
  have := H V x hx hn hc hT
  exact ⟨Q, h1, h2, by omega, by omega⟩

/-- **30 rays: at least `E - 2 ≥ 25` integral turns** at every valuation ring. -/
theorem turns_30 (H₀ : TwelveBases) (H : TwentySeven) (H' : SixUntouched.EveryPlane) (hx : IsKS x) (hn : Fintype.card V = 30) (hc : Covered x)
    (hT : numBases x = 12) (O : ValuationSubring ℝ) : ∃ Q ⊆ integralTurns x O, NoCycles Q ∧ numExtra x ≤ Q.card + 2 ∧ 25 ≤ Q.card := by
  obtain ⟨Q, h1, h2, h3⟩ := count_of_four ⟨hx.ne_zero, hx.not_parallel⟩ hT O fun K hK => four_trees_30 H₀ H H' hx hn hc hT hK
  have := H V x hx (needed_of_twelve H₀ hx hn.le hc hT) hn hT
  exact ⟨Q, h1, h2, by omega, by omega⟩

/-- **At least 25 turns are no rational multiples of `π`**, without a cycle of comparisons at any one pivot: 29 or 30 rays, each in a base, exactly twelve
bases, no colouring.  No valuation is mentioned; one over 2 exists. -/
theorem irrational_turns (H₀ : TwelveBases) (H₁ : TwentySix) (H₂ : TwentySeven) (H₃ : SixUntouched.EveryPlane) (hx : IsKS x)
    (hn : Fintype.card V = 29 ∨ Fintype.card V = 30) (hc : Covered x) (hT : numBases x = 12) :
    ∃ Q : Finset (V × Sym2 (Frame (orthGraph x))), NoCycles Q ∧ 25 ≤ Q.card ∧ 28 + numExtra x ≤ Q.card + Fintype.card V ∧
      ∀ q ∈ Q, ∃ F G, F ≠ G ∧ q.2 = s(F, G) ∧ q.1 ∈ F ∧ q.1 ∈ G ∧ ∀ a ∈ F, a ≠ q.1 → ∀ b ∈ G, b ≠ q.1 →
        ¬RationalAngle (InnerProductGeometry.angle (x a) (x b)) := by
  classical
  obtain ⟨O, hO⟩ := exists_overTwo
  obtain ⟨Q, h1, h2, h3, h4⟩ : ∃ Q ⊆ integralTurns x O, NoCycles Q ∧ 25 ≤ Q.card ∧ 28 + numExtra x ≤ Q.card + Fintype.card V := by
    rcases hn with hn | hn
    · obtain ⟨Q, h1, h2, h3, h4⟩ := turns_29 H₁ hx hn hc hT O
      exact ⟨Q, h1, h2, h4, by omega⟩
    · obtain ⟨Q, h1, h2, h3, h4⟩ := turns_30 H₀ H₂ H₃ hx hn hc hT O
      exact ⟨Q, h1, h2, h4, by omega⟩
  refine ⟨Q, h2, h3, h4, fun q hq => ?_⟩
  obtain ⟨F, G, hne, e, h⟩ := (Finset.mem_filter.1 (h1 hq)).2
  exact ⟨F, G, hne, e, h.1, h.2.1, fun a ha hav b hb hbv => turn_irrational ⟨hx.ne_zero, hx.not_parallel⟩ hO hne h ha hav hb hbv⟩

/-- The hypotheses `TwelveBases` and `EveryPlane` from the searches named in the library `SixUntouched`. -/
theorem from_searches (S : SixUntouched.SixSearch) (A : SixUntouched.Earlier) : TwelveBases ∧ SixUntouched.EveryPlane := by
  refine ⟨fun V _ x hx hn => ?_, SixUntouched.everyPlane S A⟩
  classical
  have := A.twelve x hx hn
  rw [numBases_eq]
  unfold EndPrices.bases at this
  convert this

end FourTrees
