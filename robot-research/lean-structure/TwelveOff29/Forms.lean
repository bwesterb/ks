import TwelveOff29.StatementForms
import TwelveOff29.Main
import RootedFrames.Forms

/-!
# The theorem from the searches of single forms

`covered_comp`, `load_comp`: other names of the rays; `labels_of`, `further_of`: the systems of a line satisfy the further conditions; `line_falls`: the two hypotheses of a line exclude it; `line45`: line 45 without a
search; **`at_least_13_forms`**.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open TwoThreefold CommonMate
open OrdinaryMatching (Covered)
open RootedFrames (basesOf trio Side Complete FormExcluded Exact Coloured IsSymm)
open OrdinaryInteriors (line count)
open SixResidual (OnLine)

namespace TwelveOff29

open Place

/-! ### 1. Other names of the rays -/

section
variable {V W : Type} [Fintype V] [Fintype W] (e : W ≃ V) {x : V → E}

theorem adj_comp (v w : W) : (orthGraph (x ∘ e)).Adj v w ↔ (orthGraph x).Adj (e v) (e w) := ⟨fun h => ⟨fun k => h.1 (e.injective k), h.2⟩, fun h => ⟨fun k => h.1 (congrArg e k), h.2⟩⟩

theorem base_comp (t : Finset W) : t ∈ bases (orthGraph (x ∘ e)) ↔ t.map e.toEmbedding ∈ bases (orthGraph x) := by
  rw [mem_bases, mem_bases, Finset.card_map]
  refine and_congr_left fun _ => ⟨fun h a ha b hb n => ?_, fun h a ha b hb n => ?_⟩
  · obtain ⟨a, ma, rfl⟩ := Finset.mem_map.1 ha; obtain ⟨b, mb, rfl⟩ := Finset.mem_map.1 hb
    exact (adj_comp e a b).1 (h a ma b mb fun k => n (by rw [k]))
  · exact (adj_comp e a b).2 (h _ (Finset.mem_map_of_mem _ ha) _ (Finset.mem_map_of_mem _ hb) fun k => n (e.injective k))

theorem map_back (t : Finset V) : (t.map e.symm.toEmbedding).map e.toEmbedding = t := by ext v; simp

theorem mul_comp (v : W) : mul (orthGraph (x ∘ e)) v = mul (orthGraph x) (e v) := by
  refine Finset.card_bij (fun t _ => t.map e.toEmbedding) (fun t ht => ?_) (fun t _ t' _ h => Finset.map_injective _ h) fun t ht => ?_
  · obtain ⟨a, b⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨(base_comp e t).1 a, Finset.mem_map_of_mem e.toEmbedding b⟩
  · obtain ⟨a, b⟩ := Finset.mem_filter.1 ht
    refine ⟨t.map e.symm.toEmbedding, Finset.mem_filter.2 ⟨(base_comp e _).2 (by rw [map_back]; exact a), ?_⟩, map_back e t⟩
    exact Finset.mem_map.2 ⟨e v, b, by simp⟩

theorem together_comp (v w : W) : Together (orthGraph (x ∘ e)) v w ↔ Together (orthGraph x) (e v) (e w) := by
  constructor
  · rintro ⟨t, ht, a, b⟩
    exact ⟨_, (base_comp e t).1 ht, Finset.mem_map_of_mem e.toEmbedding a, Finset.mem_map_of_mem e.toEmbedding b⟩
  · rintro ⟨t, ht, a, b⟩
    exact ⟨t.map e.symm.toEmbedding, (base_comp e _).2 (by rw [map_back]; exact ht), Finset.mem_map.2 ⟨e v, a, by simp⟩, Finset.mem_map.2 ⟨e w, b, by simp⟩⟩

theorem load_comp (v : W) : load (orthGraph (x ∘ e)) v = load (orthGraph x) (e v) := by
  unfold load
  refine Finset.sum_equiv e (fun w => ?_) fun w _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact adj_comp e v w
  · unfold cost; rw [mul_comp]; exact if_congr (together_comp e v w) rfl rfl

theorem covered_comp (S : Covered x) : Covered (x ∘ e) where
  ks := by
    refine ⟨fun v => S.ks.ne_zero _, fun v w n => S.ks.not_parallel _ _ fun k => n (e.injective k), fun c hc => ?_⟩
    obtain ⟨u, v, w, uv, uw, vw, h1, h2, h3, a, b, d⟩ := S.ks.uncolourable {z | e.symm z ∈ c} fun v hv w hw n => by
      have := hc _ hv _ hw fun k => n (e.symm.injective k)
      simpa using this
    exact ⟨e.symm u, e.symm v, e.symm w, fun k => uv (e.symm.injective k), fun k => uw (e.symm.injective k), fun k => vw (e.symm.injective k), by simpa using h1, by simpa using h2, by simpa using h3, a, b, d⟩
  order := by rw [Fintype.card_congr e]; exact S.order
  twelve := by
    rw [← S.twelve]
    refine Finset.card_bij (fun t _ => t.map e.toEmbedding) (fun t ht => (base_comp e t).1 ht) (fun t _ t' _ h => Finset.map_injective _ h) fun t ht => ⟨t.map e.symm.toEmbedding, (base_comp e _).2 (by rw [map_back]; exact ht), map_back e t⟩
  cover v := by
    obtain ⟨t, ht, a⟩ := S.cover (e v)
    exact ⟨t.map e.symm.toEmbedding, (base_comp e _).2 (by rw [map_back]; exact ht), Finset.mem_map.2 ⟨e v, a, by simp⟩⟩

end

theorem mem_sides {V : Type} [Fintype V] {G : SimpleGraph V} {place : V → Place} {p : Fin 3 → V} {j : Fin 3} {t : Finset V} :
    t ∈ sides G place p j ↔ t ∈ bases G ∧ (∀ k, p k ∉ t) ∧ ∃ v ∈ t, ∃ s, place v = plane j s := by unfold sides; rw [Finset.mem_filter]

/-! ### 2. The systems of one line -/

variable {i : ℕ} {y : Fin 29 → E}

theorem bases_eq (ex : Exact y (triples i)) : bases (orthGraph y) = basesOf (triples i) := by
  ext t; rw [← ex t]; exact SixUntouched.mem_clique

theorem basesOf_line (hi : i ∈ List.range' 1 53) : basesOf (triples i) = (line i).toFinset := by rw [← triples_line i]; rfl

theorem mem_line (hi : i ∈ List.range' 1 53) (ex : Exact y (triples i)) {t : Finset (Fin 29)} : t ∈ bases (orthGraph y) ↔ t ∈ line i := by rw [bases_eq ex, basesOf_line hi, List.mem_toFinset]

theorem mul_line (hi : i ∈ List.range' 1 53) (ex : Exact y (triples i)) (v : Fin 29) : mul (orthGraph y) v = count (line i) v := by
  have nd := (line_shape i hi).1
  unfold mul SixResidual.times
  rw [bases_eq ex, basesOf_line hi]
  trans ((line i).filter fun t => decide (v ∈ t)).toFinset.card
  · congr 1; ext s; simp
  · rw [List.toFinset_card_of_nodup (nd.filter _)]; rfl

/-- The class of systems of the line: covered, and the frame has the largest sum of `k` among its images under the symmetries of the list. -/
def Best (i : ℕ) (y : Fin 29 → E) : Prop := Covered y ∧ ∀ σ, Preserves i σ → ∑ j, load (orthGraph y) (σ (frame i j)) ≤ ∑ j, load (orthGraph y) (frame i j)

theorem best_comp {σ : Equiv.Perm (Fin 29)} {ρ : Equiv.Perm (Fin 3)} (s : IsSymm (frame i) (triples i) σ ρ) (h : Best i y) : Best i (y ∘ σ) := by
  refine ⟨covered_comp σ h.1, fun τ hτ => ?_⟩
  have e : ∑ j, load (orthGraph y) (frame i j) = ∑ j, load (orthGraph (y ∘ σ)) (frame i j) := by
    rw [← Equiv.sum_comp ρ fun j => load (orthGraph (y ∘ σ)) (frame i j)]
    exact Finset.sum_congr rfl fun j _ => by rw [load_comp, s.frame]
  rw [← e]
  refine le_trans (le_of_eq ?_) (h.2 (τ.trans σ) fun t ht => ?_)
  · exact Finset.sum_congr rfl fun j _ => load_comp σ _
  · have := s.bases _ (hτ t ht)
    rw [Finset.map_map] at this; exact this

/-- A system of the line in which the frame is best: other names by a symmetry of the list. -/
theorem exists_best (S : Covered y) (ex : Exact y (triples i)) : ∃ z : Fin 29 → E, Best i z ∧ Exact z (triples i) := by
  obtain ⟨τ, hτ, best⟩ := Finset.exists_max_image (Finset.univ.filter fun σ => Preserves i σ) (fun σ => ∑ j, load (orthGraph y) (σ (frame i j)))
    ⟨Equiv.refl _, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun t ht => by rw [Equiv.refl_toEmbedding, Finset.map_refl]; exact ht⟩⟩
  have pτ := (Finset.mem_filter.1 hτ).2
  refine ⟨y ∘ τ, ⟨covered_comp τ S, fun σ hσ => ?_⟩, ?_⟩
  · have := best (σ.trans τ) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun t ht => by
      have := pτ _ (hσ t ht)
      rw [Finset.map_map] at this; exact this⟩)
    rw [Finset.sum_congr rfl fun j _ => load_comp τ _, Finset.sum_congr rfl fun j _ => load_comp τ _]
    exact this
  · intro t
    rw [RootedFrames.clique_map, ex]
    have inj : Function.Injective fun t : Finset (Fin 29) => t.map τ.toEmbedding := Finset.map_injective _
    have e : (basesOf (triples i)).image (fun t => t.map τ.toEmbedding) = basesOf (triples i) :=
      Finset.eq_of_subset_of_card_le (fun u hu => by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu; exact pτ w hw) (by rw [Finset.card_image_of_injective _ inj])
    refine ⟨fun h => ?_, pτ t⟩
    rw [← e] at h
    obtain ⟨u, hu, k⟩ := Finset.mem_image.1 h
    exact inj k ▸ hu

section
variable (A : Earlier) (hi : i ∈ searched) (S : Covered y) (ex : Exact y (triples i)) {e : Fin 3 → E} (he : Orthonormal ℝ e) (hF : ∀ j, OnLine y (e j) (frame i j))
include A hi S ex he hF

theorem rules_line : Rules (orthGraph y) (placeOf y e) (frame i) (logOf y e) ∧ Fifteen (placeOf y e) := by
  obtain ⟨h53, m, -, -, -, c0, c1, c2⟩ := frame_shape i hi
  have eF : frame i = ![frame i 0, frame i 1, frame i 2] := by funext j; fin_cases j <;> rfl
  have h := rules_at A S (a := frame i 0) (b := frame i 1) (c := frame i 2) (by have := (mem_line h53 ex).2 m; convert this) (by rw [mul_line h53 ex, c0]) (by rw [mul_line h53 ex, c1]) (by rw [mul_line h53 ex, c2]) he
    (by rw [← eF]; exact hF)
  rw [← eF] at h; exact h

/-- **The systems of the line satisfy `K`.** -/
theorem labels_of : Labels i (placeOf y e) := by
  have h53 := (frame_shape i hi).1
  obtain ⟨-, -, -, -, -, c0, c1, c2⟩ := frame_shape i hi
  have R := (rules_line A hi S ex he hF).1
  have P := R.placed
  refine ⟨fun j => ?_, fun j h s j2 hh fr => ?_⟩
  · have eq : sideBases i (placeOf y e) j = sides (orthGraph y) (placeOf y e) (frame i) j := by
      ext t
      rw [mem_sides, bases_eq ex]
      unfold sideBases
      rw [Finset.mem_filter]
      refine and_congr_right fun _ => and_congr_left fun _ => ⟨fun h k hk => h _ hk k ((P.axis_iff k _).2 rfl), fun h v hv k hk => h k ?_⟩
      rw [← (P.axis_iff k v).1 hk]; exact hv
    rw [eq]; exact R.sides_one_three j
  · have a : (orthGraph y).Adj (frame i j) h := (P.axis_adj j h).2 (Or.inr ⟨s, hh⟩)
    have n : ¬Together (orthGraph y) (frame i j) h := by
      rintro ⟨t, ht, a, b⟩; rw [bases_eq ex] at ht; exact fr t ht a b
    have m2 : mul (orthGraph y) (frame i j) = 2 := by
      rw [mul_line h53 ex]
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      exacts [c0, c1]
    have := A.private_end y S _ _ ⟨a, n⟩ m2
    have := flat_mul A.basic S h
    rw [← mul_line h53 ex]; omega

/-- **They satisfy `R`.** -/
theorem further_of (b : ∀ σ, Preserves i σ → ∑ j, load (orthGraph y) (σ (frame i j)) ≤ ∑ j, load (orthGraph y) (frame i j)) : Further i (orthGraph y) (placeOf y e) (logOf y e) := by
  have R := rules_line A hi S ex he hF
  have N := A.private_end y S
  exact ⟨R.1, fun _ => ⟨N, R.2⟩, fun _ => ⟨N, ⟨fun T a b c => (matching_rows S.ks S.twelve N a b c).1, fun T a b c => (matching_rows S.ks S.twelve N a b c).2⟩, b⟩⟩

end

/-- **The two hypotheses of a line exclude it.** -/
theorem line_falls (A : Earlier) (hi : i ∈ searched) {C : Set (Fin 29 → Place)} (H : LineForms i C) (S₀ : Covered y) (ex₀ : Exact y (triples i)) : False := by
  obtain ⟨y, hB, ex⟩ := exists_best S₀ ex₀
  have S := hB.1
  obtain ⟨h53, m, n01, n02, n12, -⟩ := frame_shape i hi
  have hx : Cutting.IsRays y := ⟨S.ks.ne_zero, S.ks.not_parallel⟩
  have hU : ¬Coloured y (basesOf (triples i)) := RootedFrames.not_coloured.2 (by rw [← bases_eq ex]; exact unc S.ks)
  have mF : ∀ j, frame i j ∈ ({frame i 0, frame i 1, frame i 2} : Finset (Fin 29)) := fun j => by fin_cases j <;> simp
  have inj : Function.Injective (frame i) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact absurd h n01
      | exact absurd h n02
      | exact absurd h n12
      | exact absurd h.symm n01
      | exact absurd h.symm n02
      | exact absurd h.symm n12
  have o : ∀ i' j', i' ≠ j' → ⟪y (frame i i'), y (frame i j')⟫_ℝ = 0 := fun i' j' ij => ((mem_bases.1 ((mem_line h53 ex).2 m)).1 _ (mF i') _ (mF j') fun h => ij (inj h)).2
  obtain ⟨e, he, l, p⟩ := RootedFrames.exists_passes hx (fun t ht => (ex t).2 ht) hU o
  obtain ⟨σ, ρ, r, s, k⟩ := H.complete _ p (labels_of A hi S ex he l)
  obtain ⟨e', he', l', k'⟩ := RootedFrames.act_frame hx.ne_zero he σ ρ r l s.frame
  have B := best_comp s hB
  have ex' := ex.comp s
  have hx' : Cutting.IsRays (y ∘ σ) := ⟨B.1.ks.ne_zero, B.1.ks.not_parallel⟩
  exact H.excluded _ (k' ▸ k) _ _ (placed_of hx' he' l') ex' (further_of A hi B.1 ex' he' l' B.2) (by rw [← bases_eq ex']; exact unc B.1.ks)

/-- **Line 45 without a search.** -/
theorem line45 (A : Earlier) (S : Covered y) (ex : Exact y (triples 45)) : False := by
  have h53 : 45 ∈ List.range' 1 53 := by decide
  obtain ⟨c, h2, ap⟩ := six_shape
  have := no_perfect S.ks S.twelve (A.private_end y S) (S := six45) (fun v hv => by rw [mul_line h53 ex]; exact h2 v hv) fun v hv w hw n ⟨t, ht, a, b⟩ => n (ap t ((mem_line h53 ex).1 ht) v hv w hw a b)
  omega

/-! ### 3. The theorem -/

/-- A covered system with twelve bases is, up to names, one of the 53 lines, if their list is complete. -/
theorem exists_line (A : Earlier) (C : OrdinaryInteriors.ListComplete) {V : Type} [Fintype V] {x : V → E} (S : Covered x) : ∃ i ∈ List.range' 1 53, ∃ y : Fin 29 → E, Covered y ∧ Exact y (triples i) := by
  have sq := noSquare S.ks
  have flat := flat_mul A.basic S
  obtain ⟨L, hL, e, he⟩ := C (bases (orthGraph x)) S.order S.twelve ⟨fun t ht => (mem_bases.1 ht).2, fun s hs t ht n u v us ut vs vt => by
    by_contra q; exact n (base_eq sq hs ht q us vs ut vt)⟩ flat (graph_rings A S)
  obtain ⟨k, hk, hkL⟩ := List.mem_iff_getElem.1 hL
  have k53 : k < 53 := by rw [← OrdinaryInteriors.flat12_length]; exact hk
  have h53 : k + 1 ∈ List.range' 1 53 := by rw [List.mem_range'_1]; omega
  obtain rfl : L = line (k + 1) := by unfold line; rw [Nat.add_sub_cancel, List.getD_eq_getElem]; exact hkL.symm
  let g : Fin 29 ≃ V := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card _).2 ⟨e.injective, by rw [Fintype.card_fin, S.order]⟩)
  refine ⟨k + 1, h53, x ∘ g, covered_comp g S, fun t => ?_⟩
  have ge : g.toEmbedding = e := by ext v; rfl
  rw [← SixUntouched.mem_clique, base_comp, ge, he, basesOf_line h53]
  constructor
  · intro h
    obtain ⟨u, hu, k⟩ := Finset.mem_map.1 h
    have : u = t := Finset.map_injective e k
    rw [← this]; convert hu
  · intro h
    refine Finset.mem_map.2 ⟨t, ?_, rfl⟩
    convert h

/-- **THEOREM (087f) from the searches of single forms**: the completeness of the list of 53 lines, the two searches for a base of three ordinary rays, and for each of the sixteen other lines a complete list `C i` of start
forms, each excluded by the search. -/
theorem at_least_13_forms (A : Earlier) (s3 : NoStar 3) (s4 : NoStarTight 4) (LC : OrdinaryInteriors.ListComplete) (C : ℕ → Set (Fin 29 → Place)) (H : ∀ i ∈ searched, LineForms i (C i)) : AtLeast13 := by
  intro V _ x hx hn cov
  have h : 12 ≤ (bases (orthGraph x)).card := A.basic.twelve x hx (by rw [hn]; norm_num)
  by_contra k
  obtain ⟨i, hi, y, S, ex⟩ := exists_line A LC (x := x) ⟨hx, hn, by omega, cov⟩
  rcases line_kinds i hi with h | rfl | ⟨t, ht, two⟩
  · exact line_falls A h (H i h) S ex
  · exact line45 A S ex
  · exact no_star A s3 s4 S ((mem_line hi ex).2 ht) fun v hv => by rw [mul_line hi ex]; exact two v hv

end TwelveOff29
