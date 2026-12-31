import SmallestTwoFailures.Families
import OneCopy.Main

/-!
# Two disjoint copies in the position `Y`, `R Y`: 30 and 31 rays (049zzj, sections 2 and 4)

`Placed`: a covered family that contains both copies, and in which a further ray touches at most one of the four bodies.  `Placed.thirty`: at least 30 rays; with 30 it is one of the families.
`Placed.more`: with 31 rays, three rays have degree two.  The text distinguishes in the last case whether a ray of the pair touches the thirteen or a new ray; only the second case is needed: if neither ray touches
a new ray, then the three single new rays have degree two.
-/

open scoped Classical InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open BalancedCuts OneCopy

namespace SmallestTwoFailures

variable {g U V : E ≃ₗᵢ[ℝ] E} {s : Bool} {X : Finset Ray}

/-- The ray of the body `i`. -/
noncomputable def bod (g : E ≃ₗᵢ[ℝ] E) (s : Bool) (i : Fin 4) : Ray := pt g (body s i)
/-- The candidate. -/
noncomputable def can (g : E ≃ₗᵢ[ℝ] E) (s : Bool) (i : Fin 4) (j : Fin 3) : Ray := pt g (cand s i j)

theorem good_body (i : Fin 4) : Good (body s i) := good_UT (body_mem s i)
theorem bod_mem (i : Fin 4) : bod g s i ∈ rays g (UT s) := mem_rays.2 ⟨_, body_mem s i, rfl⟩
theorem bod_inj : Function.Injective (bod g s) := fun i j e => by
  by_contra ij; exact body_apart s i j ij ((pt_eq (good_body i) (good_body j)).1 e)
theorem can_inj {i k : Fin 4} {j l : Fin 3} (e : can g s i j = can g s k l) : (i, j) = (k, l) := by
  by_contra ij; exact cand_apart s i j k l ij ((pt_eq (good_cand s i j) (good_cand s k l)).1 e)
theorem can_out (i : Fin 4) (j : Fin 3) : can g s i j ∉ rays g (UT s) := fun h => by
  obtain ⟨v, hv, e⟩ := mem_rays.1 h; exact cand_new s i j v hv ((pt_eq (good_UT hv) (good_cand s i j)).1 e)
theorem can_can (i k : Fin 4) (j l : Fin 3) : ¬Orth rep (can g s i j) (can g s k l) := fun h => cand_cand s i j k l ((orth_pt (good_cand s i j) (good_cand s k l)).1 h)

/-- A candidate has its body and one more neighbour in the copies. -/
theorem can_nb (i : Fin 4) (j : Fin 3) : ∃ w ∈ rays g (UT s), Base rep (can g s i j) (bod g s i) w ∧ ∀ u ∈ rays g (UT s), Orth rep (can g s i j) u → u = w ∨ u = bod g s i := by
  obtain ⟨w, hw, h1, h2, h3, -, h4⟩ := cand_nb s i j
  refine ⟨pt g w, mem_rays.2 ⟨w, hw, rfl⟩, ⟨(orth_pt (good_cand s i j) (good_body i)).2 h3, (orth_pt (good_cand s i j) (good_UT hw)).2 h2, (orth_pt (good_body i) (good_UT hw)).2 h1⟩, fun u hu o => ?_⟩
  obtain ⟨v, hv, rfl⟩ := mem_rays.1 hu
  rcases h4 v hv ((orth_pt (good_cand s i j) (good_UT hv)).1 o) with rfl | rfl
  exacts [Or.inl rfl, Or.inr rfl]

/-- A ray at a right angle to a body and to a neighbour of the body in the copies is a candidate. -/
theorem is_can {i : Fin 4} {a b : Ray} (B : Base rep (bod g s i) a b) (hb : b ∈ rays g (UT s)) : ∃ j, a = can g s i j := by
  obtain ⟨w, hw, rfl⟩ := mem_rays.1 hb
  obtain ⟨j, h1, h2⟩ := normals_body s i w hw ((orth_pt (good_body i) (good_UT hw)).1 B.2.1)
  exact ⟨j, normal_eq (perp_ne B.2.1) (orth_symm B.1) B.2.2 ((orth_pt (good_cand s i j) (good_body i)).2 h1) ((orth_pt (good_cand s i j) (good_UT hw)).2 h2)⟩

/-- A candidate that touches nothing outside the copies has degree two. -/
theorem can_two {i : Fin 4} {j : Fin 3} (hX : rays g (UT s) ⊆ X) (hc : can g s i j ∈ X) (h : ∀ r ∈ X, r ∉ rays g (UT s) → ¬Orth rep (can g s i j) r) : can g s i j ∈ degTwo X := by
  refine Finset.mem_filter.2 ⟨hc, ?_⟩
  rw [← cand_deg s i j, ← degree_list (g := g) (fun _ => good_UT) UT_apart (good_cand s i j), degree, degree]
  congr 1; ext r
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by_contra fun n => h r h1 n h2, h2⟩, fun ⟨h1, h2⟩ => ⟨hX h1, h2⟩⟩

/-- Three different members. -/
theorem three_le {S : Finset Ray} {a b d : Ray} (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) : 3 ≤ S.card := by
  rw [← Finset.card_eq_three.2 ⟨a, b, d, ab, ad, bd, rfl⟩]
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- **The position**: both copies in a covered family; a further ray touches at most one of the four bodies. -/
structure Placed (g : E ≃ₗᵢ[ℝ] E) (s : Bool) (X : Finset Ray) : Prop where
  sub : rays g (UT s) ⊆ X
  covered : AllCovered rep X
  one : ∀ r ∈ X, r ∉ rays g (UT s) → ∀ i k, Orth rep (bod g s i) r → Orth rep (bod g s k) r → i = k

theorem card_UT : (rays g (UT s)).card = 26 := by rw [card_rays (fun _ => good_UT) UT_apart]; cases s <;> rfl

namespace Placed
variable (h : Placed g s X)
include h

/-- Each body has a base with a further ray. -/
theorem out (i : Fin 4) : ∃ a ∈ X, a ∉ rays g (UT s) ∧ ∃ b ∈ X, Base rep (bod g s i) a b := by
  obtain ⟨a, ha, b, hb, B⟩ := h.covered _ (h.sub (bod_mem i))
  by_cases k : a ∈ rays g (UT s)
  · by_cases k' : b ∈ rays g (UT s)
    · exact absurd ((covered_list (fun _ => good_UT) (good_body i)).1 ⟨a, k, b, k', B⟩) (unbased s i)
    · exact ⟨b, hb, k', a, ha, B.swap⟩
  · exact ⟨a, ha, k, b, hb, B⟩

theorem rest_card : (X \ rays g (UT s)).card + 26 = X.card := by
  rw [← card_UT (g := g) (s := s)]; exact Finset.card_sdiff_add_card_eq_card h.sub

/-- Different further rays for the four bodies. -/
theorem inj {a : Fin 4 → Ray} (h1 : ∀ i, a i ∈ X ∧ a i ∉ rays g (UT s)) (h2 : ∀ i, Orth rep (bod g s i) (a i)) : Function.Injective a := fun i k e =>
  h.one (a i) (h1 i).1 (h1 i).2 i k (h2 i) (by rw [e]; exact h2 k)

theorem family_sub {c : Fin 4 → Fin 3} (hc : ∀ i, can g s i (c i) ∈ X) : rays g (family s c) ⊆ X := by
  rw [family_eq, rays_append]
  refine Finset.union_subset h.sub fun p hp => ?_
  obtain ⟨v, hv, rfl⟩ := mem_rays.1 hp; obtain ⟨i, rfl⟩ := mem_newL.1 hv; exact hc i

/-- **At least thirty; with thirty, one of the families.** -/
theorem thirty : 30 ≤ X.card ∧ (X.card = 30 → ∃ c, X = rays g (family s c)) := by
  choose a a1 a2 b b1 B using h.out
  have ai := h.inj (fun i => ⟨a1 i, a2 i⟩) fun i => (B i).1
  have im : Finset.univ.image a ⊆ X \ rays g (UT s) := fun r hr => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr; exact Finset.mem_sdiff.2 ⟨a1 i, a2 i⟩
  have ic : (Finset.univ.image a).card = 4 := by rw [Finset.card_image_of_injective _ ai]; rfl
  have r := h.rest_card
  have le := Finset.card_le_card im
  refine ⟨by omega, fun e => ?_⟩
  have im := Finset.eq_of_subset_of_card_le im (by omega)
  have old : ∀ i, b i ∈ rays g (UT s) := fun i => by
    by_contra n
    have : b i ∈ Finset.univ.image a := by rw [im]; exact Finset.mem_sdiff.2 ⟨b1 i, n⟩
    obtain ⟨k, -, q⟩ := Finset.mem_image.1 this
    have := h.one (b i) (b1 i) n i k (B i).2.1 (by rw [← q]; exact (B k).1)
    subst this
    exact perp_ne (B i).2.2 q
  choose c hc using fun i => is_can (B i) (old i)
  refine ⟨c, (Finset.eq_of_subset_of_card_le (h.family_sub fun i => hc i ▸ a1 i) ?_).symm⟩
  rw [e, (families g s c).1]

/-- **With 31 rays three have degree two.** -/
theorem more (e : X.card = 31) : 3 ≤ (degTwo X).card := by
  have r := h.rest_card
  by_cases single : ∀ i, ∃ a ∈ X, a ∉ rays g (UT s) ∧ ∃ b ∈ rays g (UT s), Base rep (bod g s i) a b
  · -- a family of thirty and one more ray
    choose a a1 a2 b b1 B using single
    choose c hc using fun i => is_can (B i) (b1 i)
    have cX : ∀ i, can g s i (c i) ∈ X := fun i => hc i ▸ a1 i
    have fs := h.family_sub cX
    have fc := (families g s c).1
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (show (X \ rays g (family s c)).card = 1 by have := Finset.card_sdiff_add_card_eq_card fs; rw [fc, e] at this; omega)
    obtain ⟨zX, zF⟩ := Finset.mem_sdiff.1 (hz ▸ Finset.mem_singleton_self z)
    have fam : ∀ p ∈ X, p ≠ z → p ∈ rays g (UT s) ∨ ∃ i, p = can g s i (c i) := fun p hp n => by
      have : p ∈ rays g (family s c) := by_contra fun k => n (Finset.mem_singleton.1 (hz ▸ Finset.mem_sdiff.2 ⟨hp, k⟩))
      rw [family_eq, rays_append] at this
      refine (Finset.mem_union.1 this).imp_right fun k => ?_
      obtain ⟨v, hv, rfl⟩ := mem_rays.1 k; obtain ⟨i, rfl⟩ := mem_newL.1 hv; exact ⟨i, rfl⟩
    have zU : z ∉ rays g (UT s) := fun k => zF (by rw [family_eq, rays_append]; exact Finset.mem_union_left _ k)
    -- no base of z contains a new ray
    have no : ∀ i, ∀ b ∈ X, b ≠ z → ¬Base rep z (can g s i (c i)) b := fun i b hb bz B => by
      rcases fam b hb bz with k | ⟨k, rfl⟩
      · obtain ⟨w, hw, B', all⟩ := can_nb (g := g) (s := s) i (c i)
        rcases all b k B.2.2 with rfl | rfl
        · exact zU (normal_eq (perp_ne B.2.2) B.1 B.2.1 (orth_symm B'.1) B'.2.2 ▸ bod_mem i)
        · exact zU (normal_eq (perp_ne B.2.2) B.1 B.2.1 (orth_symm B'.2.1) (orth_symm B'.2.2) ▸ hw)
      · exact can_can _ _ _ _ B.2.2
    have free : ∀ i, ¬Orth rep (can g s i (c i)) z := by
      obtain ⟨p, hp, q, hq, B⟩ := h.covered z zX
      have pz := (perp_ne B.1).symm; have qz := (perp_ne B.2.1).symm
      rcases fam p hp pz with k | ⟨i, rfl⟩
      · rcases fam q hq qz with k' | ⟨i, rfl⟩
        · obtain ⟨v, hv, rfl⟩ := mem_rays.1 k; obtain ⟨w, hw, rfl⟩ := mem_rays.1 k'
          obtain ⟨gd, cl⟩ := closure_cand s v hv w hw ((orth_pt (good_UT hv) (good_UT hw)).1 B.2.2)
          have ez := normal_pt (good_UT hv) (good_UT hw) gd B.1 B.2.1
          rcases cl with ⟨u, hu, e⟩ | n
          · exact absurd (by rw [ez, (pt_eq gd (good_UT hu)).2 e]; exact mem_rays.2 ⟨u, hu, rfl⟩) zU
          · exact fun i o => n i (c i) ((orth_pt gd (good_cand s i _)).1 (ez ▸ orth_symm o))
        · exact absurd B.swap (no i p hp pz)
      · exact absurd B (no i q hq qz)
    have two : ∀ i, can g s i (c i) ∈ degTwo X := fun i => can_two h.sub (cX i) fun p hp n o => by
      by_cases pz : p = z
      · exact free i (pz ▸ o)
      · rcases fam p hp pz with k | ⟨k, rfl⟩
        exacts [n k, can_can _ _ _ _ o]
    have ne : ∀ i k, i ≠ k → can g s i (c i) ≠ can g s k (c k) := fun i k ik e => ik (congrArg Prod.fst (can_inj e))
    exact three_le (two 0) (two 1) (two 2) (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
  · -- a pair x, y at the body i
    push Not at single
    obtain ⟨i, hi⟩ := single
    choose a a1 a2 b b1 B using h.out
    have yU : b i ∉ rays g (UT s) := fun k => hi _ (a1 i) (a2 i) _ k (B i)
    have ai := h.inj (fun i => ⟨a1 i, a2 i⟩) fun i => (B i).1
    have bn : b i ∉ Finset.univ.image a := fun k => by
      obtain ⟨k, -, q⟩ := Finset.mem_image.1 k
      have := h.one (b i) (b1 i) yU i k (B i).2.1 (by rw [← q]; exact (B k).1)
      subst this; exact perp_ne (B i).2.2 q
    have im : insert (b i) (Finset.univ.image a) = X \ rays g (UT s) := Finset.eq_of_subset_of_card_le (fun r hr => by
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact Finset.mem_sdiff.2 ⟨b1 i, yU⟩
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hr; exact Finset.mem_sdiff.2 ⟨a1 k, a2 k⟩) (by
      rw [Finset.card_insert_of_notMem bn, Finset.card_image_of_injective _ ai, Finset.card_univ, Fintype.card_fin]; omega)
    have rest : ∀ p ∈ X, p ∉ rays g (UT s) → p = b i ∨ ∃ k, p = a k := fun p hp n => by
      have : p ∈ insert (b i) (Finset.univ.image a) := im ▸ Finset.mem_sdiff.2 ⟨hp, n⟩
      refine (Finset.mem_insert.1 this).imp_right fun k => ?_
      obtain ⟨k, -, q⟩ := Finset.mem_image.1 k; exact ⟨k, q.symm⟩
    have old : ∀ k, k ≠ i → b k ∈ rays g (UT s) := fun k ki => by
      by_contra n
      rcases rest _ (b1 k) n with q | ⟨l, q⟩
      · exact ki (h.one _ (b1 i) yU k i (q ▸ (B k).2.1) (B i).2.1)
      · have := h.one _ (a1 l) (a2 l) k l (q ▸ (B k).2.1) (B l).1
        subst this; exact perp_ne (B k).2.2 q.symm
    choose! c hc using fun k (ki : k ≠ i) => is_can (B k) (old k ki)
    obtain ⟨k1, k2, k3, d1, d2, d3, d12, d13, d23, all⟩ : ∃ k1 k2 k3 : Fin 4, k1 ≠ i ∧ k2 ≠ i ∧ k3 ≠ i ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3 ∧ ∀ k, k = i ∨ k = k1 ∨ k = k2 ∨ k = k3 := by clear * -; revert i; decide
    -- a new ray that neither x nor y touches has degree two
    have two : ∀ k, k ≠ i → ¬Orth rep (a k) (a i) → ¬Orth rep (a k) (b i) → a k ∈ degTwo X := fun k ki n1 n2 => by
      have m := a1 k
      rw [hc k ki] at n1 n2 m ⊢
      refine can_two h.sub m fun p hp n o => ?_
      rcases rest p hp n with rfl | ⟨l, rfl⟩
      · exact n2 o
      · by_cases li : l = i
        · subst li; exact n1 o
        · rw [hc l li] at o; exact can_can _ _ _ _ o
    -- the case of one contact, for either ray of the pair
    have key : ∀ x y, x ∈ X → y ∈ X → x ∉ rays g (UT s) → y ∉ rays g (UT s) → Base rep (bod g s i) x y → (∀ p ∈ X, p ∉ rays g (UT s) → p = x ∨ p = y ∨ ∃ k, k ≠ i ∧ p = a k) →
        (∀ k, k ≠ i → ¬Orth rep (a k) x → ¬Orth rep (a k) y → a k ∈ degTwo X) → ∀ k, k ≠ i → Orth rep (a k) x → 3 ≤ (degTwo X).card := by
      intro x y hx hy nx ny B' rest' two' k ki o
      obtain ⟨g1, g2, cs⟩ := pair_new s i k (c k) ki
      rw [hc k ki] at o
      have ex : x = pt g (cross (body s i) (cand s k (c k))) := normal_pt (good_body i) (good_cand s k _) g1 (orth_symm B'.1) (orth_symm o)
      have ey : y = pt g (cross (body s i) (cross (body s i) (cand s k (c k)))) := normal_pt (good_body i) g1 g2 (orth_symm B'.2.1) (ex ▸ orth_symm B'.2.2)
      have inU : ∀ {v}, Good v → InList (UT s) v → pt g v ∈ rays g (UT s) := fun gv ⟨u, hu, e⟩ => by rw [(pt_eq gv (good_UT hu)).2 e]; exact mem_rays.2 ⟨u, hu, rfl⟩
      rcases cs with n | n | ⟨n1, n2⟩
      · exact absurd (ex ▸ inU g1 n) nx
      · exact absurd (ey ▸ inU g2 n) ny
      have yc : ∀ l, l ≠ i → ¬Orth rep (a l) y := fun l li o' => by
        rw [hc l li, ey] at o'; exact (n1 l (c l) li).1 ((orth_pt g2 (good_cand s l _)).1 (orth_symm o'))
      have xc : ∀ l, l ≠ i → l ≠ k → ¬Orth rep (a l) x := fun l li lk o' => by
        rw [hc l li, ex] at o'; exact lk ((n1 l (c l) li).2 ((orth_pt g1 (good_cand s l _)).1 (orth_symm o'))).1
      have yt : y ∈ degTwo X := by
        refine Finset.mem_filter.2 ⟨hy, ?_⟩
        have : (X.filter fun q => Orth rep y q) = {bod g s i, x} := by
          ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hq, o'⟩
            by_cases qU : q ∈ rays g (UT s)
            · obtain ⟨u, hu, rfl⟩ := mem_rays.1 qU
              exact Or.inl (by rw [n2 u hu ((orth_pt g2 (good_UT hu)).1 (ey ▸ o'))]; rfl)
            · rcases rest' q hq qU with rfl | rfl | ⟨l, li, rfl⟩
              exacts [Or.inr rfl, absurd rfl (perp_ne o'), absurd (orth_symm o') (yc l li)]
          · rintro (rfl | rfl)
            exacts [⟨h.sub (bod_mem i), orth_symm B'.2.1⟩, ⟨hx, orth_symm B'.2.2⟩]
        rw [degree, this, Finset.card_pair (perp_ne B'.1)]
      obtain ⟨l, m, li, mi, lk, mk, lm⟩ : ∃ l m : Fin 4, l ≠ i ∧ m ≠ i ∧ l ≠ k ∧ m ≠ k ∧ l ≠ m := by clear * - ki; revert i k; decide
      have ny' : ∀ l, l ≠ i → a l ≠ y := fun l li e => li (h.one _ (a1 l) (a2 l) l i (B l).1 (e ▸ B'.2.1))
      exact three_le (two' l li (xc l li lk) (yc l li)) (two' m mi (xc m mi mk) (yc m mi)) yt (ai.ne lm) (ny' l li) (ny' m mi)
    by_cases t1 : ∃ k, k ≠ i ∧ Orth rep (a k) (a i)
    · obtain ⟨k, ki, o⟩ := t1
      exact key (a i) (b i) (a1 i) (b1 i) (a2 i) yU (B i) (fun p hp n => by
        rcases rest p hp n with q | ⟨l, q⟩
        · exact Or.inr (Or.inl q)
        · by_cases li : l = i
          · exact Or.inl (li ▸ q)
          · exact Or.inr (Or.inr ⟨l, li, q⟩)) two k ki o
    by_cases t2 : ∃ k, k ≠ i ∧ Orth rep (a k) (b i)
    · obtain ⟨k, ki, o⟩ := t2
      exact key (b i) (a i) (b1 i) (a1 i) yU (a2 i) (B i).swap (fun p hp n => by
        rcases rest p hp n with q | ⟨l, q⟩
        · exact Or.inl q
        · by_cases li : l = i
          · exact Or.inr (Or.inl (li ▸ q))
          · exact Or.inr (Or.inr ⟨l, li, q⟩)) (fun k ki n1 n2 => two k ki n2 n1) k ki o
    push Not at t1 t2
    exact three_le (two k1 d1 (t1 k1 d1) (t2 k1 d1)) (two k2 d2 (t1 k2 d2) (t2 k2 d2)) (two k3 d3 (t1 k3 d3) (t2 k3 d3)) (ai.ne d12) (ai.ne d13) (ai.ne d23)

end Placed

/-! ### From the table -/

/-- In this position exactly the four bodies are loose. -/
theorem loose_bod (e : copy U = rays g YV ∧ copy V = rays g (YT s) ∨ copy V = rays g YV ∧ copy U = rays g (YT s)) : copy U ∪ copy V = rays g (UT s) ∧ ∀ i, bod g s i ∈ loose U V (copy U ∪ copy V) := by
  have u : copy U ∪ copy V = rays g (UT s) := by
    rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2, union_UT]
    · rw [e1, e2, Finset.union_comm, union_UT]
  refine ⟨u, fun i => ?_⟩
  have n : ¬Covered rep (copy U ∪ copy V) (bod g s i) := by rw [u]; exact fun k => unbased s i ((covered_list (fun _ => good_UT) (good_body i)).1 k)
  have m : bod g s i ∈ copy U ∪ copy V := u ▸ bod_mem i
  refine Finset.mem_filter.2 ⟨?_, n⟩
  rcases Finset.mem_union.1 m with m | m
  · refine Finset.mem_union_left _ (by_contra fun k => n ?_)
    obtain ⟨a, ha, b, hb, B⟩ := (covered_iff m).2 k
    exact ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_left _ hb, B⟩
  · refine Finset.mem_union_right _ (by_contra fun k => n ?_)
    obtain ⟨a, ha, b, hb, B⟩ := (covered_iff m).2 k
    exact ⟨a, Finset.mem_union_right _ ha, b, Finset.mem_union_right _ hb, B⟩

/-- **Two disjoint copies in a covered family with at most 31 rays**: no room at all, or the position. -/
theorem room_or (R : Room) (cov : AllCovered rep X) (le : X.card ≤ 31) (hU : copy U ⊆ X) (hV : copy V ⊆ X) (d : Disjoint (copy U) (copy V)) :
    (whole_ U V X).card + (loose U V (whole_ U V X)).card = 31 ∧ X.card = 31 ∨ ∃ g s, Placed g s X := by
  have st : Setting U V X := ⟨hU, hV, le, fun p hp => cov p (hU (body_copy hp)), fun p hp => cov p (hV (body_copy hp))⟩
  have b := budget st
  by_cases r : (whole_ U V X).card + (loose U V (whole_ U V X)).card ≤ 30
  · right
    obtain ⟨J, g, s, e⟩ := R U V d (descriptions st) (commons U V X) (fun r hr => (Finset.mem_filter.1 hr).2) _ rfl r
    obtain ⟨u, lo⟩ := loose_bod e
    have wh : whole_ U V X = copy U ∪ copy V := by rw [whole_, J, Finset.union_empty]
    refine ⟨g, s, u ▸ Finset.union_subset hU hV, cov, fun r hr n i k h1 h2 => bod_inj (touch_one hr (by rw [wh, u]; exact n) (by rw [wh]; exact lo i) (by rw [wh]; exact lo k) h1 h2)⟩
  · left; omega

theorem thirty_one (R : Room) (T : Tight) : ThirtyOne := fun X cov e U V hU hV d => by
  have st : Setting U V X := ⟨hU, hV, e.le, fun p hp => cov p (hU (body_copy hp)), fun p hp => cov p (hV (body_copy hp))⟩
  rcases room_or R cov e.le hU hV d with ⟨h1, -⟩ | ⟨g, s, h⟩
  · exact T U V d (descriptions st) (commons U V X) (fun r hr => (Finset.mem_filter.1 hr).2) _ rfl h1 X (whole_sub st) e cov (no_spare st (by omega))
  · exact h.more e

/-- Two disjoint copies: at least thirty rays, and with thirty one of the families. -/
theorem copies_thirty (R : Room) (cov : AllCovered rep X) (le : X.card ≤ 31) (hU : copy U ⊆ X) (hV : copy V ⊆ X) (d : Disjoint (copy U) (copy V)) : 30 ≤ X.card ∧ (X.card = 30 → ∃ g s c, X = rays g (family s c)) := by
  rcases room_or R cov le hU hV d with ⟨-, h1⟩ | ⟨g, s, h⟩
  · exact ⟨by omega, fun k => by omega⟩
  · exact ⟨h.thirty.1, fun k => ⟨g, s, h.thirty.2 k⟩⟩

/-! ### Ray-critical systems -/

theorem RayCritical.covered (h : RayCritical X) : AllCovered rep X := fun v hv => by
  by_contra n
  obtain ⟨c, hc⟩ := h.2 v hv
  refine h.1 ⟨_, BalancedCuts.extend (Finset.erase_subset v X) (fun w hw k => ?_) rep_rays hc⟩
  have : w = v := by_contra fun ne => k (Finset.mem_erase.2 ⟨ne, hw⟩)
  exact this ▸ n

theorem RayCritical.degTwo (h : RayCritical X) : degTwo X = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨vX, d⟩ := Finset.mem_filter.1 hv
  obtain ⟨a, ha, b, hb, B⟩ := h.covered v vX
  have e : ({a, b} : Finset Ray) = X.filter fun q => Orth rep v q := Finset.eq_of_subset_of_card_le (fun q hq => by
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact Finset.mem_filter.2 ⟨ha, B.1⟩
    · rw [Finset.mem_singleton.1 hq]; exact Finset.mem_filter.2 ⟨hb, B.2.1⟩) (by rw [Finset.card_pair (perp_ne B.2.2)]; exact d.le)
  obtain ⟨c, hc⟩ := h.2 v vX
  have := restore rep_rays (Finset.notMem_erase v X) B (Finset.mem_erase.2 ⟨(perp_ne B.1).symm, ha⟩) (Finset.mem_erase.2 ⟨(perp_ne B.2.1).symm, hb⟩) (fun w hw o => by
    have : w ∈ ({a, b} : Finset Ray) := e ▸ Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hw, o⟩
    simpa using this) hc
  rw [Finset.insert_erase vX] at this
  obtain ⟨c', hc'⟩ := this
  exact h.1 ⟨c', hc'.1⟩

theorem no_two_copies (R : Room) (T : Tight) : NoTwoCopies := fun X h le U V hU hV d => by
  have k := copies_thirty R h.covered le hU hV d
  have z := h.degTwo
  by_cases e : X.card = 30
  · obtain ⟨g, s, c, rfl⟩ := k.2 e
    have := (families g s c).2.2.2.2.2.1
    rw [z] at this; simp at this
  · have := thirty_one R T X h.covered (by omega) U V hU hV d
    rw [z] at this; simp at this

end SmallestTwoFailures
