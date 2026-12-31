import TwelveUnknown.Local

/-! # The degree count from one mark (072g, section 3) -/

open scoped InnerProductSpace
open Polynomial TriangleRules LinearRelations OneOffPlanes RaySign

namespace TwelveUnknown

/-- `Cost G mark s v n`: starting from the vertex `s` with degree 1, the vertex `v` is obtained with degree `n`.  A marked vertex needs one neighbour that is
obtained (its outside contact has degree 0), any vertex two different ones; the degrees are added. -/
inductive Cost {W : Type*} (G : SimpleGraph W) (mark : W → Prop) (s : W) : W → ℕ → Prop
  | start : Cost G mark s s 1
  | one {u w : W} {m : ℕ} : Cost G mark s u m → mark w → G.Adj w u → Cost G mark s w m
  | two {u v w : W} {m n : ℕ} : Cost G mark s u m → Cost G mark s v n → u ≠ v → G.Adj w u → G.Adj w v → Cost G mark s w (m + n)

/-- One marked vertex generates all vertices, and the degrees of the two ends of an edge add up to at most `d`. -/
def Generated {W : Type*} (G : SimpleGraph W) (mark : W → Prop) (d : ℕ) : Prop :=
  ∃ s, mark s ∧ ∃ δ : W → ℕ, (∀ v, Cost G mark s v (δ v)) ∧ ∀ u v, G.Adj u v → δ u + δ v ≤ d

theorem Cost.pos {W : Type*} {G : SimpleGraph W} {mark : W → Prop} {s v : W} {n : ℕ} (h : Cost G mark s v n) : 1 ≤ n := by
  induction h with
  | start => exact le_rfl
  | one _ _ _ ih => exact ih
  | two _ _ _ _ _ ih _ => omega

variable {V : Type} {x y : V → E} {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E}

/-- `U` is a set of rays outside `K` whose outside neighbours are over `K`. -/
structure Island (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (x y : V → E) (U : Set V) : Prop where
  out : ∀ v ∈ U, ¬IsKRay K b (y v)
  known : ∀ v ∈ U, ∀ q ∉ U, (orthGraph x).Adj v q → IsKRay K b (y q)

/-- The marks: the vertices with a neighbour outside. -/
def mark (x : V → E) (U : Set V) (v : U) : Prop := ∃ q ∉ U, (orthGraph x).Adj v q

/-- The graph inside. -/
abbrev inner' (x : V → E) (U : Set V) : SimpleGraph U := (orthGraph x).induce U

theorem Island.unique (hG : GramIn K b) (nc : NoCollision x) (hy : RealEmbeddings.Assignment x y) {U : Set V} (h : Island K b x y U) {v q q' : V} (hv : v ∈ U)
    (hq : q ∉ U) (hq' : q' ∉ U) (a : (orthGraph x).Adj v q) (a' : (orthGraph x).Adj v q') : q = q' :=
  one_kray nc hG hy (h.out v hv) (h.known v hv q hq a) (h.known v hv q' hq' a') a a'

theorem cost_has (hG : GramIn K b) (nc : NoCollision x) (hy : RealEmbeddings.Assignment x y) {U : Set V} (h : Island K b x y U) {t : ℝ} {s : U}
    (hs : LinAt K b t (y s)) {v : U} {n : ℕ} (c : Cost (inner' x U) (mark x U) s v n) : Has K b t n (y v) := by
  induction c with
  | start => exact has_lin hs
  | @one u w m _ hm a ih =>
    obtain ⟨q, hq, aq⟩ := hm
    have := ih.normal hG (has_kray (h.known w w.2 q hq aq)) (hy.ne_zero _) (nc y hy _ _ fun e => hq (e ▸ u.2)) (hy.ne_zero w) (hy.orth _ _ a.1 a.2)
      (hy.orth _ _ aq.1 aq.2)
    rwa [add_zero] at this
  | @two u v w m n _ _ uv a a' ih ih' =>
    exact ih.normal hG ih' (hy.ne_zero _) (nc y hy _ _ fun e => uv (Subtype.ext e)) (hy.ne_zero w) (hy.orth _ _ a.1 a.2) (hy.orth _ _ a'.1 a'.2)

/-- The inner product of real polynomial vectors, evaluated. -/
theorem qf_real {G : Fin 3 → Fin 3 → ℝ} (hG : ∀ i j, algebraMap ℝ ℝ (G i j) = ⟪b i, b j⟫_ℝ) (A B : Fin 3 → ℝ[X]) (s : ℝ) :
    (qf (fun i j => C (G i j)) A B).eval s = ⟪vec b fun i => (A i).eval s, vec b fun i => (B i).eval s⟫_ℝ := by
  rw [inner_vec]
  have := qf_map (evalRingHom s) (fun i j => C (G i j)) A B
  refine Eq.trans this ?_
  have e : (fun i j => (evalRingHom s) (C (G i j))) = fun i j => ⟪b i, b j⟫_ℝ := by
    funext i j; rw [← hG]; simp
  rw [e]; rfl

/-- **The degree count.**  The rays of `U` are generated from one mark, with degrees whose sum on every edge is at most `d`: they are all defined over one
extension of degree at most `d`.  The proof of `no_poly` contains the loop that would reverse a ray (072e). -/
theorem generated_degree (hG : GramIn K b) (nc : NoCollision x) (h3 : ∀ v, Third x v) (hy : RealEmbeddings.Assignment x y) {U : Set V} (h : Island K b x y U)
    {d : ℕ} (g : Generated (inner' x U) (mark x U) d) : Within K b d (y '' U) := by
  classical
  obtain ⟨s, ⟨q₀, hq₀, aq₀⟩, δ, hδ, hd⟩ := g
  have pl : OnKPlane K b (y s) := (onKPlane_iff hG _).2 ⟨_, h.known s s.2 q₀ hq₀ aq₀, sw (hy.orth _ _ aq₀.1 aq₀.2)⟩
  obtain ⟨t, tK, a, e, par⟩ := exists_par hG (hy.ne_zero s) (h.out s s.2) pl
  have hs : LinAt K b t (y s) := ⟨a, e, par⟩
  have H := fun v => cost_has hG nc hy h hs (hδ v)
  refine within_of_root (t := t) ?_ (by rintro _ ⟨v, hv, rfl⟩; exact (H ⟨v, hv⟩).kray (hy.ne_zero v))
  by_contra hn
  -- representatives; for the start the linear one
  have R : ∀ v : U, ∃ P : Fin 3 → K[X], (∀ i, (P i).natDegree ≤ δ v) ∧ (∃ c : ℝ, c ≠ 0 ∧ y v = c • pt b t P) ∧ (v = s → P = lin par.left par.right) := fun v => by
    by_cases hv : v = s
    · subst hv
      obtain ⟨c, hc, ec⟩ := par.eq
      exact ⟨lin par.left par.right, fun i => (lin_deg _ _ i).trans (hδ v).pos, ⟨c, hc, by rw [lin_at]; exact ec⟩, fun _ => rfl⟩
    · obtain ⟨P, h1, h2⟩ := H v; exact ⟨P, h1, h2, fun h => absurd h hv⟩
  choose P dP hP Ps using R
  have hi : Indep a e := fun r r' hr => par.indep (hy.ne_zero s) (h.out s s.2) r r' hr
  -- identities
  have edge : ∀ u v : U, (orthGraph x).Adj u v → dotP hG (P u) (P v) = 0 := fun u v auv => by
    refine zero_of_deg hn ((dotP_deg hG (dP u) (dP v)).trans (hd u v auv)) ?_
    obtain ⟨c, hc, ec⟩ := hP u
    obtain ⟨c', hc', ec'⟩ := hP v
    have o := hy.orth _ _ auv.1 auv.2
    rw [ec, ec', real_inner_smul_left, real_inner_smul_right] at o
    rw [dotP_at]; exact (mul_eq_zero.1 ((mul_eq_zero.1 o).resolve_left hc)).resolve_left hc'
  have nb : ∀ v : U, ∃ w : U, (orthGraph x).Adj v w := fun v => by
    obtain ⟨p, q, _, vp, vq, _, pq, _, _⟩ := neighbours_of_third (h3 v)
    by_cases hp : p ∈ U
    · exact ⟨⟨p, hp⟩, vp⟩
    · by_cases hq : q ∈ U
      · exact ⟨⟨q, hq⟩, vq⟩
      · exact absurd (h.unique hG nc hy v.2 hp hq vp vq) pq
  have contact : ∀ (u : U) (q : V), q ∉ U → (orthGraph x).Adj u q → ∀ r : ℝ, ⟪pt b r (P u), y q⟫_ℝ = 0 := fun u q hq auq r => by
    obtain ⟨q', kq, -, c', hc', eq⟩ := (h.known u u.2 q hq auq).vec
    obtain ⟨w, hw⟩ := nb u
    have : dotP hG (P u) (cst kq) = 0 := by
      refine zero_of_deg hn ((dotP_deg hG (n := 0) (dP u) fun i => (natDegree_C _).le).trans ?_) ?_
      · have := hd u w hw; omega
      · obtain ⟨c, hc, ec⟩ := hP u
        have o := hy.orth _ _ auq.1 auq.2
        rw [ec, eq, real_inner_smul_left, real_inner_smul_right] at o
        rw [dotP_at, cst_at]; exact (mul_eq_zero.1 ((mul_eq_zero.1 o).resolve_left hc)).resolve_left hc'
    have := dotP_at hG (P u) (cst kq) r
    rw [‹dotP hG (P u) (cst kq) = 0›, map_zero, cst_at] at this
    rw [eq, real_inner_smul_right, ← this, mul_zero]
  -- the family over the real numbers
  let Y : V → Fin 3 → ℝ[X] := fun v => if hv : v ∈ U then fun i => (P ⟨v, hv⟩ i).map (algebraMap K ℝ) else fun i => C (b.repr (y v) i)
  have Yin : ∀ (v : V) (hv : v ∈ U) (r : ℝ), (vec b fun i => (Y v i).eval r) = pt b r (P ⟨v, hv⟩) := fun v hv r => by
    simp only [Y, hv, dite_true, pt]; congr 1; funext i; rw [eval_map_algebraMap]; rfl
  have Yout : ∀ (v : V) (_ : v ∉ U) (r : ℝ), (vec b fun i => (Y v i).eval r) = y v := fun v hv r => by
    simp only [Y, hv, dite_false, eval_C]; exact vec_repr _
  have Ys : ∀ r : ℝ, (vec b fun i => (Y s i).eval r) = a + r • e := fun r => by
    rw [Yin s s.2 r, show (⟨s.1, s.2⟩ : U) = s from rfl, Ps s rfl, lin_at]
  have hG' : ∀ i j, algebraMap ℝ ℝ ⟪b i, b j⟫_ℝ = ⟪b i, b j⟫_ℝ := fun _ _ => rfl
  refine no_poly (F := ℝ) (b := b) (v := (s : V)) nc (h3 s) hG' (y := Y) (fun v h0 => ?_) (fun v w hvw => ?_) (d := 1) odd_one (fun i => ?_) (fun r h0 => ?_) ?_
  · by_cases hv : v ∈ U
    · have := Yin v hv t
      obtain ⟨c, hc, ec⟩ := hP ⟨v, hv⟩
      rw [h0] at this
      refine hy.ne_zero v ?_
      rw [show y v = y (⟨v, hv⟩ : U) from rfl, ec, ← this]
      simp [vec]
    · have := Yout v hv t
      rw [h0] at this
      exact hy.ne_zero v (by rw [← this]; simp [vec])
  · refine Polynomial.funext fun r => ?_
    rw [qf_real hG', eval_zero]
    by_cases hv : v ∈ U <;> by_cases hw : w ∈ U
    · rw [Yin v hv, Yin w hw, ← dotP_at hG, edge ⟨v, hv⟩ ⟨w, hw⟩ hvw, map_zero]
    · rw [Yin v hv, Yout w hw]; exact contact ⟨v, hv⟩ w hw hvw r
    · rw [Yout v hv, Yin w hw]; exact sw (contact ⟨w, hw⟩ v hv hvw.symm r)
    · rw [Yout v hv, Yout w hw]; exact hy.orth _ _ hvw.1 hvw.2
  · have : Y s i = (P s i).map (algebraMap K ℝ) := by simp only [Y, s.2, dite_true]
    rw [this, Ps s rfl]; exact natDegree_map_le.trans (lin_deg _ _ i)
  · refine one_ne_zero (hi 1 r ?_).1
    rw [one_smul, ← Ys r, show (fun i => (Y s i).eval r) = 0 from h0]; simp [vec]
  · by_contra hc; push Not at hc
    refine one_ne_zero (hi 0 1 ?_).2
    have k := congrArg₂ (fun p q : E => p - q) (Ys 1) (Ys 0)
    rw [show (0 : ℝ) • a + (1 : ℝ) • e = a + (1 : ℝ) • e - (a + (0 : ℝ) • e) by module, ← k, sub_eq_zero]
    congr 1; funext i
    have : (Y s i).natDegree ≤ 1 := by
      have : Y s i = (P s i).map (algebraMap K ℝ) := by simp only [Y, s.2, dite_true]
      rw [this, Ps s rfl]; exact natDegree_map_le.trans (lin_deg _ _ i)
    rw [eq_X_add_C_of_natDegree_le_one this, hc i]; simp

end TwelveUnknown
