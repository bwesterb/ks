import OddTransversal.Classes

/-! # Section 2 and 3, the shape of the coordinates -/

namespace OddTransversal

variable {V : Type} {L K : Subfield ℝ} {S : Set V} {c : V → Fin 3 → ℝ}

theorem i12 (m : Fin 3) : m + 1 + 2 = m := by revert m; decide
theorem i21 (m : Fin 3) : m + 2 + 1 = m := by revert m; decide
theorem i11 (m : Fin 3) : m + 1 + 1 = m + 2 := by revert m; decide
theorem i22 (m : Fin 3) : m + 2 + 2 = m + 1 := by revert m; decide
theorem n1 (m : Fin 3) : m + 1 ≠ m := by revert m; decide
theorem n2 (m : Fin 3) : m + 2 ≠ m := by revert m; decide
theorem cases3 (a i : Fin 3) : i = a ∨ i = a + 1 ∨ i = a + 2 := by revert a i; decide

theorem sum3 (g : Fin 3 → ℝ) (a : Fin 3) : ∑ i, g i = g a + g (a + 1) + g (a + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases a
  · rfl
  · show _ = g 1 + g 2 + g 0; ring
  · show _ = g 2 + g 0 + g 1; ring

/-- The two cancelling products: the parts of `v`, `w` in the plane `a` are perpendicular. -/
theorem cancel {v w : V} {a : Fin 3} (hv : c v a ≠ 0) (hw : c w a ≠ 0) (e : T c v w (a + 2) = -T c v w (a + 1)) : c v (a + 1) * c w (a + 1) + c v (a + 2) * c w (a + 2) = 0 := by
  unfold T at e
  rw [i21, i22, i11, i12] at e
  have : c v a * c w a * (c v (a + 1) * c w (a + 1) + c v (a + 2) * c w (a + 2)) = 0 := by linear_combination e
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hv hw)

theorem not_perp {y z : Fin 3 → ℝ} (hy : ∀ i, y i ≠ 0) (hz : ∀ i, z i ≠ 0) {a b : Fin 3} (ab : a ≠ b) (ha : y (a + 1) * z (a + 2) = y (a + 2) * z (a + 1))
    (hb : y (b + 1) * z (b + 2) = y (b + 2) * z (b + 1)) : ∑ i, y i * z i ≠ 0 := by
  -- the index `m` common to both planes
  obtain ⟨m, hm⟩ : ∃ m : Fin 3, ∀ i, y m * z i = y i * z m := by
    have h0 := cases3 a b
    rcases h0 with h0 | h0 | h0
    · exact absurd h0.symm ab
    · subst h0; rw [i11, i12] at hb
      exact ⟨a + 2, fun i => by rcases cases3 a i with rfl | rfl | rfl <;> linarith⟩
    · subst h0; rw [i21, i22] at hb
      exact ⟨a + 1, fun i => by rcases cases3 a i with rfl | rfl | rfl <;> linarith⟩
  intro s
  have : z m * ∑ i, y i ^ 2 = 0 := by
    have : y m * ∑ i, y i * z i = z m * ∑ i, y i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by linear_combination y i * hm i
    rw [← this, s, mul_zero]
  rcases mul_eq_zero.1 this with k | k
  · exact hz m k
  · exact hy 0 (pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 k 0 (Finset.mem_univ _)))

variable (h : Known L S c)
include h

/-- A ray that is not interior has all products in `L`. -/
theorem Known.flat {v w : V} (hv : v ∈ S) (hw : w ∈ S) (n : ¬Inner c v) (i : Fin 3) : T c v w i ∈ L := by
  rcases h.types hv hw with k | ⟨a, -, na, -⟩
  · exact k i
  · exact absurd (h.inner_of na) n

theorem Known.in_iff {p q u : V} (hu : u ∈ S) (iu : Inner c u) (hp : p ∈ S) (hq : q ∈ S) (ip : Inner c p) (iq : Inner c q) (m : Fin 3) :
    T c p q m ∈ L ↔ (T c p u m ∈ L ↔ T c q u m ∈ L) := by
  have ne : ∀ {v w : V}, Inner c v → Inner c w → ∀ i, T c v w i ≠ 0 := fun {v w} iv iw i => mul_ne_zero (mul_ne_zero (iv _) (iv _)) (mul_ne_zero (iw _) (iw _))
  constructor
  · intro k
    have r : T c p u m * T c q u m ∈ L := by rw [← T_rel]; exact L.mul_mem k (h.T_self hu m)
    constructor
    · intro a; have := L.div_mem r a; rwa [mul_div_cancel_left₀ _ (ne ip iu m)] at this
    · intro a; have := L.div_mem r a; rwa [mul_div_cancel_right₀ _ (ne iq iu m)] at this
  · intro k
    refine h.trans hu iu m ?_
    by_cases a : T c p u m ∈ L
    · exact L.mul_mem a (k.1 a)
    · exact h.same hu iu hp hq a fun b => a (k.2 b)

/-- `v` and `w` differ, and the common product is at `a`. -/
def At (L : Subfield ℝ) (c : V → Fin 3 → ℝ) (v w : V) (a : Fin 3) : Prop := ∀ m, T c v w m ∈ L ↔ m = a

theorem Known.at_cancel {v w : V} (hv : v ∈ S) (hw : w ∈ S) (iv : Inner c v) (iw : Inner c w) {a : Fin 3} (k : At L c v w a) : c v (a + 1) * c w (a + 1) + c v (a + 2) * c w (a + 2) = 0 := by
  obtain ⟨b, hb, -, e⟩ := (h.types hv hw).resolve_left fun q => n1 a ((k _).1 (q (a + 1)))
  obtain rfl := (k b).1 hb
  exact cancel (iv _) (iw _) e

/-- **At least three classes**: every interior ray sees two rays at different positions. -/
theorem Known.two_positions {u v w : V} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (iu : Inner c u) (iv : Inner c v) (iw : Inner c w) {a b : Fin 3} (ab : a ≠ b) (ka : At L c v u a)
    (kb : At L c w u b) {y : V} (hy : y ∈ S) (iy : Inner c y) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ i j, Inner c p ∧ Inner c q ∧ i ≠ j ∧ At L c p y i ∧ At L c q y j := by
  have uu : ∀ m, T c u u m ∈ L := h.T_self hu
  have iff := fun (p : V) (hp : p ∈ S) (ip : Inner c p) (m : Fin 3) => h.in_iff hu iu hp hy ip iy m
  by_cases k : ∀ m, T c y u m ∈ L
  · exact ⟨v, hv, w, hw, a, b, iv, iw, ab, fun m => by rw [iff v hv iv, ka m]; simp [k m], fun m => by rw [iff w hw iw, kb m]; simp [k m]⟩
  obtain ⟨e, he, ne, -⟩ := (h.types hy hu).resolve_left k
  have ke : At L c y u e := fun m => ⟨fun q => by by_contra t; exact ne m t q, fun q => q ▸ he⟩
  have ku : At L c u y e := fun m => by rw [iff u hu iu, ke m]; simp [uu m]
  have third : ∀ {p q r : Fin 3}, p ≠ q → p ≠ r → q ≠ r → ∀ m, ((m = p ↔ m = q) ↔ m = r) := by decide
  obtain ⟨d, ad, bd⟩ : ∃ d : Fin 3, a ≠ d ∧ b ≠ d := by clear * -; revert a b; decide
  have all : ∀ a b d e : Fin 3, a ≠ b → a ≠ d → b ≠ d → e = a ∨ e = b ∨ e = d := by decide
  rcases all a b d e ab ad bd with rfl | rfl | rfl
  · exact ⟨u, hu, w, hw, e, d, iu, iw, ad, ku, fun m => by rw [iff w hw iw, kb m, ke m]; exact third ab.symm bd ad m⟩
  · exact ⟨u, hu, v, hv, e, d, iu, iv, bd, ku, fun m => by rw [iff v hv iv, ka m, ke m]; exact third ab ad bd m⟩
  · exact ⟨u, hu, v, hv, e, b, iu, iv, bd.symm, ku, fun m => by rw [iff v hv iv, ka m, ke m]; exact third ad ab bd.symm m⟩

/-- **At least three classes: no two interior rays are perpendicular, and there is no ray in a coordinate plane that is not an axis.** -/
theorem Known.three_classes {u v w : V} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (iu : Inner c u) (iv : Inner c v) (iw : Inner c w) {a b : Fin 3} (ab : a ≠ b) (ka : At L c v u a)
    (kb : At L c w u b) : (∀ y ∈ S, ∀ z ∈ S, Inner c y → Inner c z → ∑ i, c y i * c z i ≠ 0) ∧ ∀ y ∈ S, ¬Inner c y → ∀ m, c y (m + 1) * c y (m + 2) = 0 := by
  constructor
  · intro y hy z hz iy iz s
    rcases h.types hz hy with k | ⟨e, he, -, x⟩
    · obtain ⟨p, hp, q, hq, i, j, ip, iq, ij, kp, kq⟩ := h.two_positions hu hv hw iu iv iw ab ka kb hy iy
      have move : ∀ {p i}, p ∈ S → Inner c p → At L c p y i → At L c p z i := fun {p i} hp ip k' m => by
        rw [h.in_iff hy iy hp hz ip iz, k' m]; simp [k m]
      have para : ∀ {p i}, p ∈ S → Inner c p → At L c p y i → c y (i + 1) * c z (i + 2) = c y (i + 2) * c z (i + 1) := fun {p i} hp ip k' => by
        have e1 := h.at_cancel hp hy ip iy k'
        have e2 := h.at_cancel hp hz ip iz (move hp ip k')
        have : c p (i + 1) * (c y (i + 1) * c z (i + 2) - c y (i + 2) * c z (i + 1)) = 0 := by linear_combination c z (i + 2) * e1 - c y (i + 2) * e2
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (ip _))
      exact not_perp iy iz ij (para hp ip kp) (para hq iq kq) s
    · have := cancel (iz e) (iy e) x
      rw [sum3 _ e] at s
      exact mul_ne_zero (iy e) (iz e) (by linarith)
  · intro y hy ny m
    by_contra k
    have one : ∀ {v a}, v ∈ S → At L c v u a → Inner c v → m = a := fun {v a} hv ka iv => by
      rw [← ka m]
      have r := T_rel (c := c) y v u m
      have : T c y u m ≠ 0 := mul_ne_zero k (mul_ne_zero (iu _) (iu _))
      have q := L.div_mem (L.mul_mem (h.flat hy hv ny m) (h.T_self hu m)) (h.flat hy hu ny m)
      rwa [r, mul_div_cancel_left₀ _ this] at q
    exact ab ((one hv ka iv).symm.trans (one hw kb iw))

/-- **Two classes**: every ray lies in one of three mutually perpendicular planes. -/
theorem Known.two_classes {u v : V} (hu : u ∈ S) (hv : v ∈ S) (iu : Inner c u) (iv : Inner c v) {a : Fin 3} (ka : At L c v u a) (all : ∀ w ∈ S, T c w u a ∈ L) :
    ∀ w ∈ S, c w a = 0 ∨ c u (a + 1) * c w (a + 1) + c u (a + 2) * c w (a + 2) = 0 ∨ -c u (a + 2) * c w (a + 1) + c u (a + 1) * c w (a + 2) = 0 := by
  intro w hw
  by_cases w0 : c w a = 0
  · exact Or.inl w0
  right
  rcases h.types hw hu with k | ⟨e, he, ne, x⟩
  · by_cases ax : c w (a + 1) = 0 ∧ c w (a + 2) = 0
    · left; rw [ax.1, ax.2]; ring
    · right
      -- some product with `v` is not in `L`
      have nt : ∃ m, T c w v m ∉ L := by
        have go : ∀ m, m ≠ a → c w (m + 1) * c w (m + 2) ≠ 0 → T c w v m ∉ L := fun m ma p q => by
          have r := T_rel (c := c) w v u m
          have := L.div_mem (L.mul_mem q (h.T_self hu m)) (k m)
          rw [r, mul_div_cancel_left₀ _ (show T c w u m ≠ 0 from mul_ne_zero p (mul_ne_zero (iu _) (iu _)))] at this
          exact ma ((ka m).1 this)
        by_cases z : c w (a + 1) = 0
        · exact ⟨a + 1, go _ (n1 a) (by rw [i11, i12]; exact mul_ne_zero (fun q => ax ⟨z, q⟩) w0)⟩
        · exact ⟨a + 2, go _ (n2 a) (by rw [i21, i22]; exact mul_ne_zero w0 z)⟩
      obtain ⟨m, hm⟩ := nt
      obtain ⟨e, he, ne, x⟩ := (h.types hw hv).resolve_left fun k => hm (k m)
      have ea : a = e := by
        by_contra q
        exact ne a q (h.trans hu iu a (L.mul_mem (k a) ((ka a).2 rfl)))
      subst ea
      have e1 := cancel w0 (iv _) x
      have e2 := h.at_cancel hv hu iv iu ka
      have : c v (a + 1) * (-c u (a + 2) * c w (a + 1) + c u (a + 1) * c w (a + 2)) = 0 := by linear_combination c w (a + 2) * e2 - c u (a + 2) * e1
      exact (mul_eq_zero.1 this).resolve_left (iv _)
  · left
    have ea : a = e := by by_contra q; exact ne a q (all w hw)
    subst ea
    have := cancel w0 (iu _) x
    linarith

/-- **Scales.**  There are scales `l i` for the axes, with squares in `L`, and one number `s` with `s² ∈ L`, such that all products of two scaled coordinates lie in every field that
contains `L` and `s`.  If moreover some ray is interior and all products with it are in `L`, then `s = 1`. -/
theorem Known.scales : ∃ (s : ℝ) (l : Fin 3 → ℝ), s ^ 2 ∈ L ∧ (∀ i, l i ≠ 0 ∧ l i ^ 2 ∈ L) ∧
    (∀ K : Subfield ℝ, L ≤ K → s ∈ K → ∀ v ∈ S, ∀ i, c v (i + 1) * c v (i + 2) * (l (i + 1) * l (i + 2)) ∈ K) ∧
    ((∃ u ∈ S, Inner c u ∧ ∀ v ∈ S, ∀ i, T c v u i ∈ L) → s = 1) := by
  classical
  by_cases ex : ∃ u ∈ S, Inner c u
  · by_cases all : ∃ u ∈ S, Inner c u ∧ ∀ v ∈ S, ∀ i, T c v u i ∈ L
    · obtain ⟨u, hu, iu, all⟩ := all
      exact ⟨1, c u, by simp, fun i => ⟨iu i, h.sq u hu i⟩, fun K LK _ v hv i => LK (all v hv i), fun _ => rfl⟩
    · obtain ⟨u, hu, iu⟩ := ex
      have : ¬∀ v ∈ S, ∀ i, T c v u i ∈ L := fun k => all ⟨u, hu, iu, k⟩
      push Not at this
      obtain ⟨v, hv, j, hj⟩ := this
      refine ⟨T c v u j, c u, h.T_sq hv hu j, fun i => ⟨iu i, h.sq u hu i⟩, fun K LK sK w hw i => ?_, fun k => absurd k all⟩
      show T c w u i ∈ K
      by_cases k : T c w u i ∈ L
      · exact LK k
      · have := K.div_mem (LK (h.same hu iu hw hv k hj)) sK
        rwa [mul_div_cancel_right₀ _ (show T c v u j ≠ 0 from fun e => hj (by rw [e]; exact L.zero_mem))] at this
  · push Not at ex
    -- one representative for each plane, if there is one
    have rep : ∀ i, ∃ r : ℝ, r ≠ 0 ∧ r ^ 2 ∈ L ∧ ∀ v ∈ S, c v (i + 1) * c v (i + 2) * r ∈ L := fun i => by
      have zero : ∀ v ∈ S, c v (i + 1) * c v (i + 2) ≠ 0 → c v i = 0 := fun v hv p => by
        have := ex v hv
        unfold Inner at this
        push Not at this
        obtain ⟨j, hj⟩ := this
        rcases cases3 i j with rfl | rfl | rfl
        · exact hj
        · exact absurd (by rw [hj, zero_mul]) p
        · exact absurd (by rw [hj, mul_zero]) p
      by_cases k : ∃ w ∈ S, c w (i + 1) * c w (i + 2) ≠ 0
      · obtain ⟨w, hw, p⟩ := k
        exact ⟨_, p, by rw [mul_pow]; exact L.mul_mem (h.sq w hw _) (h.sq w hw _), fun v hv => h.flat hv hw (ex v hv) i⟩
      · push Not at k
        exact ⟨1, one_ne_zero, by simp, fun v hv => by rw [k v hv, zero_mul]; exact L.zero_mem⟩
    choose r r0 r2 hr using rep
    refine ⟨r 0 * r 1 * r 2, ![1, r 2, r 1], by rw [mul_pow, mul_pow]; exact L.mul_mem (L.mul_mem (r2 0) (r2 1)) (r2 2), fun i => ?_, fun K LK sK v hv i => ?_, fun ⟨u, hu, iu, _⟩ => absurd iu (ex u hu)⟩
    · fin_cases i
      · exact ⟨one_ne_zero, by simp⟩
      · exact ⟨r0 2, r2 2⟩
      · exact ⟨r0 1, r2 1⟩
    · fin_cases i
      · show c v 1 * c v 2 * (r 2 * r 1) ∈ K
        have := K.div_mem (K.mul_mem (LK (hr 0 v hv)) sK) (LK (r2 0))
        rwa [show c v (0 + 1) * c v (0 + 2) * r 0 * (r 0 * r 1 * r 2) / r 0 ^ 2 = c v 1 * c v 2 * (r 2 * r 1) by
          have := r0 0; simp only [zero_add]; field_simp] at this
      · show c v 2 * c v 0 * (r 1 * 1) ∈ K
        rw [mul_one]; exact LK (hr 1 v hv)
      · show c v 0 * c v 1 * (1 * r 2) ∈ K
        rw [one_mul]; exact LK (hr 2 v hv)

end OddTransversal
