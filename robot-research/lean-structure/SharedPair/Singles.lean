import SharedPair.Both
import SharedPair.RowW
import SharedPair.RowP
import SharedPair.Nine
import NineRequired.Main

/-!
# `h` and `g` in the same part, single bases beside it

`avoid8`: two rays avoided by at most eight bases.  `rowW`, `rowP`: the rows for the graph `G`.  `sameSingles`: `SameSingles` is true.
Seven bases: `h` and `g` avoided at once, or the graph of three paths and `avoid8` for `q`, `h`; eleven bases: `h` and `g` avoided at once;
nine bases: a ray safe for each of `h`, `g`, and the rows.
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree ThreeExtraEnds
open TwoExtraEnds hiding Inside
open NoFourfold (NoSquare)
open scoped InnerProductSpace

namespace SharedPair
variable {V : Type} {G : SimpleGraph V}

theorem famA : ∀ l ∈ [(1, 3), (4, 6), (6, 9), (9, 12), (12, 15)], l.2 ≤ 15 ∧ ∀ a, Rows.isIn l a = true → a ≠ 0 ∧ a ≠ 3 := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, fun a h => by rw [Rows.isIn_iff] at h; simp only at h; omega⟩
theorem famB : ∀ l ∈ [(0, 3), (4, 6), (6, 9), (9, 12), (12, 13)], l.2 ≤ 15 ∧ ∀ a, Rows.isIn l a = true → a ≠ 3 := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, fun a h => by rw [Rows.isIn_iff] at h; simp only at h; omega⟩
theorem famC : ∀ l ∈ [(1, 3), (3, 6), (6, 9), (9, 12), (12, 13)], l.2 ≤ 15 ∧ ∀ a, Rows.isIn l a = true → a ≠ 0 := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, fun a h => by rw [Rows.isIn_iff] at h; simp only at h; omega⟩

/-- **The row with families**: four single bases, `p` in the first, `q` in the second, and three more rays, one of them `v`. -/
theorem rowW (hG : NoSquare G) {K : ℕ → Finset V} (h3 : ∀ i < 5, (K i).card = 3) (hc : ∀ i < 4, ∀ a ∈ K i, ∀ b ∈ K i, a ≠ b → G.Adj a b)
    (hd : ∀ i < 5, ∀ j < 5, i ≠ j → ∀ v ∈ K i, v ∉ K j) {p q v : V} (hp : p ∈ K 0) (hq : q ∈ K 1) (hv : v ∈ K 4) :
    ∃ c : Set V, Ind G c ∧ (∀ i < 5, ∃ w ∈ K i, w ∈ c) ∧ ((p ∉ c ∧ q ∉ c) ∨ (q ∉ c ∧ v ∈ c) ∨ (p ∉ c ∧ v ∈ c)) := by
  have : Inhabited V := ⟨v⟩
  let A : ℕ → Finset V := seq4 {p} {q} (K 2) (K 3)
  have hen : ∀ i, ∃ e : ℕ → V, i < 5 → (∀ j < 3, e j ∈ K i) ∧ (∀ a < 3, ∀ b < 3, e a = e b → a = b) ∧ (i = 0 → e 0 = p) ∧ (i = 1 → e 0 = q) ∧ (i = 4 → e 0 = v) := fun i => by
    by_cases hi : i < 5
    · obtain ⟨z, hz, hz'⟩ : ∃ z ∈ K i, (i = 0 → z = p) ∧ (i = 1 → z = q) ∧ (i = 4 → z = v) := by
        by_cases e0 : i = 0
        · subst e0; exact ⟨p, hp, by simp⟩
        by_cases e1 : i = 1
        · subst e1; exact ⟨q, hq, by simp⟩
        by_cases e4 : i = 4
        · subst e4; exact ⟨v, hv, by simp⟩
        obtain ⟨z, hz⟩ := Finset.card_pos.1 (by rw [h3 i hi]; norm_num : 0 < (K i).card)
        exact ⟨z, hz, by simp [e0, e1, e4]⟩
      obtain ⟨e, h1, h2, h4⟩ := enum (h3 i hi) (Finset.singleton_subset_iff.2 hz)
      have := Finset.mem_singleton.1 (h4 0 (by simp))
      exact ⟨e, fun _ => ⟨h1, h2, by rw [this]; exact hz'⟩⟩
    · exact ⟨fun _ => v, fun h => absurd h hi⟩
  choose e he using hen
  let u : ℕ → V := fun a => e (a / 3) (a % 3)
  have uK : ∀ a < 15, u a ∈ K (a / 3) := fun a ha => (he _ (by omega)).1 _ (Nat.mod_lt _ (by norm_num))
  have inj : ∀ a < 15, ∀ b < 15, u a = u b → a = b := fun a ha b hb h => by
    have h3 : a / 3 = b / 3 := by
      by_contra n
      exact hd _ (by omega) _ (by omega) n _ (uK a ha) (h ▸ uK b hb)
    have h' : e (a / 3) (a % 3) = e (b / 3) (b % 3) := h
    rw [h3] at h'
    have := (he (b / 3) (by omega)).2.1 _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h'
    omega
  have u0 : u 0 = p := (he 0 (by norm_num)).2.2.1 rfl
  have u3 : u 3 = q := (he 1 (by norm_num)).2.2.2.1 rfl
  have u12 : u 12 = v := (he 4 (by norm_num)).2.2.2.2 rfl
  let g : ℕ → ℕ → Prop := fun a b => a < 15 ∧ b < 15 ∧ G.Adj (u a) (u b)
  have base : ∀ c ∈ Rows.RowW.shape.B, Rows.ca c < 12 ∧ Rows.cb c < 12 ∧ Rows.ca c / 3 = Rows.cb c / 3 ∧ Rows.ca c ≠ Rows.cb c := by decide
  have hg : Rows.Gr Rows.RowW.shape g := by
    refine ⟨fun a b h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun a h => h.2.2.ne rfl, fun a b h => h.1, fun a b c d n1 n2 h1 h2 h3 h4 => ?_, fun c hcB => ?_, ?_⟩
    · rcases hG (u a) (u b) (u c) (u d) h1.2.2 h2.2.2 h3.2.2 h4.2.2 with h | h
      · exact n1 (inj _ h1.1 _ h2.2.1 h)
      · exact n2 (inj _ h1.2.1 _ h3.2.1 h)
    · obtain ⟨b1, b2, b3, b4⟩ := base c hcB
      exact ⟨by omega, by omega, hc _ (by omega) _ (uK _ (by omega)) _ (b3 ▸ uK _ (by omega)) fun e => b4 (inj _ (by omega) _ (by omega) e)⟩
    · intro m hm; exact absurd hm (by simp [Rows.RowW.shape])
  obtain ⟨S, h1, L, hL, h2⟩ := Rows.RowW.choice hg
  have key : (∀ l ∈ L, l.2 ≤ 15) → Ind G {w | ∃ l ∈ L, ∃ a, Rows.isIn l a = true ∧ S a ∧ u a = w} := fun hn => by
    rintro _ ⟨l, hl, a, a1, a2, rfl⟩ _ ⟨l', hl', b, b1, b2, rfl⟩ hab
    exact h1 a b a2 b2 ⟨(Rows.isIn_iff.1 a1).2.trans_le (hn l hl), (Rows.isIn_iff.1 b1).2.trans_le (hn l' hl'), hab⟩
  have no : (∀ l ∈ L, l.2 ≤ 15) → ∀ b < 15, (∀ l ∈ L, ∀ a, Rows.isIn l a = true → a ≠ b) → u b ∉ {w | ∃ l ∈ L, ∃ a, Rows.isIn l a = true ∧ S a ∧ u a = w} :=
    fun hn b hb h => by
      rintro ⟨l, hl, a, a1, -, a3⟩
      exact h l hl a a1 (inj a ((Rows.isIn_iff.1 a1).2.trans_le (hn l hl)) b hb a3)
  have hits : ∀ {i lo hi : ℕ}, (lo, hi) ∈ L → 3 * i ≤ lo → hi ≤ 3 * i + 3 → i < 5 → ∃ w ∈ K i, w ∈ {w | ∃ l ∈ L, ∃ a, Rows.isIn l a = true ∧ S a ∧ u a = w} :=
    fun {i lo hi} hl h1 h2' h5 => by
      obtain ⟨a, a1, a2⟩ := h2 _ hl
      have a3 := Rows.isIn_iff.1 a1
      simp only at a3
      have e1 : a / 3 = i := by omega
      exact ⟨u a, e1 ▸ uK a (by omega), _, hl, a, a1, a2, rfl⟩
  have hv12 : (12, 13) ∈ L → v ∈ {w | ∃ l ∈ L, ∃ a, Rows.isIn l a = true ∧ S a ∧ u a = w} := fun hl => by
    obtain ⟨a, a1, a2⟩ := h2 _ hl
    have a3 := Rows.isIn_iff.1 a1
    simp only at a3
    exact ⟨_, hl, a, a1, a2, by rw [show a = 12 by omega, u12]⟩
  simp only [Rows.RowW.fams, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · have hn := fun l hl => (famA l hl).1
    refine ⟨_, key hn, fun i hi => ?_, Or.inl ⟨u0 ▸ no hn 0 (by norm_num) fun l hl a ha => ((famA l hl).2 a ha).1, u3 ▸ no hn 3 (by norm_num) fun l hl a ha => ((famA l hl).2 a ha).2⟩⟩
    interval_cases i
    exacts [hits (lo := 1) (hi := 3) (by simp) (by norm_num) (by norm_num) (by norm_num), hits (lo := 4) (hi := 6) (by simp) (by norm_num) (by norm_num) (by norm_num),
      hits (lo := 6) (hi := 9) (by simp) (by norm_num) (by norm_num) (by norm_num), hits (lo := 9) (hi := 12) (by simp) (by norm_num) (by norm_num) (by norm_num),
      hits (lo := 12) (hi := 15) (by simp) (by norm_num) (by norm_num) (by norm_num)]
  · have hn := fun l hl => (famB l hl).1
    refine ⟨_, key hn, fun i hi => ?_, Or.inr (Or.inl ⟨u3 ▸ no hn 3 (by norm_num) fun l hl a ha => (famB l hl).2 a ha, hv12 (by simp)⟩)⟩
    interval_cases i
    exacts [hits (lo := 0) (hi := 3) (by simp) (by norm_num) (by norm_num) (by norm_num), hits (lo := 4) (hi := 6) (by simp) (by norm_num) (by norm_num) (by norm_num),
      hits (lo := 6) (hi := 9) (by simp) (by norm_num) (by norm_num) (by norm_num), hits (lo := 9) (hi := 12) (by simp) (by norm_num) (by norm_num) (by norm_num),
      hits (lo := 12) (hi := 13) (by simp) (by norm_num) (by norm_num) (by norm_num)]
  · have hn := fun l hl => (famC l hl).1
    refine ⟨_, key hn, fun i hi => ?_, Or.inr (Or.inr ⟨u0 ▸ no hn 0 (by norm_num) fun l hl a ha => (famC l hl).2 a ha, hv12 (by simp)⟩)⟩
    interval_cases i
    exacts [hits (lo := 1) (hi := 3) (by simp) (by norm_num) (by norm_num) (by norm_num), hits (lo := 3) (hi := 6) (by simp) (by norm_num) (by norm_num) (by norm_num),
      hits (lo := 6) (hi := 9) (by simp) (by norm_num) (by norm_num) (by norm_num), hits (lo := 9) (hi := 12) (by simp) (by norm_num) (by norm_num) (by norm_num),
      hits (lo := 12) (hi := 13) (by simp) (by norm_num) (by norm_num) (by norm_num)]

section
variable {x : V → E} {T : Finset (Finset V)}

/-- At most eight bases have a choice with a given ray that lies in none of them. -/
theorem fixed8 (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) : ∀ F ⊆ T, ∀ v, (∀ t ∈ F, v ∉ t) → F.card ≤ 8 →
    ∃ c : Set V, Ind (orthGraph x) c ∧ v ∈ c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c := fun F hF v hv h8 => by
  obtain ⟨c, h1, h2, h3⟩ := NineRequired.exists_choice hx (F := F) (v := v) (fun t ht => ⟨hT t (hF ht), hv t ht⟩) h8
  exact ⟨c, fun a ha b hb e => h1 a ha b hb e.1 e.2, h2, h3⟩

/-- **Two rays avoided by at most eight bases**, from math-model 027b, 027c (`NineRequired`). -/
theorem avoid8 (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (p q : V) : ∀ F ⊆ T, F.card ≤ 8 →
    ∃ c : Set V, Ind (orthGraph x) c ∧ p ∉ c ∧ q ∉ c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c := fun F hF h7 => by
  obtain ⟨n, h0, hp, hq⟩ := exists_orth (x p) (x q)
  by_cases hex : ∃ v, ∃ r : ℝ, x v = r • n
  · obtain ⟨v, r, hr⟩ := hex
    have o : ∀ u, ⟪n, x u⟫_ℝ = 0 → ⟪x v, x u⟫_ℝ = 0 := fun u hu => by rw [hr, inner_smul_left, hu, mul_zero]
    have ne : ∀ u, ⟪n, x u⟫_ℝ = 0 → v ≠ u := fun u hu e => by
      subst e; exact hx.ne_zero v (inner_self_eq_zero.1 (o v hu))
    obtain ⟨c, hc, hvc, hm⟩ := fixed8 hx hT (F.filter fun t => v ∉ t) ((Finset.filter_subset _ _).trans hF) v
      (fun t ht => (Finset.mem_filter.1 ht).2) ((Finset.card_filter_le _ _).trans h7)
    refine ⟨c, hc, fun h => hc v hvc p h ⟨ne p hp, o p hp⟩, fun h => hc v hvc q h ⟨ne q hq, o q hq⟩, fun t ht => ?_⟩
    by_cases hv : v ∈ t
    · exact ⟨v, hv, hvc⟩
    · exact hm t (Finset.mem_filter.2 ⟨ht, hv⟩)
  · push Not at hex
    let y : Option V → E := fun o => o.elim n x
    have hy : IsRays y := ⟨fun o => by cases o with
        | none => exact h0
        | some v => exact hx.ne_zero v, fun a b hab r => by
      cases a with
      | none => cases b with
        | none => exact absurd rfl hab
        | some b => exact hex b r
      | some a => cases b with
        | some b => exact hx.not_parallel a b (fun e => hab (by rw [e])) r
        | none =>
          intro e
          change n = r • x a at e
          have hr : r ≠ 0 := fun h => h0 (by rw [e, h, zero_smul])
          exact hex a r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ hr, one_smul])⟩
    have hnot : ¬Forces y (F.image fun t => t.map Function.Embedding.some : Finset (Finset (Option V))) none := fun h => by
      have := NineRequired.basePrice_nine y none _ hy (fun t ht => ?_) h
      · have := this.trans Finset.card_image_le; omega
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
        refine ⟨⟨fun a' ha' b' hb' hab => ?_, by rw [Finset.card_map]; exact (hT s (hF hs)).2⟩, by simp⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha')
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb')
        exact ⟨hab, ((hT s (hF hs)).1 ha hb fun e => hab (by rw [e])).2⟩
    unfold Forces at hnot
    push Not at hnot
    obtain ⟨c, hc, hnc, hm⟩ := hnot
    refine ⟨{v | some v ∈ c}, fun a ha b hb e => hc _ ha _ hb (fun h => e.1 (Option.some.inj h)) e.2, fun h => hc _ hnc _ h (by simp) hp,
      fun h => hc _ hnc _ h (by simp) hq, fun t ht => ?_⟩
    obtain ⟨a, ha, hac⟩ := hm _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨t, ht, rfl⟩))
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    exact ⟨b, hb, hac⟩

end

theorem famP : ∀ l ∈ [(1, 3), (3, 6), (6, 9), (9, 12), (12, 16)], l.2 ≤ 16 ∧ ∀ a, Rows.isIn l a = true → a ≠ 0 := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, fun a h => by rw [Rows.isIn_iff] at h; simp only at h; omega⟩

/-- **The row 2,3,3,3 | 4**: four single bases, `p` in the first, and four more rays. -/
theorem rowP (hG : NoSquare G) {K : ℕ → Finset V} (h3 : ∀ i < 4, (K i).card = 3) (h4 : (K 4).card = 4) (hc : ∀ i < 4, ∀ a ∈ K i, ∀ b ∈ K i, a ≠ b → G.Adj a b)
    (hd : ∀ i < 5, ∀ j < 5, i ≠ j → ∀ v ∈ K i, v ∉ K j) {p : V} (hp : p ∈ K 0) :
    ∃ c : Set V, Ind G c ∧ (∀ i < 5, ∃ w ∈ K i, w ∈ c) ∧ p ∉ c := by
  have : Inhabited V := ⟨p⟩
  have hen : ∀ i, ∃ e : ℕ → V, i < 4 → (∀ j < 3, e j ∈ K i) ∧ (∀ a < 3, ∀ b < 3, e a = e b → a = b) ∧ (i = 0 → e 0 = p) := fun i => by
    by_cases hi : i < 4
    · obtain ⟨z, hz, hz'⟩ : ∃ z ∈ K i, (i = 0 → z = p) := by
        by_cases e0 : i = 0
        · subst e0; exact ⟨p, hp, by simp⟩
        obtain ⟨z, hz⟩ := Finset.card_pos.1 (by rw [h3 i hi]; norm_num : 0 < (K i).card)
        exact ⟨z, hz, by simp [e0]⟩
      obtain ⟨e, h1, h2, h5⟩ := enum (h3 i hi) (Finset.singleton_subset_iff.2 hz)
      have := Finset.mem_singleton.1 (h5 0 (by simp))
      exact ⟨e, fun _ => ⟨h1, h2, by rw [this]; exact hz'⟩⟩
    · exact ⟨fun _ => p, fun h => absurd h hi⟩
  choose e he using hen
  obtain ⟨y, y1, y2⟩ := enumX (X := K 4)
  rw [h4] at y1 y2
  let u : ℕ → V := fun a => if a < 12 then e (a / 3) (a % 3) else y (a - 12)
  have uK : ∀ a < 12, u a = e (a / 3) (a % 3) ∧ u a ∈ K (a / 3) := fun a ha => by
    have : u a = e (a / 3) (a % 3) := ite_eq_left ha
    exact ⟨this, this ▸ (he _ (by omega)).1 _ (Nat.mod_lt _ (by norm_num))⟩
  have uX : ∀ a, 12 ≤ a → a < 16 → u a = y (a - 12) ∧ u a ∈ K 4 := fun a h1 h2 => by
    have : u a = y (a - 12) := ite_eq_right (by omega)
    exact ⟨this, this ▸ y1 _ (by omega)⟩
  have inj : ∀ a < 16, ∀ b < 16, u a = u b → a = b := fun a ha b hb h => by
    by_cases a1 : a < 12 <;> by_cases b1 : b < 12
    · obtain ⟨p1, p2⟩ := uK a a1; obtain ⟨q1, q2⟩ := uK b b1
      have h3 : a / 3 = b / 3 := by
        by_contra n
        exact hd _ (by omega) _ (by omega) n _ p2 (h ▸ q2)
      rw [p1, q1, h3] at h
      have := (he (b / 3) (by omega)).2.1 _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h
      omega
    · exact (hd (a / 3) (by omega) 4 (by norm_num) (by omega) _ (uK a a1).2 (h ▸ (uX b (by omega) hb).2)).elim
    · exact (hd (b / 3) (by omega) 4 (by norm_num) (by omega) _ (uK b b1).2 (h ▸ (uX a (by omega) ha).2)).elim
    · have := y2 _ (by omega) _ (by omega) ((uX a (by omega) ha).1.symm.trans (h.trans (uX b (by omega) hb).1)); omega
  have u0 : u 0 = p := (uK 0 (by norm_num)).1.trans ((he 0 (by norm_num)).2.2 rfl)
  let g : ℕ → ℕ → Prop := fun a b => a < 16 ∧ b < 16 ∧ G.Adj (u a) (u b)
  have base : ∀ c ∈ Rows.RowP.shape.B, Rows.ca c < 12 ∧ Rows.cb c < 12 ∧ Rows.ca c / 3 = Rows.cb c / 3 ∧ Rows.ca c ≠ Rows.cb c := by decide
  have hg : Rows.Gr Rows.RowP.shape g := by
    refine ⟨fun a b h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun a h => h.2.2.ne rfl, fun a b h => h.1, fun a b c d n1 n2 h1 h2 h3 h4 => ?_, fun c hcB => ?_, ?_⟩
    · rcases hG (u a) (u b) (u c) (u d) h1.2.2 h2.2.2 h3.2.2 h4.2.2 with h | h
      · exact n1 (inj _ h1.1 _ h2.2.1 h)
      · exact n2 (inj _ h1.2.1 _ h3.2.1 h)
    · obtain ⟨b1, b2, b3, b4⟩ := base c hcB
      exact ⟨by omega, by omega, hc _ (by omega) _ (uK _ b1).2 _ (b3 ▸ (uK _ b2).2) fun e => b4 (inj _ (by omega) _ (by omega) e)⟩
    · intro m hm; exact absurd hm (by simp [Rows.RowP.shape])
  obtain ⟨S, h1, L, hL, h2⟩ := Rows.RowP.choice hg
  simp only [Rows.RowP.fams, List.mem_cons, List.not_mem_nil, or_false] at hL
  subst hL
  have hn := fun l hl => (famP l hl).1
  refine ⟨{w | ∃ l ∈ [(1, 3), (3, 6), (6, 9), (9, 12), (12, 16)], ∃ a, Rows.isIn l a = true ∧ S a ∧ u a = w}, ?_, fun i hi => ?_, ?_⟩
  · rintro _ ⟨l, hl, a, a1, a2, rfl⟩ _ ⟨l', hl', b, b1, b2, rfl⟩ hab
    exact h1 a b a2 b2 ⟨(Rows.isIn_iff.1 a1).2.trans_le (hn l hl), (Rows.isIn_iff.1 b1).2.trans_le (hn l' hl'), hab⟩
  · obtain ⟨l, hl, hl'⟩ : ∃ l ∈ [(1, 3), (3, 6), (6, 9), (9, 12), (12, 16)], 3 * i ≤ l.1 ∧ (l.2 ≤ 3 * i + 3 ∧ i < 4 ∨ i = 4) := by
      interval_cases i
      exacts [⟨(1, 3), by simp, by simp⟩, ⟨(3, 6), by simp, by simp⟩, ⟨(6, 9), by simp, by simp⟩, ⟨(9, 12), by simp, by simp⟩, ⟨(12, 16), by simp, by simp⟩]
    obtain ⟨a, a1, a2⟩ := h2 l hl
    have a3 := Rows.isIn_iff.1 a1
    have := hn l hl
    refine ⟨u a, ?_, l, hl, a, a1, a2, rfl⟩
    rcases hl'.2 with ⟨k, k'⟩ | rfl
    · have e1 : a / 3 = i := by omega
      exact e1 ▸ (uK a (by omega)).2
    · exact (uX a (by omega) (by omega)).2
  · rintro ⟨l, hl, a, a1, -, a3⟩
    exact (famP l hl).2 a a1 (inj a ((Rows.isIn_iff.1 a1).2.trans_le (hn l hl)) 0 (by norm_num) (a3.trans u0.symm))

/-- **`SameSingles` is true.** -/
theorem sameSingles : SameSingles := fun {V} x T h g p q P F J hx hT L ⟨e, hs, h4, h5, h7, hb, hp, hq⟩ => by
  subst e
  have G0 := L.two.setting.mono (Two.subD L.strict L.hF)
  have crit := L.strict.critical F L.hF
  have r := L.rays
  have b := L.bases
  have cr := G0.card_rays subset_rfl
  have tF := L.table L.hF
  have e1 := Finset.add_sum_erase _ rho L.hF
  have e3 := Finset.add_sum_erase _ (fun D => D.card) L.hF
  have o1 : ∑ D ∈ P.erase F, rho D = 3 * (P.erase F).card := by
    rw [Finset.sum_congr rfl (g := fun _ => 3) fun D hD => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
    have := L.table (Finset.mem_of_mem_erase hD); have := hs D hD; omega
  have o2 : ∑ D ∈ P.erase F, D.card = (P.erase F).card := by rw [Finset.sum_congr rfl hs, Finset.sum_const, smul_eq_mul, mul_one]
  have odd : Odd F.card := (L.strict.parts.part F L.hF).2
  obtain ⟨k, hk⟩ := id odd
  have b9 : F.card = 9 → 5 ≤ (bd F).card := fun h9 => five_boundary hx (fun t ht => hT t (Two.subD L.strict L.hF ht)) G0 h9 crit
  have b3 : 3 ≤ (bd F).card := by unfold rho at *; omega
  have h11 : F.card ≤ 11 := by unfold rho at *; omega
  -- `h` and `g` avoided at once
  obtain ⟨S₀, P₀, C₀, hs0⟩ := exists_strict (Use fun w => w ≠ h ∧ w ≠ g) F
  have Q0 : Cut _ F (fun w => w ≠ h ∧ w ≠ g) S₀ P₀ C₀ := ⟨G0, hs0⟩
  have joint : ∀ v, Joint h g F v → False := fun v ⟨j1, A, hA, vA, m, hm⟩ =>
    L.min.bad (L.two.all_but L.strict L.hF hA vA j1 (by omega) fun c _ _ => ⟨m, fun B hB => by
      obtain ⟨a1, ⟨a2, v, a3, a4⟩, a5⟩ := hm B hB; exact ⟨a1, ⟨a2, v, ⟨fun _ => a3.1, fun _ => a3.2⟩, a4⟩, a5⟩⟩)
  by_cases h11' : F.card = 11
  · obtain ⟨v, hv⟩ := joint_three Q0 crit odd b3 (by unfold rho at *; omega)
    exact joint v hv
  by_cases h7' : F.card = 7
  · obtain ⟨v, hv⟩ | ⟨a, a₁, a₂, b', b₁, c', c₁, d, d₁, e, e₁, K⟩ := theta Q0 crit h7' b3
    · exact joint v hv
    -- the graph of three paths: `q` and `h` avoided by the single bases and three bases of `F`
    obtain ⟨s1, s2, s3⟩ := K.safe G0 h7'
    have sub : T \ F ∪ {{a, a₁, a₂}, {b', b₁, h}, {c', h, c₁}} ⊆ T := by
      intro X hX
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with hX | rfl | rfl | rfl
      exacts [hX.1, Two.subD L.strict L.hF K.mA, Two.subD L.strict L.hF K.mB, Two.subD L.strict L.hF K.mC]
    obtain ⟨c, hc, hq0, hh0, hm⟩ := avoid8 hx hT q h _ sub (by
      have := (Two.card_out L.strict L.hF).1
      have h1 := Finset.card_union_le (T \ F) {{a, a₁, a₂}, {b', b₁, h}, {c', h, c₁}}
      have h2 : ({{a, a₁, a₂}, {b', b₁, h}, {c', h, c₁}} : Finset (Finset V)).card ≤ 3 := Finset.card_le_three
      omega)
    have adj : ∀ {X}, X ∈ F → ∀ {u w}, u ∈ X → w ∈ X → u ≠ w → u ∈ c → w ∉ c := fun {X} hX {u w} a b n uc wc =>
      hc u uc w wc (L.two.clique _ (Two.subD L.strict L.hF hX) u a w b n)
    have hu : ∃ u ∈ c, Two.Safe h F u := by
      by_contra! hcon
      obtain ⟨u, u1, u2⟩ := hm {b', b₁, h} (by simp)
      obtain ⟨w, w1, w2⟩ := hm {c', h, c₁} (by simp)
      obtain ⟨z, z1, z2⟩ := hm {a, a₁, a₂} (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at u1 w1 z1
      have eu : u = b₁ := by
        rcases u1 with rfl | k | rfl
        exacts [(hcon _ u2 s2).elim, k, (hh0 u2).elim]
      have ew : w = c₁ := by
        rcases w1 with rfl | rfl | k
        exacts [(hcon _ w2 s3).elim, (hh0 w2).elim, k]
      subst eu ew
      have nd := K.nd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
      rcases z1 with rfl | rfl | rfl
      · exact hcon _ z2 s1
      · refine adj K.mU (u := z) (w := u) (by simp) (by simp) (fun e' => ?_) z2 u2
        rcases G0.plain.two _ K.mA _ K.mB _ K.mU z (by simp) (by simp [e']) (by simp) with k | k | k
        exacts [nd.1.1 k, nd.1.2.2.2.2.1 k, nd.2.1.2.2.2.1 k]
      · refine adj K.mW (u := z) (w := w) (by simp) (by simp) (fun e' => ?_) z2 w2
        rcases G0.plain.two _ K.mA _ K.mC _ K.mW z (by simp) (by simp [e']) (by simp) with k | k | k
        exacts [nd.1.2.1 k, nd.1.2.2.2.2.2 k, nd.2.2.1.2.2.2 k]
    refine L.fin_q hc hq0 hu fun D hD nD => ?_
    obtain ⟨w, w1, w2⟩ := L.two.bd_of L.strict hD hc fun B hB =>
      hm B (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Two.subD L.strict hD hB, fun h => nD (L.strict.parts.disj D hD F L.hF B hB h)⟩))
    exact ⟨w, mem_bd.2 w1, w2⟩
  -- nine bases, so only four single ones
  have h9 : F.card = 9 := by omega
  have b5 := b9 h9
  have h4' : (P.erase F).card = 4 := by unfold rho at *; omega
  obtain ⟨v, v1, v2⟩ : ∃ v, Two.Safe h F v ∧ Two.Safe g F v := by
    obtain ⟨u, hu⟩ := L.two.exists_safe L.strict L.hF L.inh
    obtain ⟨u', nu, hu'⟩ := L.two.exists_safe_ne L.strict L.hF L.inh hb u
    obtain ⟨w, hw⟩ := L.two.swap.exists_safe L.strict L.hF L.ing
    obtain ⟨w', nw, hw'⟩ := L.two.swap.exists_safe_ne L.strict L.hF L.ing hb w
    by_cases hhg : h = g
    · exact ⟨u, hu, hhg ▸ hu⟩
    exact common_safe G0 crit h9.le odd (by omega) b3 hhg ⟨u', u, nu, hu', hu⟩ ⟨w', w, nw, hw', hw⟩
  obtain ⟨D₁, hD1, p1⟩ := id hp
  obtain ⟨D₂, hD2, q2⟩ := id hq
  obtain ⟨n1, m1⟩ := Finset.mem_erase.1 hD1
  obtain ⟨n2, m2⟩ := Finset.mem_erase.1 hD2
  by_cases e12 : D₁ = D₂ ∧ p ≠ q
  · -- `p` and `q` in the same single base
    obtain ⟨rfl, epq⟩ := e12
    obtain ⟨A, hA, vA⟩ := v1.1.1
    obtain ⟨c, hc, hvc, hm⟩ := L.two.fixed (T \ F) Finset.sdiff_subset v (fun B hB hvB => by
      obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hB
      obtain ⟨D, hD, a3⟩ := (Two.cases_mem L.strict a1).resolve_right (by simp)
      exact a2 (L.two.disj L.strict L.hF hD hA a3 vA hvB ▸ a3)) (by have := (Two.card_out L.strict L.hF).1; omega)
    have npq : p ∈ c → q ∈ c → False := fun a b => hc p a q b ((L.sing m1 (hs D₁ hD1)).2 p p1 q q2 epq)
    refine L.fin hc (fun a => ⟨v, hvc, v1, fun b => (npq a b).elim⟩) (fun b => ⟨v, hvc, v2, fun a => (npq a b).elim⟩) fun D hD => ?_
    by_cases nD : D = F
    · exact ⟨v, nD ▸ mem_bd.2 v1.1, hvc⟩
    · obtain ⟨w, w1, w2⟩ := L.two.bd_of L.strict hD hc fun B hB =>
        hm B (Finset.mem_sdiff.2 ⟨Two.subD L.strict hD hB, fun h => nD (L.strict.parts.disj D hD F L.hF B hB h)⟩)
      exact ⟨w, mem_bd.2 w1, w2⟩
  -- the base of `q`, or if `p = q` any other one
  obtain ⟨D₂, hD2, n2, m2, e12, q2⟩ : ∃ D₂, D₂ ∈ P.erase F ∧ D₂ ≠ F ∧ D₂ ∈ P ∧ D₁ ≠ D₂ ∧ (p ≠ q → q ∈ bd D₂) := by
    by_cases epq : p = q
    · obtain ⟨D, hD, n⟩ := Finset.exists_mem_ne (by omega : 1 < (P.erase F).card) D₁
      exact ⟨D, hD, (Finset.mem_erase.1 hD).1, (Finset.mem_erase.1 hD).2, n.symm, fun h => absurd epq h⟩
    · exact ⟨D₂, hD2, n2, m2, fun e => e12 ⟨e, epq⟩, fun _ => q2⟩
  -- four single bases, `p` and `q` in different ones
  obtain ⟨D₃, D₄, n34, hE⟩ := Finset.card_eq_two.1 (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm e12, hD2⟩), Finset.card_erase_of_mem hD1, h4'] : (((P.erase F).erase D₁).erase D₂).card = 2)
  have mE : ∀ D, (D = D₃ ∨ D = D₄) ↔ D ≠ D₂ ∧ D ≠ D₁ ∧ D ≠ F ∧ D ∈ P := fun D => by
    have := congrArg (D ∈ ·) hE
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, eq_iff_iff] at this
    exact this.symm
  obtain ⟨a1, a2, a3, a4⟩ := (mE D₃).1 (Or.inl rfl)
  obtain ⟨b1, b2, b3', b4⟩ := (mE D₄).1 (Or.inr rfl)
  obtain ⟨X, vX, X1, X2⟩ := Finset.exists_subsuperset_card_eq (Finset.singleton_subset_iff.2 (mem_bd.2 v1.1))
    (by simp; split_ifs <;> omega : ({v} : Finset V).card ≤ if p = q then 4 else 3) (by split_ifs <;> omega : (if p = q then 4 else 3) ≤ (bd F).card)
  have cl : ∀ {D}, D ∈ P → D ≠ F → Cl (orthGraph x) (bd D) := fun hD n => L.sing hD (hs _ (Finset.mem_erase.2 ⟨n, hD⟩))
  let D : ℕ → Finset (Finset V) := fun i => if i = 0 then D₁ else if i = 1 then D₂ else if i = 2 then D₃ else if i = 3 then D₄ else F
  let K : ℕ → Finset V := fun i => if i < 4 then bd (D i) else X
  have DP : ∀ i < 5, D i ∈ P := fun i hi => by interval_cases i; exacts [m1, m2, a4, b4, L.hF]
  have DF : ∀ i < 4, D i ≠ F := fun i hi => by interval_cases i; exacts [n1, n2, a3, b3']
  have Dne : ∀ i < 5, ∀ j < 5, i ≠ j → D i ≠ D j := fun i hi j hj n => by
    interval_cases i <;> interval_cases j <;> first
      | exact absurd rfl n
      | exact e12 | exact Ne.symm e12 | exact n1 | exact n1.symm | exact n2 | exact n2.symm | exact a1 | exact a1.symm | exact a2 | exact a2.symm
      | exact a3 | exact a3.symm | exact b1 | exact b1.symm | exact b2 | exact b2.symm | exact b3' | exact b3'.symm | exact n34 | exact n34.symm
  have KD : ∀ i < 5, K i ⊆ bd (D i) := fun i hi => by
    by_cases h : i < 4
    · have : K i = bd (D i) := ite_eq_left h
      rw [this]
    · obtain rfl : i = 4 := by omega
      exact X1
  have hits : ∀ {c : Set V}, (∀ i < 5, ∃ w ∈ K i, w ∈ c) → ∀ D' ∈ P, ∃ w ∈ bd D', w ∈ c := fun {c} hm D' hD' => by
    obtain ⟨i, hi, rfl⟩ : ∃ i < 5, D' = D i := by
      by_cases k0 : D' = F
      · exact ⟨4, by norm_num, k0⟩
      by_cases k1 : D' = D₁
      · exact ⟨0, by norm_num, k1⟩
      by_cases k2 : D' = D₂
      · exact ⟨1, by norm_num, k2⟩
      rcases (mE D').2 ⟨k2, k1, k0, hD'⟩ with k | k
      exacts [⟨2, by norm_num, k⟩, ⟨3, by norm_num, k⟩]
    obtain ⟨w, w1, w2⟩ := hm i hi
    exact ⟨w, KD i hi w1, w2⟩
  have K3 : ∀ i < 4, (K i).card = 3 := fun i h => by
    have : K i = bd (D i) := ite_eq_left h
    rw [this]; exact (cl (DP i (by omega)) (DF i h)).1
  have Kc : ∀ i < 4, ∀ a ∈ K i, ∀ b ∈ K i, a ≠ b → (orthGraph x).Adj a b := fun i hi => by
    have : K i = bd (D i) := ite_eq_left hi
    rw [this]; exact (cl (DP i (by omega)) (DF i hi)).2
  have Kd : ∀ i < 5, ∀ j < 5, i ≠ j → ∀ v ∈ K i, v ∉ K j := fun i hi j hj n => L.dj (DP i hi) (DP j hj) (Dne i hi j hj n) (KD i hi) (KD j hj)
  by_cases epq : p = q
  · obtain ⟨c, hc, hm, hp0⟩ := rowP L.square K3 (X2.trans (ite_eq_left epq)) Kc Kd p1
    exact L.fin hc (fun a => (hp0 a).elim) (fun a => (hp0 (epq ▸ a)).elim) (hits hm)
  rw [ite_eq_right epq] at X2
  obtain ⟨c, hc, hm, hh⟩ := rowW (p := p) (q := q) (v := v) L.square (K := K) (fun i hi => by
      by_cases h : i < 4
      · exact K3 i h
      · have : K i = X := ite_eq_right h
        rw [this]; exact X2) Kc Kd p1 (q2 epq) (Finset.singleton_subset_iff.1 vX)
  refine L.fin hc (fun a => ?_) (fun a => ?_) (hits hm)
  · rcases hh with ⟨a', -⟩ | ⟨b, vc⟩ | ⟨a', -⟩
    exacts [(a' a).elim, ⟨v, vc, v1, fun b' => (b b').elim⟩, (a' a).elim]
  · rcases hh with ⟨-, a'⟩ | ⟨a', -⟩ | ⟨b, vc⟩
    exacts [(a' a).elim, (a' a).elim, ⟨v, vc, v2, fun b' => (b b').elim⟩]

end SharedPair
