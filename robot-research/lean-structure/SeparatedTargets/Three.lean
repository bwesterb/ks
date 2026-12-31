import SeparatedTargets.Two

/-! # Section 3 of 055e: counts, and paths of targets -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts Classical

namespace SeparatedTargets

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {A B D t : Finset V} {a b u v w f g : V} {c : Set V}

/-- At most two sources in a base (the form in which 055d is used). -/
def AtMostTwo (x : V → E) (F : Finset (Finset V)) : Prop :=
  ∀ A a b g u v w, Source x F A a u → Source x F A b v → Source x F A g w → a = b ∨ a = g ∨ b = g

/-- 055d gives at most two sources in a base. -/
theorem atMostTwo_of (h : Listed x F) (h4 : PrivateBaseFour x F) : AtMostTwo x F := by
  intro A a b g u v w s1 s2 s3
  by_contra hno
  push Not at hno
  obtain ⟨n1, n2, n3⟩ := hno
  have e : ({a, b, g} : Finset V) = A := by
    refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [s1.mem, s2.mem, s3.mem]
    · rw [(h.base A s1.base).card_eq, Finset.card_eq_three.2 ⟨a, b, g, n1, n2, n3, rfl⟩]
  have key : ∀ z ∈ A, ∃ r, Source x F A z r := by
    intro z hz
    rw [← e] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [⟨_, s1⟩, ⟨_, s2⟩, ⟨_, s3⟩]
  obtain ⟨z, hz, h5⟩ := h4 A s1.base fun z hz => (key z hz).elim fun _ s => s.mult
  obtain ⟨r, s⟩ := key z hz
  have := source_deg h s
  omega

/-! ### The graph on the targets -/

/-- **Two targets with a common neighbour that is a target come from the same source base.** -/
theorem same_base_of_path (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) (hu : IsTarget x F u) (hv : IsTarget x F v) (hw : IsTarget x F w)
    (hvw : v ≠ w) (h1 : (orthGraph x).Adj u v) (h2 : (orthGraph x).Adj u w) : SameSourceBase x F v w := by
  obtain ⟨A, a, s⟩ := hv
  obtain ⟨D, b, s'⟩ := hw
  obtain ⟨B, g, r⟩ := hu
  by_cases hAD : A = D
  · subst hAD
    exact ⟨A, a, b, fun e => hvw (by subst e; exact s.target_unique s'), s, s'⟩
  · exact (common_not_target h hC hT s s' hAD h1.symm h2.symm r).elim

/-- Three different targets do not all come from one source base. -/
theorem not_three (h2 : AtMostTwo x F) (h1 : SameSourceBase x F u v) (h3 : SameSourceBase x F u w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hd : ∀ {A B a b v}, Source x F A a v → Source x F B b v → a = b) : False := by
  obtain ⟨A, a, b, -, s1, s2⟩ := h1
  obtain ⟨B, a', g, -, s3, s4⟩ := h3
  obtain rfl := hd s1 s3
  obtain rfl := s1.base_unique s3
  rcases h2 A a b g u v w s1 s2 s4 with rfl | rfl | rfl
  exacts [huv (s1.target_unique s2), huw (s1.target_unique s4), hvw (s2.target_unique s4)]

/-- **A target has at most two neighbours that are targets.** -/
theorem target_deg_two (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) (h2 : AtMostTwo x F) (hu : IsTarget x F u) {p q r : V}
    (hp : IsTarget x F p) (hq : IsTarget x F q) (hr : IsTarget x F r) (up : (orthGraph x).Adj u p) (uq : (orthGraph x).Adj u q)
    (ur : (orthGraph x).Adj u r) : p = q ∨ p = r ∨ q = r := by
  by_contra hno
  push Not at hno
  exact not_three h2 (same_base_of_path h hC hT hu hp hq hno.1 up uq) (same_base_of_path h hC hT hu hp hr hno.2.1 up ur) hno.1 hno.2.1 hno.2.2
    (targets_distinct h hT)

/-- **No three targets are pairwise adjacent.** -/
theorem no_triangle (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) (hu : IsTarget x F u) (hv : IsTarget x F v) (hw : IsTarget x F w)
    (h1 : (orthGraph x).Adj u v) (h2 : (orthGraph x).Adj u w) (h3 : (orthGraph x).Adj v w) : False := by
  obtain ⟨A, a, b, -, s, s'⟩ := same_base_of_path h hC hT hu hv hw h3.1 h1 h2
  exact same_base_not_adj h hT s s' h3

/-- **No path on five different targets.** -/
theorem no_path_five (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) (h2 : AtMostTwo x F) {p₁ p₂ p₃ p₄ p₅ : V} (t₁ : IsTarget x F p₁)
    (t₂ : IsTarget x F p₂) (t₃ : IsTarget x F p₃) (t₄ : IsTarget x F p₄) (t₅ : IsTarget x F p₅) (e₁ : (orthGraph x).Adj p₁ p₂)
    (e₂ : (orthGraph x).Adj p₂ p₃) (e₃ : (orthGraph x).Adj p₃ p₄) (e₄ : (orthGraph x).Adj p₄ p₅) (n₁₃ : p₁ ≠ p₃) (n₁₅ : p₁ ≠ p₅)
    (n₃₅ : p₃ ≠ p₅) : False := by
  obtain ⟨A, a, b, hab, s1, s2⟩ := same_base_of_path h hC hT t₂ t₁ t₃ n₁₃ e₁.symm e₂
  exact not_three h2 ⟨A, b, a, hab.symm, s2, s1⟩ (same_base_of_path h hC hT t₄ t₃ t₅ n₃₅ e₃.symm e₄) n₁₃.symm n₃₅ n₁₅ (targets_distinct h hT)

/-- The perpendicularity graph on the targets. -/
def targetGraph (x : V → E) (F : Finset (Finset V)) : SimpleGraph {v // IsTarget x F v} := (orthGraph x).comap Subtype.val

/-- **The graph on the targets consists of paths on at most four vertices**: it has no cycle, no vertex has three neighbours, and no
path has more than three edges. -/
theorem targets_paths (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) (h2 : AtMostTwo x F) :
    (targetGraph x F).IsAcyclic ∧ (∀ v p q r, (targetGraph x F).Adj v p → (targetGraph x F).Adj v q → (targetGraph x F).Adj v r →
      p = q ∨ p = r ∨ q = r) ∧ ∀ v w (p : (targetGraph x F).Walk v w), p.IsPath → p.length ≤ 3 := by
  have hP : ∀ v w (p : (targetGraph x F).Walk v w), p.IsPath → p.length ≤ 3 := by
    intro v w p hp
    match p, hp with
    | .nil, _ => simp
    | .cons _ .nil, _ => simp
    | .cons _ (.cons _ .nil), _ => simp
    | .cons _ (.cons _ (.cons _ .nil)), _ => simp
    | .cons (v := p₂) e₁ (.cons (v := p₃) e₂ (.cons (v := p₄) e₃ (.cons (v := p₅) e₄ q))), hp =>
      have m5 : p₅ ∈ q.support := q.start_mem_support
      simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hp
      obtain ⟨⟨⟨-, k3⟩, -⟩, k1⟩ := hp
      exact (no_path_five h hC hT h2 v.2 p₂.2 p₃.2 p₄.2 p₅.2 e₁ e₂ e₃ e₄ (fun e => k1.2.1 (Subtype.ext e))
        (fun e => k1.2.2.2 (Subtype.ext e ▸ m5)) fun e => k3.2 (Subtype.ext e ▸ m5)).elim
  refine ⟨fun v p hp => ?_, fun v p q r h1 h3 h4 => ?_, hP⟩
  · have hl := hp.three_le_length
    match p, hp, hl with
    | .cons (v := p₂) e₁ q, hp, hl =>
      rw [SimpleGraph.Walk.cons_isCycle_iff] at hp
      have h3 := hP _ _ q hp.1
      rw [SimpleGraph.Walk.length_cons] at hl
      match q, hp.1, h3, hl with
      | .cons e₂ .nil, _, _, hl => simp at hl
      | .cons (v := p₃) e₂ (.cons e₃ .nil), _, _, _ => exact no_triangle h hC hT v.2 p₂.2 p₃.2 e₁ e₃.symm e₂
      | .cons (v := p₃) e₂ (.cons (v := p₄) e₃ (.cons e₄ .nil)), hq, _, _ =>
        simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, not_or] at hq
        exact noSquare' h (fun e => hq.1.2.2.1 (Subtype.ext e).symm) (fun e => hq.2.2.1 (Subtype.ext e)) e₁ e₂ e₃ e₄
      | .cons e₂ (.cons e₃ (.cons e₄ (.cons e₅ q))), _, h3, _ => simp at h3; omega
  · rcases target_deg_two h hC hT h2 v.2 p.2 q.2 r.2 h1 h3 h4 with k | k | k
    exacts [Or.inl (Subtype.ext k), Or.inr (Or.inl (Subtype.ext k)), Or.inr (Or.inr (Subtype.ext k))]
where
  noSquare' (h : Listed x F) {p₁ p₂ p₃ p₄ : V} (n₁₃ : p₁ ≠ p₃) (n₂₄ : p₂ ≠ p₄) (e₁ : (orthGraph x).Adj p₁ p₂) (e₂ : (orthGraph x).Adj p₂ p₃)
    (e₃ : (orthGraph x).Adj p₃ p₄) (e₄ : (orthGraph x).Adj p₄ p₁) : False :=
    n₂₄ (common h n₁₃ e₁ e₂.symm e₄.symm e₃)

/-! ### Mutual pairs, alternation -/

/-- **A mutual pair is isolated among the targets.** -/
theorem mutual_isolated (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (s' : Source x F B v a) (hw : IsTarget x F w)
    (k : (orthGraph x).Adj a w) : w = v := by
  refine (s.near w k).resolve_left fun hwA => ?_
  obtain ⟨D, b, r⟩ := hw
  have p1 := target_private h hT s' k
  have hp := (mult_pos (v := w)).2 ⟨A, s.base, hwA⟩
  obtain ⟨g, k1, k2, k3⟩ := mate_two_extra h hT r s.base hwA s.mem k.1 (by omega) v
  exact (s.near g k1).elim k2 k3

/-- Two adjacent targets that are not a mutual pair, with their sources in different bases. -/
theorem sources_apart (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (s' : Source x F D b w) (hvw : (orthGraph x).Adj v w)
    (hm : ¬(a = w ∧ b = v)) : A ≠ D ∧ a ≠ b ∧ ¬(orthGraph x).Adj a b := by
  have hAD : A ≠ D := by rintro rfl; exact same_base_not_adj h hT s s' hvw
  refine ⟨hAD, by rintro rfl; exact hAD (s.base_unique s'), fun k => hm ?_⟩
  exact (adjacent_mutual s s' hAD k).symm

/-- **On a path of three targets the source bases alternate**, and after deleting the two bases so do the values: exactly one of two
consecutive targets is 1 in every colouring, and both patterns occur. -/
theorem path_alternates (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) {p₁ p₂ p₃ : V} (t₁ : IsTarget x F p₁)
    (t₂ : IsTarget x F p₂) (t₃ : IsTarget x F p₃) (e₁ : (orthGraph x).Adj p₁ p₂) (e₂ : (orthGraph x).Adj p₂ p₃) (n₁₃ : p₁ ≠ p₃) :
    ∃ A D a₁ a₂ a₃, A ≠ D ∧ Source x F A a₁ p₁ ∧ Source x F D a₂ p₂ ∧ Source x F A a₃ p₃ ∧
      (∀ c, Colours (orthGraph x) ((F.erase A).erase D) c → (p₁ ∈ c ↔ p₂ ∉ c) ∧ (p₂ ∈ c ↔ p₃ ∉ c)) ∧
      (∃ c, Colours (orthGraph x) ((F.erase A).erase D) c ∧ p₁ ∈ c) ∧ ∃ c, Colours (orthGraph x) ((F.erase A).erase D) c ∧ p₂ ∈ c := by
  obtain ⟨A, a₁, a₃, -, s1, s3⟩ := same_base_of_path h hC hT t₂ t₁ t₃ n₁₃ e₁.symm e₂
  obtain ⟨D, a₂, s2⟩ := t₂
  -- not a mutual pair, since `p₂` has two neighbours that are targets
  have m1 : ¬(a₁ = p₂ ∧ a₂ = p₁) := by
    rintro ⟨rfl, rfl⟩; exact n₁₃ (mutual_isolated h hT s1 s2 t₃ e₂).symm
  have m3 : ¬(a₃ = p₂ ∧ a₂ = p₃) := by
    rintro ⟨rfl, rfl⟩; exact n₁₃ (mutual_isolated h hT s3 s2 t₁ e₁.symm)
  obtain ⟨hAD, k1, k2⟩ := sources_apart h hT s1 s2 e₁ m1
  obtain ⟨-, k3, k4⟩ := sources_apart h hT s3 s2 e₂.symm m3
  obtain ⟨-, ⟨c, hc, o1, -⟩, ⟨c', hc', -, o2⟩⟩ := two_targets h hT s1 s2 k1 k2
  refine ⟨A, D, a₁, a₂, a₃, hAD, s1, s2, s3, fun c hc => ⟨⟨fun k k' => hc.indep _ k _ k' e₁, fun k => ?_⟩, ⟨fun k k' => hc.indep _ k _ k' e₂,
    fun k => ?_⟩⟩, ⟨c, hc, by simpa using o1⟩, c', hc', by simpa using o2⟩
  · exact (not_both_zero h s1 s2 k1 k2 hc).resolve_right k
  · exact (not_both_zero h s3 s2 k3 k4 hc).resolve_left k

/-- **On a path of four targets** the source bases are `A, D, A, D` with `A ≠ D`. -/
theorem path_four_bases (h : Listed x F) (hC : Covered F) (hT : F.card ≤ 11) {p₁ p₂ p₃ p₄ : V} (t₁ : IsTarget x F p₁)
    (t₂ : IsTarget x F p₂) (t₃ : IsTarget x F p₃) (t₄ : IsTarget x F p₄) (e₁ : (orthGraph x).Adj p₁ p₂) (e₂ : (orthGraph x).Adj p₂ p₃)
    (e₃ : (orthGraph x).Adj p₃ p₄) (n₁₃ : p₁ ≠ p₃) (n₂₄ : p₂ ≠ p₄) :
    ∃ A D a₁ a₂ a₃ a₄, A ≠ D ∧ Source x F A a₁ p₁ ∧ Source x F D a₂ p₂ ∧ Source x F A a₃ p₃ ∧ Source x F D a₄ p₄ := by
  obtain ⟨A, D, a₁, a₂, a₃, hAD, s1, s2, s3, -⟩ := path_alternates h hC hT t₁ t₂ t₃ e₁ e₂ n₁₃
  obtain ⟨B, b, a₄, -, r2, s4⟩ := same_base_of_path h hC hT t₃ t₂ t₄ n₂₄ e₂.symm e₃
  obtain rfl := targets_distinct h hT s2 r2
  obtain rfl := s2.base_unique r2
  exact ⟨A, D, a₁, a₂, a₃, a₄, hAD, s1, s2, s3, s4⟩

end SeparatedTargets
