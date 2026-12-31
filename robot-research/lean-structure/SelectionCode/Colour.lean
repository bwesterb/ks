import SelectionCode.Code

/-!
# Three-colourings are planes in the code (082b, section 1)
-/

namespace SelectionCode

/-- The colour of a pair of bits. -/
def enc (x y : F2) : Fin 3 := if y = 0 then 0 else if x = 0 then 1 else 2

lemma enc_ne : ∀ x y z w : F2, ¬(x = 0 ∧ z = 0) → ¬(y = 0 ∧ w = 0) → ¬(x + y = 0 ∧ z + w = 0) → enc x y ≠ enc z w := by
  intro x y z w
  rcases f2_cases x with rfl | rfl <;> rcases f2_cases y with rfl | rfl <;> rcases f2_cases z with rfl | rfl <;> rcases f2_cases w with rfl | rfl <;> decide

/-- The three nonzero vectors. -/
def p1 : Fin 3 → F2 := ![1, 0, 1]
def p2 : Fin 3 → F2 := ![0, 1, 1]
lemma p_sum : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → p1 i + (p1 j + p1 k) = 0 ∧ p2 i + (p2 j + p2 k) = 0 := by decide
lemma p_ne : ∀ i j : Fin 3, i ≠ j → ∀ a b : F2, a * p1 i + b * p2 i = 0 → a * p1 j + b * p2 j = 0 → a = 0 ∧ b = 0 := by decide

open Classical Module TriangleRules

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)}

/-- Joined rays are together at a site. -/
lemma site_of {a b : V} (h : G.Adj a b) : ∃ F ∈ sites G T, a ∈ F ∧ b ∈ F := by
  by_cases h' : ∃ t ∈ T, a ∈ t ∧ b ∈ t
  · obtain ⟨t, ht, h1, h2⟩ := h'; exact ⟨t, mem_sites.2 (Or.inl ht), h1, h2⟩
  · push Not at h'
    exact ⟨{a, b}, mem_sites.2 (Or.inr (mem_extra.2 ⟨a, b, h, rfl, fun t ht hh => h' t ht hh.1 hh.2⟩)), by simp, by simp⟩

/-- A site has two joined rays. -/
lemma pair_of (hT : Tri G T) {F : Finset V} (hF : F ∈ sites G T) : ∃ a ∈ F, ∃ b ∈ F, G.Adj a b := by
  rcases mem_sites.1 hF with hF | hF
  · obtain ⟨a, b, c, ab, -, -, rfl⟩ := three_of hT hF; exact ⟨a, by simp, b, by simp, ab⟩
  · obtain ⟨a, b, ab, rfl, -⟩ := mem_extra.1 hF; exact ⟨a, by simp, b, by simp, ab⟩

/-- A word that vanishes at two joined rays vanishes at every site that contains them. -/
lemma hole_of (hT : Tri G T) {F : Finset V} (hF : F ∈ sites G T) {a b : V} (ha : a ∈ F) (hb : b ∈ F) (ab : a ≠ b) {w : V → F2} (hw : w ∈ code T) (h1 : w a = 0) (h2 : w b = 0) : Hole w F := by
  rcases mem_sites.1 hF with hF | hF
  · have s := hw F hF
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := three_of hT hF
    rw [sum_three pq.ne pr.ne qr.ne] at s
    simp only [Hole, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at ha hb ⊢
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all
  · obtain ⟨p, q, pq, rfl, -⟩ := mem_extra.1 hF
    simp only [Hole, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

/-- **A proper three-colouring exists exactly if the code contains a plane that keeps its two dimensions at every site.**  (One site is needed: without right angles there is nothing to colour.) -/
theorem three_iff (hT : Tri G T) (hne : (sites G T).Nonempty) :
    Three G ↔ ∃ D ≤ code T, finrank F2 D = 2 ∧ ∀ F ∈ sites G T, finrank F2 (symbols D F) = 2 := by
  constructor
  · rintro ⟨k, hk⟩
    let Ψ : (F2 × F2) →ₗ[F2] V → F2 :=
      { toFun := fun q v => q.1 * p1 (k v) + q.2 * p2 (k v)
        map_add' := fun q r => by funext v; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
        map_smul' := fun q r => by funext v; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have inj : ∀ F ∈ sites G T, Function.Injective ((LinearMap.funLeft F2 F2 (Subtype.val : F → V)).comp Ψ) := by
      intro F hF
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨a, ha, b, hb, ab⟩ := pair_of hT hF
      obtain ⟨e1, e2⟩ := p_ne _ _ (hk a b ab) q.1 q.2 (congrFun hq ⟨a, ha⟩) (congrFun hq ⟨b, hb⟩)
      exact Prod.ext e1 e2
    have two : finrank F2 (F2 × F2) = 2 := by simp
    refine ⟨LinearMap.range Ψ, ?_, ?_, fun F hF => ?_⟩
    · rintro _ ⟨q, rfl⟩ t ht
      obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := three_of hT ht
      rw [sum_three ab.ne ac.ne bc.ne]
      obtain ⟨h1, h2⟩ := p_sum _ _ _ (hk a b ab) (hk a c ac) (hk b c bc)
      change q.1 * p1 (k a) + q.2 * p2 (k a) + (q.1 * p1 (k b) + q.2 * p2 (k b) + (q.1 * p1 (k c) + q.2 * p2 (k c))) = 0
      linear_combination q.1 * h1 + q.2 * h2
    · obtain ⟨F, hF⟩ := hne
      rw [LinearMap.finrank_range_of_inj, two]
      exact fun q r e => inj F hF (by simp [e])
    · unfold symbols
      rw [← LinearMap.range_comp, LinearMap.finrank_range_of_inj (inj F hF), two]
  · rintro ⟨D, hD, h2, h⟩
    let B := finBasisOfFinrankEq F2 D h2
    -- no nonzero member of `D` vanishes at a site
    have inj : ∀ F ∈ sites G T, ∀ w ∈ D, Hole w F → w = 0 := by
      intro F hF w hw hh
      have r := LinearMap.finrank_range_add_finrank_ker ((LinearMap.funLeft F2 F2 (Subtype.val : F → V)).domRestrict D)
      rw [LinearMap.range_domRestrict, show finrank F2 (D.map (LinearMap.funLeft F2 F2 (Subtype.val : F → V))) = 2 from h F hF, h2] at r
      have k0 : LinearMap.ker ((LinearMap.funLeft F2 F2 (Subtype.val : F → V)).domRestrict D) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
      have : (⟨w, hw⟩ : D) ∈ LinearMap.ker ((LinearMap.funLeft F2 F2 (Subtype.val : F → V)).domRestrict D) := by
        rw [LinearMap.mem_ker]; funext v; exact hh v.1 v.2
      rw [k0, Submodule.mem_bot] at this
      exact congrArg Subtype.val this
    have ne : ∀ c0 c1 : F2, ¬(c0 = 0 ∧ c1 = 0) → (c0 • B 0 + c1 • B 1 : D) ≠ 0 := by
      intro c0 c1 n e
      have := Fintype.linearIndependent_iff.1 B.linearIndependent ![c0, c1] (by simpa [Fin.sum_univ_two] using e)
      exact n ⟨this 0, this 1⟩
    refine ⟨fun v => enc ((B 0).1 v) ((B 1).1 v), fun a b ab => ?_⟩
    obtain ⟨F, hF, ha, hb⟩ := site_of (T := T) ab
    have key : ∀ w : D, w.1 a = 0 ∧ w.1 b = 0 → w = 0 := fun w hw => Subtype.ext (inj F hF w.1 w.2 (hole_of hT hF ha hb ab.ne (hD w.2) hw.1 hw.2))
    refine enc_ne _ _ _ _ (fun hw => ?_) (fun hw => ?_) fun hw => ?_
    · exact ne 1 0 (by decide) (by rw [key (B 0) hw]; simp)
    · exact ne 0 1 (by decide) (by rw [key (B 1) hw]; simp)
    · exact ne 1 1 (by decide) (by rw [one_smul, one_smul]; exact key _ hw)

end SelectionCode
