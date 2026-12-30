import NoFourTies.Sign
import AtMost37.Main
import BowTies.Main

/-!
# Four bow-ties and three loose bases: the theorems

The finite statement `FiniteCheck lo` is a hypothesis; everything else is proved.
-/

namespace NoFourTies

open Classical TriangleRules
open AtMost37 (P Layout at_ at_bijective wp)
open BowTies ThreeLoose EndPrices

set_option linter.deprecated false

/-- The places of the loose bases and of the bow-ties. -/
def Lp (j a : Fin 3) : P := .l j a
def Wp (i : Fin 4) : Fin 5 → P := ![.c i, .w i 0 0, .w i 0 1, .w i 1 0, .w i 1 1]

theorem at_places : ∀ p, at_ Lp Wp p = p := by
  rintro (i | ⟨i, h, a⟩ | ⟨j, a⟩)
  · rfl
  · fin_cases h <;> fin_cases a <;> rfl
  · rfl

section
theorem at_Wp {V : Type} (L : Fin 3 → Fin 3 → V) (W : Fin 4 → Fin 5 → V) (i : Fin 4) (a : Fin 5) :
    at_ L W (Wp i a) = W i a := by fin_cases a <;> rfl

variable {V : Type} [Fintype V] {x : V → E} {L : Fin 3 → Fin 3 → V} {W : Fin 4 → Fin 5 → V}

/-- The same rays, listed by their places. -/
theorem pieces_places (hx : IsRays x) (hP : Pieces x L W) : Pieces (x ∘ at_ L W) Lp Wp := by
  have inj := (at_bijective hx hP).1
  have injW : ∀ i, Function.Injective (Wp i) := fun i a b h => (hP.bowtie i).different (by
    rw [← at_Wp L W, ← at_Wp L W, h])
  have tr : ∀ B : Fin 3 → P, IsBase x (fun i => at_ L W (B i)) → IsBase (x ∘ at_ L W) B := fun _ h => h
  refine ⟨fun j => hP.base j, fun i => ⟨injW i, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine tr _ ?_
    convert (hP.bowtie i).base₁ using 1
    funext a; fin_cases a; exacts [at_Wp L W i 0, at_Wp L W i 1, at_Wp L W i 2]
  · refine tr _ ?_
    convert (hP.bowtie i).base₂ using 1
    funext a; fin_cases a; exacts [at_Wp L W i 0, at_Wp L W i 3, at_Wp L W i 4]
  · intro j k h a b e
    exact h (by injection e)
  · intro j i a b e
    exact hP.apart_LW j i a b (by rw [← at_Wp L W i b, ← e]; rfl)
  · intro i k h a b e
    exact hP.apart_WW i k h a b (by rw [← at_Wp L W i a, ← at_Wp L W k b, e])
  · intro p
    rcases hP.cover (at_ L W p) with ⟨j, a, h⟩ | ⟨i, a, h⟩
    · exact .inl ⟨j, a, inj h⟩
    · exact .inr ⟨i, a, inj (h.trans (at_Wp L W i a).symm)⟩
  · intro T hT
    rcases hP.only (fun i => at_ L W (T i)) hT with ⟨j, h⟩ | ⟨i, k, h⟩
    · exact .inl ⟨j, fun a => (h a).imp fun a' e => inj e⟩
    · exact .inr ⟨i, k, fun a => (h a).imp fun a' e => ⟨e.1, inj (e.2.trans (at_Wp L W i a').symm)⟩⟩

end

theorem layout_places {y : P → E} (h : IsKS y) (hP : Pieces y Lp Wp) :
    Layout (orthGraph y) (Equiv.refl P) := by
  have hx := h.isRays
  obtain ⟨hf, hT⟩ := AtMost37.flat_eleven hx hP
  have hN : NoSquare (orthGraph y) := noSquare_of h.embedding
  have := AtMost37.layout_of_pieces hx hP fun v u hvu => by
    have := pair_flat hf hN hvu (four_left h.embedding h.uncol hvu)
    omega
  convert this
  exact Equiv.ext fun p => (at_places p).symm

/-- A colouring of the graph of right angles is a colouring of the rays. -/
theorem colouring_of {V : Type} {x : V → E} (hx : IsRays x) (h : Colourable (orthGraph x)) :
    ∃ c : Set V, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ¬Orth x v w) ∧ ∀ B : Fin 3 → V, IsBase x B → ∃ i, B i ∈ c := by
  obtain ⟨c, h1, h2⟩ := h
  refine ⟨c, fun v hv w hw hne o => h1 v hv w hw ⟨hne, o⟩, fun B hB => ?_⟩
  have adj : ∀ i j, i ≠ j → (orthGraph x).Adj (B i) (B j) := fun i j hij =>
    ⟨fun e => hij (IsBase.inj hx hB e), hB i j hij⟩
  rcases h2 _ _ _ (adj 0 1 (by decide)) (adj 0 2 (by decide)) (adj 1 2 (by decide)) with h | h | h
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

/-- **General form**: `R` any property that all systems of this shape without a colouring have; the finite statement
is needed only for graphs with `R`. -/
theorem alwaysColouring_on {R : SimpleGraph P → Prop} (hF : FiniteCheckOn R) (hR : HoldsForSystems R) :
    AlwaysColouring := by
  intro V _ x hx L W hP
  by_contra hno
  have hks : IsKS x := isKS_iff.2 ⟨hx, fun ⟨c, hc⟩ => hno ⟨c, hc.not_orth, fun B hB => hc.meets B hB fun _ => trivial⟩⟩
  let e : P ≃ V := Equiv.ofBijective _ (at_bijective hx hP)
  have hPy := pieces_places hx hP
  have hy : IsRays (x ∘ at_ L W) := ⟨fun p => hx.ne_zero _, fun p q h => hx.not_parallel _ _ fun h' => h (e.injective h')⟩
  have hnoy : ¬∃ c : Set P, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ¬Orth (x ∘ at_ L W) v w) ∧
      ∀ B : Fin 3 → P, IsBase (x ∘ at_ L W) B → ∃ i, B i ∈ c := by
    rintro ⟨c, h1, h2⟩
    have ea : ∀ v, at_ L W (e.symm v) = v := e.apply_symm_apply
    refine hno ⟨{v | e.symm v ∈ c}, fun v hv w hw hne o => h1 _ hv _ hw (fun h => hne (e.symm.injective h)) ?_,
      fun B hB => h2 (fun i => e.symm (B i)) ?_⟩
    · change Orth x (at_ L W (e.symm v)) (at_ L W (e.symm w)); rwa [ea, ea]
    · intro i j hij
      change Orth x (at_ L W (e.symm (B i))) (at_ L W (e.symm (B j))); rw [ea, ea]; exact hB i j hij
  have hksy : IsKS (x ∘ at_ L W) :=
    isKS_iff.2 ⟨hy, fun ⟨c, hc⟩ => hnoy ⟨c, hc.not_orth, fun B hB => hc.meets B hB fun _ => trivial⟩⟩
  rcases hF _ (layout_places hksy hPy) (hR _ hksy hPy) with h | h | h
  · exact hnoy (colouring_of hy h)
  · obtain ⟨v, u, h⟩ := h
    exact StrictOrder.no_cycle (F := E) (by simp) h ⟨_, StrictOrder.embeds_iff.2 hksy.embedding⟩
  · exact signTest _ h ⟨_, hksy.embedding⟩

/-- **Four bow-ties and three loose bases always have a colouring**, if the finite statement holds from `lo`
on and `lo` is a lower bound for the number of extra right angles of a system without a colouring. -/
theorem alwaysColouring_of {lo : ℕ} (hF : FiniteCheck lo) (hE : AtLeast lo) : AlwaysColouring :=
  alwaysColouring_on (R := fun G => lo ≤ numExtra G ∧ numExtra G ≤ 37) (fun G hG h => hF G hG h.1 h.2)
    fun y hy hP => ⟨hE y hy _ _ hP, AtMost37.atMost37Theorem y hy _ _ hP⟩

theorem atLeast32 : AtLeast 32 := fun x h L W hP => SharedWinner.thirtyTwoPieces x h L W hP

/-- **One hypothesis**: the finite statement from 32 on. -/
theorem alwaysColouring (hF : FiniteCheck 32) : AlwaysColouring := alwaysColouring_of hF atLeast32

/-- With the finite statement from 34 on, as in the text; second hypothesis: at least 34 (math-model 026d). -/
theorem alwaysColouring34 (hF : FiniteCheck 34) (h34 : AtLeast 34) : AlwaysColouring := alwaysColouring_of hF h34

theorem finiteCheck_of_crowded {lo : ℕ} (h : Crowded lo) : FiniteCheck lo := fun G hG h1 _ => .inr (h G hG h1)

/-- The same from the finite statement without colourings. -/
theorem alwaysColouring_of_crowded (h : Crowded 32) : AlwaysColouring := alwaysColouring (finiteCheck_of_crowded h)

theorem notThreeLoose_of (h : AlwaysColouring) : NotThreeLoose := by
  intro V _ x hx hn hT hl
  obtain ⟨b, L, W, hP, hb⟩ := ThreeLoose.pieces_of_count hx hl (by omega)
  obtain rfl : b = 4 := by omega
  obtain ⟨c, h1, h2⟩ := h x hx.ks.isRays L W hP
  exact (isKS_iff.1 hx.ks).2 ⟨c, fun _ _ => trivial, h1, fun T hT _ => h2 T hT⟩

theorem notThreeLoose (hF : FiniteCheck 32) : NotThreeLoose := notThreeLoose_of (alwaysColouring hF)

end NoFourTies
