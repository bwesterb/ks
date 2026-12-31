import ElevenThrough28.Cases
import TenRequired.Main

/-!
# At most 28 rays with at most eleven bases are colourable: main theorems

`K : ContactLimits` is the only hypothesis (057g, 057h, 057i, 057k).
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ElevenThrough28

open EndPrices TwoMoreLines
open EndpointCaps (Sh mem_Sh)

variable {V : Type} [Fintype V] {x : V → E}

/-- Every ray in a base, eleven bases: at least 29 rays. -/
theorem covered_card (K : ContactLimits) (S : Covered11 x) : 29 ≤ Fintype.card V := by
  by_contra hn
  obtain ⟨c1, c2⟩ := counts (G := orthGraph x) S.flat
  have : numShared (orthGraph x) = (Sh (orthGraph x)).card := by unfold numShared Sh; congr
  rw [S.eleven] at c2
  exact no_centres K S (by omega) (by omega)

/-- The rays that lie in a base. -/
abbrev Cov (x : V → E) : Type := {v : V // ∃ t ∈ bases (orthGraph x), v ∈ t}

theorem cov_adj (u v : Cov x) : (orthGraph fun v : Cov x => x v.1).Adj u v ↔ (orthGraph x).Adj u.1 v.1 := by
  show (u ≠ v ∧ _) ↔ (u.1 ≠ v.1 ∧ _); rw [Ne, Ne, Subtype.ext_iff]

theorem mem_clique {W : Type} {D : Fintype W} {D' : DecidableEq W} {G : SimpleGraph W} {D'' : DecidableRel G.Adj} (t : Finset W) :
    t ∈ @SimpleGraph.cliqueFinset W G D D' D'' 3 ↔ G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff

/-- A base, as a base of these rays. -/
theorem cov_base {p q r : V} (pq : (orthGraph x).Adj p q) (pr : (orthGraph x).Adj p r) (qr : (orthGraph x).Adj q r) (p' q' r' : Cov x) (hp : p'.1 = p)
    (hq : q'.1 = q) (hr : r'.1 = r) : ({p', q', r'} : Finset (Cov x)) ∈ bases (orthGraph fun v : Cov x => x v.1) := by
  subst hp hq hr
  convert base_of ((cov_adj p' q').2 pq) ((cov_adj p' r').2 pr) ((cov_adj q' r').2 qr)

/-- The bases of the rays that lie in a base are the same. -/
theorem card_bases_cov : (bases (orthGraph fun v : Cov x => x v.1)).card = (bases (orthGraph x)).card := by
  refine Finset.card_bij (fun t _ => t.image Subtype.val) ?_ ?_ ?_
  · intro t ht
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 (mem_bases.1 ht)
    simp only [Finset.image_insert, Finset.image_singleton]
    exact base_of ((cov_adj p q).1 pq) ((cov_adj p r).1 pr) ((cov_adj q r).1 qr)
  · intro s _ t _ h
    exact Finset.image_injective Subtype.val_injective h
  · intro t ht
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 (mem_bases.1 ht)
    have m : ∀ u ∈ ({p, q, r} : Finset V), ∃ t ∈ bases (orthGraph x), u ∈ t := fun u hu => ⟨_, ht, hu⟩
    refine ⟨_, cov_base pq pr qr ⟨p, m p (by simp)⟩ ⟨q, m q (by simp)⟩ ⟨r, m r (by simp)⟩ rfl rfl rfl, ?_⟩
    simp only [Finset.image_insert, Finset.image_singleton]

/-- The rays that lie in a base are uncolourable by themselves: the others can have the value 0. -/
theorem cov_ks (h : IsKS x) : IsKS fun v : Cov x => x v.1 := by
  refine ⟨fun v => h.ne_zero _, fun v w hvw => h.not_parallel _ _ fun e => hvw (Subtype.ext e), fun c hc => ?_⟩
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := h.uncolourable (Subtype.val '' c) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact hc a ha b hb fun e => hab (e ▸ rfl))
  have hb : ({u, v, w} : Finset V) ∈ bases (orthGraph x) := base_of ⟨uv, o1⟩ ⟨uw, o2⟩ ⟨vw, o3⟩
  refine ⟨⟨u, _, hb, by simp⟩, ⟨v, _, hb, by simp⟩, ⟨w, _, hb, by simp⟩, fun e => uv (congrArg Subtype.val e), fun e => uw (congrArg Subtype.val e),
    fun e => vw (congrArg Subtype.val e), o1, o2, o3, fun k => n1 ⟨_, k, rfl⟩, fun k => n2 ⟨_, k, rfl⟩, fun k => n3 ⟨_, k, rfl⟩⟩

theorem cov_covered (h : IsKS x) (h11 : (bases (orthGraph x)).card ≤ 11) : Covered11 fun v : Cov x => x v.1 := by
  have hk := cov_ks h
  refine ⟨hk, fun v => ?_, ?_⟩
  · obtain ⟨t, ht, hv⟩ := v.2
    obtain ⟨q, r, vq, vr, qr, e⟩ := tri_mem (mem_bases.1 ht) hv
    have hb := cov_base vq vr qr v ⟨q, t, ht, by rw [e]; simp⟩ ⟨r, t, ht, by rw [e]; simp⟩ rfl rfl rfl
    exact ⟨_, hb, by simp⟩
  · have h1 := TenRequired.eleven_bases _ hk
    have h2 := card_bases_cov (x := x)
    have h3 : 11 ≤ (bases (orthGraph fun v : Cov x => x v.1)).card := 
      h1.trans (Finset.card_le_card fun t ht => mem_bases.2 ((mem_clique _).1 ht))
    omega

/-- **Uncolourable, at most eleven bases: at least 29 rays lie in a base.** -/
theorem covered29 (K : ContactLimits) : Covered29 := by
  intro V _ x h h11
  have := covered_card K (cov_covered h h11)
  rwa [Fintype.card_subtype] at this

/-- **The theorem of 056p.** -/
theorem colourable28 (K : ContactLimits) : Colourable28 := by
  intro V _ x h0 hp hn h11
  by_contra hno
  push Not at hno
  have hk : IsKS x := by
    refine ⟨h0, hp, fun c hc => ?_⟩
    by_contra hu
    refine hno c ⟨hc, fun t ht => ?_⟩
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 (mem_bases.1 ht)
    by_contra hv
    push Not at hv
    exact hu ⟨p, q, r, pq.1, pr.1, qr.1, pq.2, pr.2, qr.2, hv p (by simp), hv q (by simp), hv r (by simp)⟩
  have := covered29 K x hk h11
  have := this.trans (Finset.card_le_univ _)
  omega

end ElevenThrough28
