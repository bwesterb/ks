import ThreeExtraEnds.Fives2
import ThreeExtraEnds.RowG0
import ThreeExtraEnds.RowG1
import ThreeExtraEnds.RowG2

/-!
# `h` and `g` in the same part of five bases, another part of five bases, three single bases; `Loose.same_fives`

The row lemmas are written by gen_fives2.py: the points are the rays of the three single bases, the five rays of the two bases through `h`,
and the five boundary rays of the other part `K`; `q` is not used, and the ray of `F` is safe for `h`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Classical
open SharedDegree TwoExtraEnds
open NoFourfold (NoSquare)

namespace ThreeExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g p q : V}
variable {P : Finset (Finset (Finset V))} {F K : Finset (Finset V)}

theorem five_list {X : Finset V} (h5 : X.card = 5) : ∃ v₀ v₁ v₂ v₃ v₄, [v₀, v₁, v₂, v₃, v₄].Nodup ∧ ∀ v ∈ [v₀, v₁, v₂, v₃, v₄], v ∈ X := by
  have h1 : X.toList.length = 5 := by rw [Finset.length_toList, h5]
  have h2 := X.nodup_toList
  have h3 : ∀ v ∈ X.toList, v ∈ X := fun v => Finset.mem_toList.1
  match hl : X.toList with
  | [a, b, c, d, e] => rw [hl] at h2 h3; exact ⟨a, b, c, d, e, h2, h3⟩
  | [] => rw [hl] at h1; simp at h1
  | [_] => rw [hl] at h1; simp at h1
  | [_, _] => rw [hl] at h1; simp at h1
  | [_, _, _] => rw [hl] at h1; simp at h1
  | [_, _, _, _] => rw [hl] at h1; simp at h1
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => rw [hl] at h1; simp at h1

namespace Loose
variable (L : Loose G T h g p q P F F)
include L

/-- `h` and `g` in a part of five bases: which rays are safe. -/
theorem okS (h5 : F.card = 5) {c : Set V} {u : V} (hu : IsBoundary F u) (hp : p ∈ c → Two.Safe h F u) (hq : q ∈ c → Two.Safe g F u) : SafeR (Ok h g p q c) F u := by
  obtain ⟨A, hA, huA⟩ := hu.1
  have at' : ∀ {w}, Two.Safe w F u → Matchable (Use (· ≠ w)) (F.erase A) := fun ⟨_, B, hB, huB, hM⟩ => hu.2 B hB A hA huB huA ▸ hM
  refine ⟨hu, A, hA, huA, ?_⟩
  have mono : ∀ {R R' : V → Prop}, (∀ v, R v → R' v) → Matchable (Use R) (F.erase A) → Matchable (Use R') (F.erase A) := fun hR ⟨m, hm⟩ => ⟨m, fun B hB => by
    obtain ⟨a1, ⟨a2, v, a3, a4⟩, a5⟩ := hm B hB; exact ⟨a1, ⟨a2, v, hR v a3, a4⟩, a5⟩⟩
  by_cases a : p ∈ c <;> by_cases b : q ∈ c
  · exact mono (fun v hv => ⟨fun _ => hv.1, fun _ => hv.2⟩) (L.two.uniq L.strict L.hF h5 hA (at' (hp a)) (at' (hq b)))
  · exact mono (fun v hv => ⟨fun _ => hv, fun e => absurd e b⟩) (at' (hp a))
  · exact mono (fun v hv => ⟨fun e => absurd e a, fun _ => hv⟩) (at' (hq b))
  · exact mono (R := fun _ => True) (fun v hv => ⟨fun e => absurd e a, fun e => absurd e b⟩)
      (matchable_use (L.strict.critical F L.hF A hA) fun v hv => absurd trivial hv)

section Same
variable (hK : K ∈ P.erase F) (hF5 : F.card = 5 ∧ (bd F).card = 5) (hK5 : K.card = 5 ∧ (bd K).card = 5)

omit L in
theorem mem_O' {D : Finset (Finset V)} : D ∈ (P.erase F).erase K ↔ D ∈ P ∧ D ≠ F ∧ D ≠ K := by simp only [Finset.mem_erase]; tauto

theorem fin' {c : Set V} (hc : Ind G c) (hf : ∃ u ∈ c, SafeR (Ok h g p q c) F u) (h1 : ∃ v ∈ bd K, v ∈ c) (h2 : ∀ D ∈ (P.erase F).erase K, ∃ v ∈ bd D, v ∈ c) : False :=
  L.finR hc hf hf fun D hD n _ => by
    by_cases e : D = K
    · exact e ▸ h1
    · exact h2 D (mem_O'.2 ⟨hD, n, e⟩)

include hK hF5 hK5

theorem confS (hO : ∀ D ∈ (P.erase F).erase K, D.card = 1) (h3 : ((P.erase F).erase K).card = 3) :
    ∃ (X : Fin 3 → Finset (Finset V)) (B : Fin 3 → Finset V), (∀ i, X i ∈ (P.erase F).erase K ∧ B i = bd (X i) ∧ B i ∈ T) ∧
    (∀ D ∈ (P.erase F).erase K, ∃ i, D = X i) ∧ FiveFive.Config G (bd F) (bd K) B := by
  obtain ⟨nK, hKP⟩ := Finset.mem_erase.1 hK
  obtain ⟨X, B, -, hX, hbB, hPX, conf⟩ := L.two.config L.strict L.hF hKP nK.symm hF5 hK5 (fun D hD n1 n2 => hO D (mem_O'.2 ⟨hD, n1, n2⟩)) h3
  refine ⟨X, B, fun i => ⟨mem_O'.2 ⟨(hX i).1, (hX i).2.1, (hX i).2.2.1⟩, ?_, (hX i).2.2.2.2⟩, fun D hD => ?_, conf⟩
  · ext v; rw [mem_bd]; refine ⟨hbB i v, fun hv => ?_⟩
    obtain ⟨A, hA, hvA⟩ := hv.1
    rw [(hX i).2.2.2.1, Finset.mem_singleton] at hA; exact hA ▸ hvA
  · obtain ⟨d1, d2, d3⟩ := mem_O'.1 hD
    exact ((hPX D d1).resolve_left d2).resolve_left d3

/-- `p` a boundary ray of `K`: `q` may be anywhere. -/
theorem same_K (hO : ∀ D ∈ (P.erase F).erase K, D.card = 1) (h3 : ((P.erase F).erase K).card = 3) (hp : p ∈ bd K) : False := by
  obtain ⟨nK, hKP⟩ := Finset.mem_erase.1 hK
  obtain ⟨U, hU, hUn⟩ := L.two.nonsafe L.strict L.hF hF5 L.inh
  obtain ⟨c, c1, c2, c3, c4, c5⟩ := L.prescribe hKP nK (Finset.erase_subset U F) (by rw [Finset.card_erase_of_mem hU, hF5.1])
    (fun D hD => by obtain ⟨a, b, d⟩ := mem_O'.1 hD; exact ⟨a, b, d, hO D hD⟩) h3.le (mem_bd.1 hp)
  have hhc : h ∉ c := fun hh => c1 h hh p c2 L.two.adj_h
  refine L.fin' c1 ?_ ⟨p, hp, c2⟩ c5
  by_cases hq : q ∈ c
  · have hgc : g ∉ c := fun hh => c1 g hh q hq L.two.adj_g
    obtain ⟨A, hA, hM⟩ := L.two.both_safe L.strict L.hF hF5 L.inh L.ing
    obtain ⟨u, u1, u2, B, hB, huB, m, hm⟩ := L.two.safe_inR L.strict L.hF hF5.1 hA hM (U := U) (fun ⟨m, hm⟩ => hUn ⟨m, fun B hB => by
      obtain ⟨a1, ⟨a2, v, a3, a4⟩, a5⟩ := hm B hB; exact ⟨a1, ⟨a2, v, a3.1, a4⟩, a5⟩⟩) c1 (fun v hv => ⟨fun e => hhc (e ▸ hv), fun e => hgc (e ▸ hv)⟩) c4
    exact ⟨u, u1, u2, B, hB, huB, m, fun B hB => by
      obtain ⟨a1, ⟨a2, v, a3, a4⟩, a5⟩ := hm B hB; exact ⟨a1, ⟨a2, v, ⟨fun _ => a3.1, fun _ => a3.2⟩, a4⟩, a5⟩⟩
  · obtain ⟨u, u1, u2⟩ := L.two.safe_in L.strict L.hF hF5.1 L.inh hUn c1 hhc c4
    exact ⟨u, u1, L.okS hF5.1 u2.1 (fun _ => u2) fun e => absurd e hq⟩

/-- `p` and `q` in no other part. -/
theorem same_none (hO : ∀ D ∈ (P.erase F).erase K, D.card = 1) (h3 : ((P.erase F).erase K).card = 3) (hp : p ∉ bd K) (hq : q ∉ bd K)
    (hp' : ∀ D ∈ (P.erase F).erase K, p ∉ bd D) (hq' : ∀ D ∈ (P.erase F).erase K, q ∉ bd D) : False := by
  obtain ⟨X, B, hX, hall, conf⟩ := L.confS hK hF5 hK5 hO h3
  obtain ⟨u, hu, v, hv, huv, hsol⟩ := conf.exists_choice
  obtain ⟨c, hc, huc, hvc, hcc, hBc⟩ := Two.of_solved huv hsol
  refine L.fin' hc ⟨u, huc, L.okS hF5.1 (mem_bd.1 hu) (fun hpc => ?_) fun hqc => ?_⟩ ⟨v, hv, hvc⟩ fun D hD => ?_
  · rcases hcc p hpc with e | e | ⟨j, hj⟩
    · exact e ▸ L.two.safe_z L.strict L.hF hF5.1 L.two.adj_h L.two.away_h (e ▸ mem_bd.1 hu)
    · exact absurd (e ▸ hv) hp
    · exact absurd ((hX j).2.1 ▸ hj) (hp' _ (hX j).1)
  · rcases hcc q hqc with e | e | ⟨j, hj⟩
    · exact e ▸ L.two.swap.safe_z L.strict L.hF hF5.1 L.two.adj_g L.two.away_g (e ▸ mem_bd.1 hu)
    · exact absurd (e ▸ hv) hq
    · exact absurd ((hX j).2.1 ▸ hj) (hq' _ (hX j).1)
  · obtain ⟨j, rfl⟩ := hall D hD
    obtain ⟨a, a1, a2⟩ := hBc j
    exact ⟨a, (hX j).2.1 ▸ a1, a2⟩

/-- `p` in a single base, `q` in no other part. -/
theorem same_pB (hO : ∀ D ∈ (P.erase F).erase K, D.card = 1) (h3 : ((P.erase F).erase K).card = 3) {K₁ : Finset (Finset V)} (m1 : K₁ ∈ (P.erase F).erase K) (hp : p ∈ bd K₁)
    (hq : q ∉ bd K) (hq' : ∀ D ∈ (P.erase F).erase K, q ∉ bd D) : False := by
  have hF := L.hF
  obtain ⟨X, B, hX, hall, conf⟩ := L.confS hK hF5 hK5 hO h3
  obtain ⟨i, rfl⟩ := hall K₁ m1
  rw [← (hX i).2.1] at hp
  obtain ⟨A₁, hA1, A₂, hA2, n', k1, k2⟩ := id L.inh
  obtain ⟨u₀, hu0, hb0⟩ := L.two.one_each L.strict hF hF5 A₁ hA1
  obtain ⟨u₁, hu1, hb1⟩ := L.two.one_each L.strict hF hF5 A₂ hA2
  obtain ⟨u, hu, v, hv, huv, hsol⟩ := exists_choice_two conf (p₀ := u₀) (p₁ := u₁)
    (fun e => n' (hb0.2 _ hA1 _ hA2 hu0 (e ▸ hu1))) (mem_bd.2 hb0) (mem_bd.2 hb1) (i₀ := i)
    (L.two.far L.strict hF L.inh L.two.adj_h L.two.away_h (hX i).2.2 hp hA1 k1 hu0 hb0) (L.two.far L.strict hF L.inh L.two.adj_h L.two.away_h (hX i).2.2 hp hA2 k2 hu1 hb1)
  obtain ⟨c, hc, huc, hvc, hcc, hBc⟩ := Two.of_solved huv hsol
  have hS : Two.Safe h F u := by
    rcases hu with rfl | rfl
    · exact ⟨hb0, A₁, hA1, hu0, L.two.safe_end L.strict hF hA1 k1⟩
    · exact ⟨hb1, A₂, hA2, hu1, L.two.safe_end L.strict hF hA2 k2⟩
  refine L.fin' hc ⟨u, huc, L.okS hF5.1 hS.1 (fun _ => hS) fun hqc => ?_⟩ ⟨v, hv, hvc⟩ fun D hD => ?_
  · rcases hcc q hqc with e | e | ⟨j, hj⟩
    · exact e ▸ L.two.swap.safe_z L.strict L.hF hF5.1 L.two.adj_g L.two.away_g (e ▸ hS.1)
    · exact absurd (e ▸ hv) hq
    · exact absurd ((hX j).2.1 ▸ hj) (hq' _ (hX j).1)
  · obtain ⟨j, rfl⟩ := hall D hD
    obtain ⟨a, a1, a2⟩ := hBc j
    exact ⟨a, (hX j).2.1 ▸ a1, a2⟩

omit hF5 hK5 in
theorem nodup19' {K₁ K₂ K₃ : Finset (Finset V)} (m1 : K₁ ∈ (P.erase F).erase K) (m2 : K₂ ∈ (P.erase F).erase K) (m3 : K₃ ∈ (P.erase F).erase K)
    (n12 : K₁ ≠ K₂) (n13 : K₁ ≠ K₃) (n23 : K₂ ≠ K₃) {l₁ l₂ l₃ l₄ l₅ : List V} (ha : ∀ v ∈ l₁, v ∈ bd K₁) (hb : ∀ v ∈ l₂, v ∈ bd K₂) (hd : ∀ v ∈ l₃, v ∈ bd K₃)
    (na : l₁.Nodup) (nb : l₂.Nodup) (nd : l₃.Nodup) (nF : l₄.Nodup) (hF : ∀ v ∈ l₄, v ∈ F.biUnion id) (nJ : l₅.Nodup) (hJ : ∀ v ∈ l₅, v ∈ bd K) :
    (l₁ ++ (l₂ ++ (l₃ ++ (l₄ ++ l₅)))).Nodup := by
  obtain ⟨nK, hKP⟩ := Finset.mem_erase.1 hK
  obtain ⟨p1, p2, p3⟩ := mem_O'.1 m1
  obtain ⟨q1, q2, q3⟩ := mem_O'.1 m2
  obtain ⟨r1, r2, r3⟩ := mem_O'.1 m3
  exact nodup5 na nb nd nF nJ (fun v a b => L.apart_ray p1 q1 n12 (bd_biU (ha v a)) (bd_biU (hb v b)))
    (fun v a b => L.apart_ray p1 r1 n13 (bd_biU (ha v a)) (bd_biU (hd v b))) (fun v a b => L.apart_ray p1 L.hF p2 (bd_biU (ha v a)) (hF v b))
    (fun v a b => L.apart_ray p1 hKP p3 (bd_biU (ha v a)) (bd_biU (hJ v b))) (fun v a b => L.apart_ray q1 r1 n23 (bd_biU (hb v a)) (bd_biU (hd v b)))
    (fun v a b => L.apart_ray q1 L.hF q2 (bd_biU (hb v a)) (hF v b)) (fun v a b => L.apart_ray q1 hKP q3 (bd_biU (hb v a)) (bd_biU (hJ v b)))
    (fun v a b => L.apart_ray r1 L.hF r2 (bd_biU (hd v a)) (hF v b)) (fun v a b => L.apart_ray r1 hKP r3 (bd_biU (hd v a)) (bd_biU (hJ v b)))
    (fun v a b => L.apart_ray L.hF hKP nK.symm (hF v a) (bd_biU (hJ v b)))

omit hF5 in
/-- Every ray of `F` hits at most two boundary rays of `K`, if `p`, `q` are none of them. -/
theorem capF (hpK : p ∉ bd K) (hqK : q ∉ bd K) {v : V} (hv : v ∈ F.biUnion id) : ((bd K).filter fun u => G.Adj v u).card ≤ 2 := by
  obtain ⟨nK, hKP⟩ := Finset.mem_erase.1 hK
  by_cases hb : IsBoundary F v
  · have := (L.hit L.hF hKP nK.symm (by omega) (mem_bd.2 hb) (subset_refl (bd K))).1; omega
  · obtain ⟨A, hA, hvA⟩ := mem_biU.1 hv
    obtain ⟨B, hB, B', hB', b1, b2, n⟩ : ∃ B ∈ F, ∃ B' ∈ F, v ∈ B ∧ v ∈ B' ∧ B ≠ B' := by
      by_contra! hn; exact hb ⟨⟨A, hA, hvA⟩, hn⟩
    rw [Finset.filter_eq_empty_iff.2 fun w hw hvw => ?_]; · simp
    obtain ⟨X, hX, hwX⟩ := (mem_bd.1 hw).1
    have hT := Two.subD L.strict L.hF
    rcases L.two.only B (hT hB) B' (hT hB') n v b1 b2 X (Two.subD L.strict hKP hX) w hwX hvw with h1 | h1 | ⟨-, h1⟩ | ⟨-, h1⟩
    · exact L.apart_ray L.hF hKP nK.symm (mem_biU.2 ⟨B, hB, h1⟩) (bd_biU hw)
    · exact L.apart_ray L.hF hKP nK.symm (mem_biU.2 ⟨B', hB', h1⟩) (bd_biU hw)
    · exact hpK (h1 ▸ hw)
    · exact hqK (h1 ▸ hw)

omit hF5 in
theorem cap_row (hpK : p ∉ bd K) (hqK : q ∉ bd K) {K₁ K₂ K₃ : Finset (Finset V)} (m1 : K₁ ∈ (P.erase F).erase K) (m2 : K₂ ∈ (P.erase F).erase K) (m3 : K₃ ∈ (P.erase F).erase K)
    {a₁ a₂ a₃ b₁ b₂ b₃ d₁ d₂ d₃ a b w x y v₀ v₁ v₂ v₃ v₄ e : V} (ha : ∀ v ∈ [a₁, a₂, a₃], v ∈ bd K₁) (hb : ∀ v ∈ [b₁, b₂, b₃], v ∈ bd K₂) (hd : ∀ v ∈ [d₁, d₂, d₃], v ∈ bd K₃)
    (hF : ∀ v ∈ [a, b, w, x, y], v ∈ F.biUnion id) (hv : ∀ v ∈ [v₀, v₁, v₂, v₃, v₄], v ∈ bd K)
    (nd : ([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, w, x, y, v₀, v₁, v₂, v₃, v₄] : List V).Nodup) :
    ∀ m ∈ [((14 : ℕ), (19 : ℕ))], ∀ i < 19, Rows.isIn m i = false → ∀ i₁ < 19, ∀ i₂ < 19, ∀ i₃ < 19, Rows.isIn m i₁ = true → Rows.isIn m i₂ = true →
      Rows.isIn m i₃ = true → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      G.Adj (([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, w, x, y, v₀, v₁, v₂, v₃, v₄] : List V).getD i e) (([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, w, x, y, v₀, v₁, v₂, v₃, v₄] : List V).getD i₁ e) →
      G.Adj (([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, w, x, y, v₀, v₁, v₂, v₃, v₄] : List V).getD i e) (([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, w, x, y, v₀, v₁, v₂, v₃, v₄] : List V).getD i₂ e) →
      ¬G.Adj (([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, w, x, y, v₀, v₁, v₂, v₃, v₄] : List V).getD i e) (([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, w, x, y, v₀, v₁, v₂, v₃, v₄] : List V).getD i₃ e) := by
  obtain ⟨nK, hKP⟩ := Finset.mem_erase.1 hK
  intro m hm i hi him i₁ l1 i₂ l2 i₃ l3 h1 h2 h3 n1 n2 n3 g1 g2 g3
  rw [List.mem_singleton] at hm; subst hm
  rw [Rows.isIn_iff] at h1 h2 h3
  have hi14 : i < 14 := by
    by_contra n; rw [Rows.isIn_iff.2 (by simp only; omega)] at him; cases him
  set l : List V := [a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, w, x, y, v₀, v₁, v₂, v₃, v₄] with hl
  have inj := inj_of_nodup nd e
  have inK : ∀ j, 14 ≤ j → j < 19 → l.getD j e ∈ bd K := fun j j1 j2 => by
    interval_cases j
    exacts [hv v₀ (by simp), hv v₁ (by simp), hv v₂ (by simp), hv v₃ (by simp), hv v₄ (by simp)]
  have cap : ((bd K).filter fun u => G.Adj (l.getD i e) u).card ≤ 2 := by
    have cS : ∀ {K₁}, K₁ ∈ (P.erase F).erase K → ∀ {v}, v ∈ bd K₁ → ((bd K).filter fun u => G.Adj v u).card ≤ 2 := fun m v hv => by
      obtain ⟨p1, p2, p3⟩ := mem_O'.1 m
      have := (L.hit p1 hKP p3 (by omega) hv (subset_refl (bd K))).1; omega
    interval_cases i
    exacts [cS m1 (ha a₁ (by simp)), cS m1 (ha a₂ (by simp)), cS m1 (ha a₃ (by simp)), cS m2 (hb b₁ (by simp)), cS m2 (hb b₂ (by simp)), cS m2 (hb b₃ (by simp)),
      cS m3 (hd d₁ (by simp)), cS m3 (hd d₂ (by simp)), cS m3 (hd d₃ (by simp)), L.capF hK hK5 hpK hqK (hF a (by simp)), L.capF hK hK5 hpK hqK (hF b (by simp)),
      L.capF hK hK5 hpK hqK (hF w (by simp)), L.capF hK hK5 hpK hqK (hF x (by simp)), L.capF hK hK5 hpK hqK (hF y (by simp))]
  exact absurd cap (not_le.2 (Finset.two_lt_card_iff.2 ⟨_, _, _, Finset.mem_filter.2 ⟨inK i₁ h1.1 h1.2, g1⟩, Finset.mem_filter.2 ⟨inK i₂ h2.1 h2.2, g2⟩,
    Finset.mem_filter.2 ⟨inK i₃ h3.1 h3.2, g3⟩, fun e => n1 (inj _ l1 _ l2 e), fun e => n2 (inj _ l1 _ l3 e), fun e => n3 (inj _ l2 _ l3 e)⟩))

omit hK hF5 hK5 in
/-- From the choice to a colouring. -/
theorem finG (hF5 : F.card = 5 ∧ (bd F).card = 5) {K₁ K₂ K₃ : Finset (Finset V)} (hall : ∀ D ∈ (P.erase F).erase K, D = K₁ ∨ D = K₂ ∨ D = K₃)
    {a₁ a₂ a₃ b₁ b₂ b₃ d₁ d₂ d₃ a b x y v₀ v₁ v₂ v₃ v₄ : V} (ha : ∀ v ∈ [a₁, a₂, a₃], v ∈ bd K₁) (hb : ∀ v ∈ [b₁, b₂, b₃], v ∈ bd K₂) (hd : ∀ v ∈ [d₁, d₂, d₃], v ∈ bd K₃)
    (hv : ∀ v ∈ [v₀, v₁, v₂, v₃, v₄], v ∈ bd K) (sa : Two.Safe h F a) (sb : Two.Safe h F b) {c : Set V} (hc : Ind G c) (hq : q ∉ c)
    (h1 : ∃ i, 0 ≤ i ∧ i < 2 ∧ ([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, h, x, y, v₀, v₁, v₂, v₃, v₄] : List V).getD i h ∈ c)
    (h2 : ∃ i, 3 ≤ i ∧ i < 6 ∧ ([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, h, x, y, v₀, v₁, v₂, v₃, v₄] : List V).getD i h ∈ c)
    (h3 : ∃ i, 6 ≤ i ∧ i < 9 ∧ ([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, h, x, y, v₀, v₁, v₂, v₃, v₄] : List V).getD i h ∈ c)
    (h4 : ∃ i, 9 ≤ i ∧ i < 11 ∧ ([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, h, x, y, v₀, v₁, v₂, v₃, v₄] : List V).getD i h ∈ c)
    (h5 : ∃ i, 14 ≤ i ∧ i < 19 ∧ ([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, h, x, y, v₀, v₁, v₂, v₃, v₄] : List V).getD i h ∈ c) : False := by
  have hu : ∃ u ∈ c, Two.Safe h F u := by
    obtain ⟨i, i1, i2, i3⟩ := h4
    interval_cases i
    exacts [⟨a, i3, sa⟩, ⟨b, i3, sb⟩]
  refine L.fin_q hc hq hu fun D hD n => ?_
  by_cases e : D = K
  · subst e
    obtain ⟨i, i1, i2, i3⟩ := h5
    interval_cases i
    exacts [⟨v₀, hv _ (by simp), i3⟩, ⟨v₁, hv _ (by simp), i3⟩, ⟨v₂, hv _ (by simp), i3⟩, ⟨v₃, hv _ (by simp), i3⟩, ⟨v₄, hv _ (by simp), i3⟩]
  · rcases hall D (mem_O'.2 ⟨hD, n, e⟩) with rfl | rfl | rfl
    · obtain ⟨i, i1, i2, i3⟩ := h1
      interval_cases i
      exacts [⟨a₁, ha _ (by simp), i3⟩, ⟨a₂, ha _ (by simp), i3⟩]
    · obtain ⟨i, i1, i2, i3⟩ := h2
      interval_cases i
      exacts [⟨b₁, hb _ (by simp), i3⟩, ⟨b₂, hb _ (by simp), i3⟩, ⟨b₃, hb _ (by simp), i3⟩]
    · obtain ⟨i, i1, i2, i3⟩ := h3
      interval_cases i
      exacts [⟨d₁, hd _ (by simp), i3⟩, ⟨d₂, hd _ (by simp), i3⟩, ⟨d₃, hd _ (by simp), i3⟩]

/-- The row `RowG0`. -/
theorem same_RowG0 {K₁ K₂ K₃ : Finset (Finset V)} (m1 : K₁ ∈ (P.erase F).erase K) (m2 : K₂ ∈ (P.erase F).erase K) (m3 : K₃ ∈ (P.erase F).erase K)
    (n12 : K₁ ≠ K₂) (n13 : K₁ ≠ K₃) (n23 : K₂ ≠ K₃) (hall : ∀ D ∈ (P.erase F).erase K, D = K₁ ∨ D = K₂ ∨ D = K₃) (hpK : p ∉ bd K) (hqK : q ∉ bd K)
    {a₁ a₂ b₁ b₂ b₃ d₁ d₂ d₃ : V} (ha : ∀ v ∈ [a₁, a₂, q], v ∈ bd K₁) (hb : ∀ v ∈ [b₁, b₂, b₃], v ∈ bd K₂) (hd : ∀ v ∈ [d₁, d₂, d₃], v ∈ bd K₃)
    (na : [a₁, a₂, q].Nodup) (nb : [b₁, b₂, b₃].Nodup) (nd : [d₁, d₂, d₃].Nodup) (a12 : G.Adj a₁ a₂) (a13 : G.Adj a₁ q) (a23 : G.Adj a₂ q)
    (b12 : G.Adj b₁ b₂) (b13 : G.Adj b₁ b₃) (b23 : G.Adj b₂ b₃) (d12 : G.Adj d₁ d₂) (d13 : G.Adj d₁ d₃) (d23 : G.Adj d₂ d₃) (hpq : p = q) : False := by
  obtain ⟨a, b, x, y, nF, hF, sa, sb, e1, e2, e3, e4, e5, e6⟩ := L.two.ends L.strict L.hF hF5 L.inh
  obtain ⟨v₀, v₁, v₂, v₃, v₄, nv, hv⟩ := five_list hK5.2
  have nd' := L.nodup19' hK m1 m2 m3 n12 n13 n23 ha hb hd na nb nd nF hF nv hv
  obtain ⟨c, c1, c2, c3⟩ := Rows.use L.square (fun g => Rows.RowG0.choice) (fun i => ([a₁, a₂, q, b₁, b₂, b₃, d₁, d₂, d₃, a, b, h, x, y, v₀, v₁, v₂, v₃, v₄] : List V).getD i h)
    (inj_of_nodup nd' h) (fun c hc => by
      simp only [Rows.RowG0.shape, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [
        ⟨by decide, by decide, a12⟩, ⟨by decide, by decide, a13⟩, ⟨by decide, by decide, a23⟩, ⟨by decide, by decide, b12⟩,
        ⟨by decide, by decide, b13⟩, ⟨by decide, by decide, b23⟩, ⟨by decide, by decide, d12⟩, ⟨by decide, by decide, d13⟩,
        ⟨by decide, by decide, d23⟩, ⟨by decide, by decide, e1⟩, ⟨by decide, by decide, e2⟩, ⟨by decide, by decide, e3⟩,
        ⟨by decide, by decide, e4⟩, ⟨by decide, by decide, e5⟩, ⟨by decide, by decide, e6⟩, ⟨by decide, by decide, (hpq ▸ L.two.adj_h.symm)⟩]) (L.cap_row hK hK5 hpK hqK m1 m2 m3 ha hb hd hF hv nd') (by decide)
  have hqc : q ∉ c := fun hqc => by
    obtain ⟨l, hl, i, i1, i2, i3⟩ := c2 q hqc
    simp only [Rows.RowG0.shape, List.mem_cons, List.not_mem_nil, or_false] at hl
    have i4 : i < 19 ∧ i ≠ 2 := by rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp only at i1 i2 <;> omega
    exact i4.2 (inj_of_nodup nd' h i i4.1 2 (by norm_num) i3)
  exact L.finG hF5 hall ha hb hd hv sa sb c1 hqc (c3 (0, 2) (by decide)) (c3 (3, 6) (by decide)) (c3 (6, 9) (by decide)) (c3 (9, 11) (by decide)) (c3 (14, 19) (by decide))

/-- The row `RowG1`. -/
theorem same_RowG1 {K₁ K₂ K₃ : Finset (Finset V)} (m1 : K₁ ∈ (P.erase F).erase K) (m2 : K₂ ∈ (P.erase F).erase K) (m3 : K₃ ∈ (P.erase F).erase K)
    (n12 : K₁ ≠ K₂) (n13 : K₁ ≠ K₃) (n23 : K₂ ≠ K₃) (hall : ∀ D ∈ (P.erase F).erase K, D = K₁ ∨ D = K₂ ∨ D = K₃) (hpK : p ∉ bd K) (hqK : q ∉ bd K)
    {a₁ b₁ b₂ b₃ d₁ d₂ d₃ : V} (ha : ∀ v ∈ [a₁, p, q], v ∈ bd K₁) (hb : ∀ v ∈ [b₁, b₂, b₃], v ∈ bd K₂) (hd : ∀ v ∈ [d₁, d₂, d₃], v ∈ bd K₃)
    (na : [a₁, p, q].Nodup) (nb : [b₁, b₂, b₃].Nodup) (nd : [d₁, d₂, d₃].Nodup) (a12 : G.Adj a₁ p) (a13 : G.Adj a₁ q) (a23 : G.Adj p q)
    (b12 : G.Adj b₁ b₂) (b13 : G.Adj b₁ b₃) (b23 : G.Adj b₂ b₃) (d12 : G.Adj d₁ d₂) (d13 : G.Adj d₁ d₃) (d23 : G.Adj d₂ d₃) : False := by
  obtain ⟨a, b, x, y, nF, hF, sa, sb, e1, e2, e3, e4, e5, e6⟩ := L.two.ends L.strict L.hF hF5 L.inh
  obtain ⟨v₀, v₁, v₂, v₃, v₄, nv, hv⟩ := five_list hK5.2
  have nd' := L.nodup19' hK m1 m2 m3 n12 n13 n23 ha hb hd na nb nd nF hF nv hv
  obtain ⟨c, c1, c2, c3⟩ := Rows.use L.square (fun g => Rows.RowG1.choice) (fun i => ([a₁, p, q, b₁, b₂, b₃, d₁, d₂, d₃, a, b, h, x, y, v₀, v₁, v₂, v₃, v₄] : List V).getD i h)
    (inj_of_nodup nd' h) (fun c hc => by
      simp only [Rows.RowG1.shape, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [
        ⟨by decide, by decide, a12⟩, ⟨by decide, by decide, a13⟩, ⟨by decide, by decide, a23⟩, ⟨by decide, by decide, b12⟩,
        ⟨by decide, by decide, b13⟩, ⟨by decide, by decide, b23⟩, ⟨by decide, by decide, d12⟩, ⟨by decide, by decide, d13⟩,
        ⟨by decide, by decide, d23⟩, ⟨by decide, by decide, e1⟩, ⟨by decide, by decide, e2⟩, ⟨by decide, by decide, e3⟩,
        ⟨by decide, by decide, e4⟩, ⟨by decide, by decide, e5⟩, ⟨by decide, by decide, e6⟩, ⟨by decide, by decide, L.two.adj_h.symm⟩]) (L.cap_row hK hK5 hpK hqK m1 m2 m3 ha hb hd hF hv nd') (by decide)
  have hqc : q ∉ c := fun hqc => by
    obtain ⟨l, hl, i, i1, i2, i3⟩ := c2 q hqc
    simp only [Rows.RowG1.shape, List.mem_cons, List.not_mem_nil, or_false] at hl
    have i4 : i < 19 ∧ i ≠ 2 := by rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp only at i1 i2 <;> omega
    exact i4.2 (inj_of_nodup nd' h i i4.1 2 (by norm_num) i3)
  exact L.finG hF5 hall ha hb hd hv sa sb c1 hqc (c3 (0, 2) (by decide)) (c3 (3, 6) (by decide)) (c3 (6, 9) (by decide)) (c3 (9, 11) (by decide)) (c3 (14, 19) (by decide))

/-- The row `RowG2`. -/
theorem same_RowG2 {K₁ K₂ K₃ : Finset (Finset V)} (m1 : K₁ ∈ (P.erase F).erase K) (m2 : K₂ ∈ (P.erase F).erase K) (m3 : K₃ ∈ (P.erase F).erase K)
    (n12 : K₁ ≠ K₂) (n13 : K₁ ≠ K₃) (n23 : K₂ ≠ K₃) (hall : ∀ D ∈ (P.erase F).erase K, D = K₁ ∨ D = K₂ ∨ D = K₃) (hpK : p ∉ bd K) (hqK : q ∉ bd K)
    {a₁ a₂ b₂ b₃ d₁ d₂ d₃ : V} (ha : ∀ v ∈ [a₁, a₂, q], v ∈ bd K₁) (hb : ∀ v ∈ [p, b₂, b₃], v ∈ bd K₂) (hd : ∀ v ∈ [d₁, d₂, d₃], v ∈ bd K₃)
    (na : [a₁, a₂, q].Nodup) (nb : [p, b₂, b₃].Nodup) (nd : [d₁, d₂, d₃].Nodup) (a12 : G.Adj a₁ a₂) (a13 : G.Adj a₁ q) (a23 : G.Adj a₂ q)
    (b12 : G.Adj p b₂) (b13 : G.Adj p b₃) (b23 : G.Adj b₂ b₃) (d12 : G.Adj d₁ d₂) (d13 : G.Adj d₁ d₃) (d23 : G.Adj d₂ d₃) : False := by
  obtain ⟨a, b, x, y, nF, hF, sa, sb, e1, e2, e3, e4, e5, e6⟩ := L.two.ends L.strict L.hF hF5 L.inh
  obtain ⟨v₀, v₁, v₂, v₃, v₄, nv, hv⟩ := five_list hK5.2
  have nd' := L.nodup19' hK m1 m2 m3 n12 n13 n23 ha hb hd na nb nd nF hF nv hv
  obtain ⟨c, c1, c2, c3⟩ := Rows.use L.square (fun g => Rows.RowG2.choice) (fun i => ([a₁, a₂, q, p, b₂, b₃, d₁, d₂, d₃, a, b, h, x, y, v₀, v₁, v₂, v₃, v₄] : List V).getD i h)
    (inj_of_nodup nd' h) (fun c hc => by
      simp only [Rows.RowG2.shape, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [
        ⟨by decide, by decide, a12⟩, ⟨by decide, by decide, a13⟩, ⟨by decide, by decide, a23⟩, ⟨by decide, by decide, b12⟩,
        ⟨by decide, by decide, b13⟩, ⟨by decide, by decide, b23⟩, ⟨by decide, by decide, d12⟩, ⟨by decide, by decide, d13⟩,
        ⟨by decide, by decide, d23⟩, ⟨by decide, by decide, e1⟩, ⟨by decide, by decide, e2⟩, ⟨by decide, by decide, e3⟩,
        ⟨by decide, by decide, e4⟩, ⟨by decide, by decide, e5⟩, ⟨by decide, by decide, e6⟩, ⟨by decide, by decide, L.two.adj_h.symm⟩]) (L.cap_row hK hK5 hpK hqK m1 m2 m3 ha hb hd hF hv nd') (by decide)
  have hqc : q ∉ c := fun hqc => by
    obtain ⟨l, hl, i, i1, i2, i3⟩ := c2 q hqc
    simp only [Rows.RowG2.shape, List.mem_cons, List.not_mem_nil, or_false] at hl
    have i4 : i < 19 ∧ i ≠ 2 := by rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp only at i1 i2 <;> omega
    exact i4.2 (inj_of_nodup nd' h i i4.1 2 (by norm_num) i3)
  exact L.finG hF5 hall ha hb hd hv sa sb c1 hqc (c3 (0, 2) (by decide)) (c3 (3, 6) (by decide)) (c3 (6, 9) (by decide)) (c3 (9, 11) (by decide)) (c3 (14, 19) (by decide))

/-- **`h` and `g` in the same part of five bases, another part of five bases, three single bases.** -/
theorem same_fives (hO : ∀ D ∈ (P.erase F).erase K, D.card = 1) (h3 : ((P.erase F).erase K).card = 3) : False := by
  have cl : ∀ {D}, D ∈ (P.erase F).erase K → Cl G (bd D) := fun h => L.sing (mem_O'.1 h).1 (hO _ h)
  by_cases p1 : p ∈ bd K
  · exact L.same_K hK hF5 hK5 hO h3 p1
  by_cases q1 : q ∈ bd K
  · exact L.swap.same_K hK hF5 hK5 hO h3 q1
  by_cases hq : ∃ K₁ ∈ (P.erase F).erase K, q ∈ bd K₁
  swap
  · push Not at hq
    by_cases hp : ∃ K₁ ∈ (P.erase F).erase K, p ∈ bd K₁
    · obtain ⟨K₁, m1, hp⟩ := hp
      exact L.same_pB hK hF5 hK5 hO h3 m1 hp q1 hq
    · push Not at hp
      exact L.same_none hK hF5 hK5 hO h3 p1 q1 hp hq
  obtain ⟨K₁, m1, hq⟩ := hq
  by_cases hp : ∃ K₁ ∈ (P.erase F).erase K, p ∈ bd K₁
  swap
  · push Not at hp
    exact L.swap.same_pB hK hF5 hK5 hO h3 m1 hq p1 hp
  obtain ⟨K', m', hp⟩ := hp
  obtain ⟨K₂, K₃, n23, hKe⟩ := Finset.card_eq_two.1 (by rw [Finset.card_erase_of_mem m1, h3] : (((P.erase F).erase K).erase K₁).card = 2)
  obtain ⟨n2, m2⟩ := Finset.mem_erase.1 (show K₂ ∈ ((P.erase F).erase K).erase K₁ by rw [hKe]; simp)
  obtain ⟨n3, m3⟩ := Finset.mem_erase.1 (show K₃ ∈ ((P.erase F).erase K).erase K₁ by rw [hKe]; simp)
  have hall : ∀ D ∈ (P.erase F).erase K, D = K₁ ∨ D = K₂ ∨ D = K₃ := fun D hD => by
    by_cases e : D = K₁
    · exact Or.inl e
    · have := Finset.mem_erase.2 ⟨e, hD⟩
      rw [hKe] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact Or.inr this
  have mem3 : ∀ {X : Finset V} {a b c : V}, a ∈ X → b ∈ X → c ∈ X → ∀ v ∈ [a, b, c], v ∈ X := fun a b c v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption
  have rot : ∀ {a b c : V}, [a, b, c].Nodup → [b, c, a].Nodup := fun h => by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at h ⊢
    exact ⟨⟨h.2, Ne.symm h.1.1⟩, Ne.symm h.1.2⟩
  have diff : ∀ {K₂ K₃}, K₂ ∈ (P.erase F).erase K → K₃ ∈ (P.erase F).erase K → K₁ ≠ K₂ → K₁ ≠ K₃ → K₂ ≠ K₃ →
      (∀ D ∈ (P.erase F).erase K, D = K₁ ∨ D = K₂ ∨ D = K₃) → p ∈ bd K₂ → False := fun {K₂ K₃} m2 m3 n12 n13 n23 hall hp => by
    obtain ⟨a₁, a₂, ha1, ha2, na, -, a12, a13, a23⟩ := (cl m1).list hq
    obtain ⟨b₂, b₃, hb2, hb3, nb, -, b12, b13, b23⟩ := (cl m2).list hp
    obtain ⟨d₁, hd1⟩ := Finset.card_pos.1 (by rw [(cl m3).1]; norm_num : 0 < (bd K₃).card)
    obtain ⟨d₂, d₃, hd2, hd3, nd, -, d12, d13, d23⟩ := (cl m3).list hd1
    exact L.same_RowG2 hK hF5 hK5 m1 m2 m3 n12 n13 n23 hall p1 q1 (mem3 ha1 ha2 hq) (mem3 hp hb2 hb3) (mem3 hd1 hd2 hd3) (rot na) nb nd a23 a12.symm a13.symm b12 b13 b23 d12 d13 d23
  rcases hall K' m' with rfl | rfl | rfl
  · obtain ⟨b₁, hb1⟩ := Finset.card_pos.1 (by rw [(cl m2).1]; norm_num : 0 < (bd K₂).card)
    obtain ⟨b₂, b₃, hb2, hb3, nb, -, b12, b13, b23⟩ := (cl m2).list hb1
    obtain ⟨d₁, hd1⟩ := Finset.card_pos.1 (by rw [(cl m3).1]; norm_num : 0 < (bd K₃).card)
    obtain ⟨d₂, d₃, hd2, hd3, nd, -, d12, d13, d23⟩ := (cl m3).list hd1
    by_cases e : p = q
    · obtain ⟨a₁, a₂, ha1, ha2, na, -, a12, a13, a23⟩ := (cl m1).list hq
      exact L.same_RowG0 hK hF5 hK5 m1 m2 m3 n2.symm n3.symm n23 hall p1 q1 (mem3 ha1 ha2 hq) (mem3 hb1 hb2 hb3) (mem3 hd1 hd2 hd3) (rot na) nb nd a23 a12.symm a13.symm b12 b13 b23 d12 d13 d23 e
    · obtain ⟨a₁, ha1, na, -, a12, a13, a23⟩ := (cl m1).list2 hp hq e
      exact L.same_RowG1 hK hF5 hK5 m1 m2 m3 n2.symm n3.symm n23 hall p1 q1 (mem3 ha1 hp hq) (mem3 hb1 hb2 hb3) (mem3 hd1 hd2 hd3) (rot (rot na)) nb nd a13.symm a23.symm a12 b12 b13 b23 d12 d13 d23
  · exact diff m2 m3 n2.symm n3.symm n23 hall hp
  · exact diff m3 m2 n3.symm n2.symm n23.symm (fun D hD => by have := hall D hD; tauto) hp

end Same

end Loose

end ThreeExtraEnds
