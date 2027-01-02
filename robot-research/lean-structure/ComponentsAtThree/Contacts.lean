import ConnectedUnits.Main

/-!
# Contacts of one `C, W` component with a connected set of `A` rays (081j, section 1), and the paths in `C, W` at a prime that moves `C`
-/

open scoped InnerProductSpace
open Matrix IntegralTurns SimpleGraph TriangleRules BowTies FrameRings DyadicAngles FiveLabels PrimeClearing TwoForests RankFourTable ConnectedUnits

namespace ComponentsAtThree

variable {V : Type} {x : V → E}

/-- The rays of labels `C` and `W`. -/
def cw (L : V → Lab) (v : V) : Bool := decide (L v = .C ∨ L v = .W)

theorem cw_iff {L : V → Lab} {v : V} : cw L v = true ↔ L v = .C ∨ L v = .W := by simp [cw]

section
variable {a : ℕ} {L : V → Lab} {y : V → Fin 3 → ℚ} (R : Rep x a L y)
include R

/-- Two rays of one label do not make 45 degrees. -/
theorem no_half {b e : V} (h : L b = L e) : sqCos (x b) (x e) ≠ 1 / 2 := fun k => by
  have c := R.cos b e
  rw [k] at c
  have c : TwoPrimePentagons.co (y b) (y e) = 1 / 2 := by
    have : ((TwoPrimePentagons.co (y b) (y e) : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by rw [← c]; norm_num
    exact_mod_cast this
  unfold TwoPrimePentagons.co at c
  rw [R.len, R.len, h] at c
  have v0 : ((val a (L e) : ℕ) : ℚ) ≠ 0 := by have := R.sqa.ne_zero; exact_mod_cast (by cases L e <;> simp [val, this])
  have : IsSquare ((2 : ℕ) : ℚ) := ⟨2 * dq (y b) (y e) / (val a (L e) : ℕ), by
    rw [div_eq_iff (mul_ne_zero v0 v0)] at c
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero v0 v0)]; push_cast; linear_combination -4 * c⟩
  rw [Rat.isSquare_natCast_iff] at this
  obtain ⟨m, hm⟩ := this
  have : m < 2 := by nlinarith
  interval_cases m <;> omega

/-- Three rays of a frame are not all in `C, W`. -/
theorem two_cw (hx : IsRays x) {F : Frame (orthGraph x)} {u v w : V} (hu : u ∈ F) (hv : v ∈ F) (hw : w ∈ F) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (cu : cw L u = true) (cv : cw L v = true) (cz : cw L w = true) : False := by
  have adj : ∀ {u v}, u ∈ F → v ∈ F → u ≠ v → ⟪x u, x v⟫_ℝ = 0 := fun h k ne => (Frame.adj _ h k ne).2
  have W : ∀ {u v w}, u ∈ F → v ∈ F → w ∈ F → u ≠ v → u ≠ w → v ≠ w → L u = .W → cw L v = true → cw L w = true → False := fun hu hv hw uv uw vw lu cv cz => by
    rcases R.base_W (adj hu hv uv) (adj hu hw uw) (adj hv hw vw) lu with ⟨-, h⟩ | ⟨h, -⟩
    · rcases cw_iff.1 cz with k | k <;> rw [h] at k <;> cases k
    · rcases cw_iff.1 cv with k | k <;> rw [h] at k <;> cases k
  rcases cw_iff.1 cu with lu | lu
  swap; · exact W hu hv hw uv uw vw lu cv cz
  rcases cw_iff.1 cv with lv | lv
  swap; · exact W hv hu hw uv.symm vw uw lv cu cz
  rcases cw_iff.1 cz with lw | lw
  swap; · exact W hw hu hv uw.symm vw.symm uv lw cu cv
  have sq := base_square (y u) (y v) (y w) ((R.orth _ _).2 (adj hu hv uv)) ((R.orth _ _).2 (adj hu hw uw)) ((R.orth _ _).2 (adj hv hw vw))
  rw [R.len, R.len, R.len, lu, lv, lw] at sq
  have : IsSquare ((8 : ℕ) : ℚ) := ⟨_, by rw [← _root_.sq, sq]; simp [val]; norm_num⟩
  rw [Rat.isSquare_natCast_iff] at this
  obtain ⟨m, hm⟩ := this
  have : m < 3 := by nlinarith
  interval_cases m <;> omega

/-- **Section 1.**  Two different contact frames of one component of `C, W` with a connected set of `A`: the two `A` rays are at a right angle, each `C` ray makes 45 degrees with the other `A` ray,
and the two frames are at distance zero at every odd prime. -/
theorem contact_pair (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4) (Ax : Axes x) {a1 a2 c1 c2 : V} (la1 : L a1 = .A) (la2 : L a2 = .A) (lc1 : L c1 = .C)
    (lc2 : L c2 = .C) {G1 G2 : Frame (orthGraph x)} (g1 : a1 ∈ G1) (g1' : c1 ∈ G1) (g2 : a2 ∈ G2) (g2' : c2 ∈ G2) (ne : G1 ≠ G2) (link : Link x (fun v => L v = .A) a1 a2)
    (lkC : (sideGraph (inFrame x) (cw L) true).Reachable (.inr G1) (.inr G2)) :
    ⟪x a1, x a2⟫_ℝ = 0 ∧ sqCos (x c1) (x a2) = 1 / 2 ∧ sqCos (x c2) (x a1) = 1 / 2 ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ P, Over p P → (realSystem R.crit.1.isRays Ax).Rel P G1 G2 := by
  have hx := R.crit.1.isRays
  obtain ⟨q, hq, qa, q5, T⟩ := R.turns hr h4
  obtain ⟨O, hO⟩ := exists_over Nat.prime_three
  obtain ⟨P, hP⟩ := exists_over hq
  have T := T O P hO hP
  have S := T.setting hx Ax
  have Eqv := (realSystem hx Ax).rel_equiv (O := P)
  have near : (realSystem hx Ax).Rel P G1 G2 := by
    obtain ⟨u, v, c⟩ := chain_of lkC ne
    clear lkC ne
    have st : ∀ v F G, inc (inFrame x) (cw L) true v F → inFrame x v G → (realSystem hx Ax).Rel P F G := fun v F G a b => by
      rcases cw_iff.1 a.1 with h | h
      · exact S.q_col v F G a.2 b (Or.inr h)
      · exact S.q_W v F G a.2 b h
    have : ∀ {u v F G}, Chain (inc (inFrame x) (cw L) true) Eq u v F G → (realSystem hx Ax).Rel P F G := fun c => by
      induction c with
      | one a b _ => exact st _ _ _ a b.2
      | snoc _ _ a b _ ih => exact Eqv.trans ih (st _ _ _ a b.2)
    exact this c
  have adj : ∀ {F : Frame (orthGraph x)} {u v}, u ∈ F → v ∈ F → u ≠ v → ⟪x u, x v⟫_ℝ = 0 := fun h k ne => (Frame.adj _ h k ne).2
  have only : ∀ {G : Frame (orthGraph x)} {a c u}, a ∈ G → c ∈ G → L a = .A → L c = .C → u ∈ G → (L u).IsRow → u = a := fun {G a c u} ha hc la lc hu ru => by
    by_contra n
    have t := (R.types a u (adj ha hu (Ne.symm n))).1 la
    have lu : L u = .A := by
      rcases t with t | t | t
      · exact t
      · rw [t] at ru; rcases ru with h | h | h <;> cases h
      · rw [t] at ru; rcases ru with h | h | h <;> cases h
    have ac : a ≠ c := fun e => by rw [e, lc] at la; cases la
    have uc : u ≠ c := fun e => by rw [e, lc] at lu; cases lu
    exact R.aac a u c (adj ha hu (Ne.symm n)) (adj ha hc ac) (adj hu hc uc) la lu lc
  have sd : ∀ v, L v = .A → TwoForests.side L v = true := fun v h => side_true.2 (Or.inl h)
  have rch : (sideGraph (inFrame x) (TwoForests.side L) true).Reachable (.inr G1) (.inr G2) :=
    (adj_side (sd _ la1) g1).symm.reachable.trans ((link.reach hx sd).trans (adj_side (mem := inFrame x) (sd _ la2) g2).reachable)
  obtain ⟨u, v, c⟩ := chain_of rch ne
  obtain ⟨n, g, wy⟩ := way_of_chain (Y := realSystem hx Ax) (O := P) (fun _ => side_true.1) c
  have add := S.row_add wy
  rw [dist_rel near] at add
  have lastV : v = a2 := only g2 g2' la2 lc2 wy.last.2 wy.last.1
  have ca : c1 ≠ a1 := fun e => by rw [e, la1] at lc1; cases lc1
  have ca' : c2 ≠ a2 := fun e => by rw [e, la2] at lc2; cases lc2
  cases S.state wy with
  | big h _ => exact absurd add (ne_of_lt h)
  | after h => exact absurd add (ne_of_lt h)
  | single n h r =>
    have e1 : v = a1 := only g1 g1' la1 lc1 h wy.last.1
    have e2 : a1 = a2 := e1.symm.trans lastV
    have t := turn_of_frames hx n g1 (e2 ▸ g2) g1' g2' ca (e2 ▸ ca')
    exact (no_half R (lc1.trans lc2.symm) (T.q_A _ _ _ t la1 (cos_of_rel hx Ax g1' g2' r))).elim
  | @double a' _ _ E _ h1 h2 h3 h5 h6 h7 h8 h9 h10 h11 =>
    have e1 : a' = a1 := only g1 g1' la1 lc1 h1 h7
    subst e1; subst lastV
    have t1 := turn_of_frames hx h8 h1 h3 g1' h5 ca h6.symm
    have t2 := turn_of_frames hx h9.symm wy.last.2 h5 g2' h3 ca' h6
    have s1 := T.q_A a' c1 v t1 la1 (cos_of_rel hx Ax g1' h5 h10)
    have s2 := T.q_A v c2 a' t2 la2 (cos_of_rel hx Ax g2' h3 (Eqv.symm h11))
    refine ⟨adj h3 h5 h6, s1, s2, fun p pp p2 Q hQ => ?_⟩
    have half : (1 / 2 : ℝ) ∈ Q := by
      have := (rat_mem pp hQ (((1 : ℤ) : ℚ) / ((2 : ℤ) : ℚ))).2 (at_frac R pp fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (by exact_mod_cast h)))
      push_cast at this; exact this
    have r1 := (rel_cos hx Ax (P := Q) h1 h3 g1' h5 ca h6.symm).2 (by rw [s1]; exact half)
    have r2 := (rel_cos hx Ax (P := Q) wy.last.2 h5 g2' h3 ca' h6).2 (by rw [s2]; exact half)
    exact (realSystem hx Ax).rel_equiv.trans r1 ((realSystem hx Ax).rel_equiv.symm r2)

/-- **A path in `C, W` at a prime above three that moves `C`** ends at a frame at positive distance, or is one turn at a `W` ray. -/
theorem cw_path (hx : IsRays x) (Ax : Axes x) {p : ℕ} (pp : p.Prime) (p3 : 3 < p) {P : ValuationSubring ℝ} (hP : Over p P) (hC : ∀ v y z, TurnAt x v y z → L v = .C → sqCos (x y) (x z) ∉ P)
    {u v : V} {F G : Frame (orthGraph x)} (c : Chain (inc (inFrame x) (cw L) true) Eq u v F G) :
    F ≠ G ∧ (¬(realSystem hx Ax).Rel P F G ∨ L v = .W ∧ v ∈ F ∧ v ∈ G) := by
  have ndvd : ∀ n : ℕ, 0 < n → n < p → ¬(p : ℤ) ∣ n := fun n h0 h k => by
    have := Nat.le_of_dvd h0 (by exact_mod_cast k); omega
  have adj : ∀ {F : Frame (orthGraph x)} {u v}, u ∈ F → v ∈ F → u ≠ v → ⟪x u, x v⟫_ℝ = 0 := fun h k ne => (Frame.adj _ h k ne).2
  have p4 : p ≠ 4 := by rintro rfl; revert pp; decide
  have v3 := val_int pp hP (ndvd 3 (by omega) p3)
  have v4 := val_int pp hP (ndvd 4 (by omega) (by omega))
  have f4 : ∀ m : ℤ, (((m : ℚ) / ((4 : ℤ) : ℚ) : ℚ) : ℝ) ∈ P := fun m => (rat_mem pp hP _).2 (at_frac R pp (ndvd 4 (by omega) (by omega)))
  have hW : ∀ v F G, v ∈ F → v ∈ G → L v = .W → (realSystem hx Ax).Rel P F G := fun v F G h k lv => rel_of_turns hx Ax h k fun y z t => by
    by_cases e : L y = L z
    · rw [(R.atW v y z t lv).1 e]; have := f4 1; push_cast at this; exact this
    · rw [(R.atW v y z t lv).2 e]; have := f4 3; push_cast at this; exact this
  have hC' : ∀ v F G, F ≠ G → v ∈ F → v ∈ G → L v = .C → ¬(realSystem hx Ax).Rel P F G := fun v F G n h k lv => not_rel_of_turns hx Ax n h k fun y z t => hC v y z t lv
  have Eqv := (realSystem hx Ax).rel_equiv (O := P)
  have key : inFrame x v G ∧ cw L v = true ∧ (L v = .C ∧ Large (realSystem hx Ax) P F G v ∨
      L v = .W ∧ ((v ∈ F ∧ F ≠ G) ∨ ∃ E a, L a = .C ∧ a ∈ E ∧ v ∈ E ∧ a ≠ v ∧ E ≠ G ∧ Large (realSystem hx Ax) P F E a)) := by
    induction c with
    | @one F G h1 h2 n =>
      refine ⟨h2.2, h1.1, ?_⟩
      rcases cw_iff.1 h1.1 with l | l
      · exact Or.inl ⟨l, start_rel (Eqv.refl F) _ G h1.2 h2.2 (hC' _ F G n h1.2 h2.2 l)⟩
      · exact Or.inr ⟨l, Or.inl ⟨h1.2, n⟩⟩
    | @snoc q v F G H c ne h1 h2 n ih =>
      obtain ⟨m, cq, k⟩ := ih
      refine ⟨h2.2, h1.1, ?_⟩
      have qv := adj m h1.2 ne.symm
      rcases cw_iff.1 h1.1 with l | l
      · left
        refine ⟨l, ?_⟩
        have nr := hC' v G H n h1.2 h2.2 l
        rcases k with ⟨-, k⟩ | ⟨lq, k | ⟨E, e, le, eE, qE, eq, EG, k⟩⟩
        · exact k.start m ne.symm H h1.2 h2.2 nr
        · exact start_rel (hW q F G k.1 m lq) v H h1.2 h2.2 nr
        · refine k.junction (hW q E G qE m lq) ?_ H h1.2 h2.2 nr
          have t := turn_of_frames hx EG qE m eE h1.2 eq ne
          have ent : (realSystem hx Ax).trans E G ((realSystem hx Ax).slot E e) ((realSystem hx Ax).slot G v) ^ 2 = sqCos (x e) (x v) := by
            change (realSystem hx Ax).trans E G (Ax.place E e) (Ax.place G v) ^ 2 = _
            rw [entry_ray hx Ax eE h1.2, sqCos_eq]
          rw [ent, (R.atW q e v t lq).1 (le.trans l.symm)]
          push_cast at v3 v4
          rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, map_div₀, v3, v4, div_one]
      · right
        refine ⟨l, Or.inr ?_⟩
        rcases k with ⟨lq, k⟩ | ⟨lq, -⟩
        · exact ⟨G, q, lq, m, h1.2, ne.symm, n, k⟩
        · have := (R.types q v qv).2.2.1 lq; rw [l] at this; rcases this with h | h <;> cases h
  obtain ⟨vG, -, k⟩ := key
  rcases k with ⟨-, k⟩ | ⟨lv, k | ⟨E, e, le, eE, vE, ev, EG, k⟩⟩
  · exact ⟨fun e => k.not_rel (e ▸ Eqv.refl F), Or.inl k.not_rel⟩
  · exact ⟨k.2, Or.inr ⟨lv, k.1, vG⟩⟩
  · have nr : ¬(realSystem hx Ax).Rel P F G := fun r => k.not_rel (Eqv.trans r (Eqv.symm (hW v E G vE vG lv)))
    exact ⟨fun e => nr (e ▸ Eqv.refl F), Or.inl nr⟩

end
end ComponentsAtThree
