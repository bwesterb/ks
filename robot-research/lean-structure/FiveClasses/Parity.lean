import FiveClasses.Colour
import FiveClasses.Statement
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Lemmas

/-! # Whole-number rays: the parity data (081, section 3) -/

namespace FiveClasses

variable {V : Type}

/-! ### Residues modulo 4 and 16 -/

def odd4 (a : ZMod 4) : Bool := a.val % 2 = 1
/-- The residue of the squared length: the number of odd coordinates. -/
def ty (a b c : ZMod 4) : ℕ := (a ^ 2 + b ^ 2 + c ^ 2).val
/-- The odd coordinate if there is one, the even one if there are two odd ones. -/
def ix (a b c : ZMod 4) : Fin 3 :=
  if ty a b c = 1 then (if odd4 a then 0 else if odd4 b then 1 else 2)
  else (if !odd4 a then 0 else if !odd4 b then 1 else 2)
/-- The product of the odd coordinates is 1 modulo 4. -/
def sg (a b c : ZMod 4) : Bool :=
  (if odd4 a then a else 1) * (if odd4 b then b else 1) * (if odd4 c then c else 1) = 1

set_option maxRecDepth 100000 in
theorem ty_range : ∀ a b c : ZMod 4, odd4 a = true ∨ odd4 b = true ∨ odd4 c = true →
    ty a b c = 1 ∨ ty a b c = 2 ∨ ty a b c = 3 := by decide +kernel

set_option maxRecDepth 100000 in
theorem res1 : ∀ a b c a' b' c' : ZMod 4, a * a' + b * b' + c * c' = 0 →
    ty a b c = 1 → ty a' b' c' = 1 → ix a b c ≠ ix a' b' c' := by decide +kernel

set_option maxRecDepth 100000 in
theorem res2 : ∀ a b c a' b' c' : ZMod 4, a * a' + b * b' + c * c' = 0 →
    ty a b c = 1 → ty a' b' c' = 2 → ix a b c = ix a' b' c' := by decide +kernel

set_option maxRecDepth 100000 in
theorem res3 : ∀ a b c a' b' c' : ZMod 4, a * a' + b * b' + c * c' = 0 →
    ty a b c = 2 → ty a' b' c' = 2 → ix a b c = ix a' b' c' := by decide +kernel

set_option maxRecDepth 100000 in
theorem res4 : ∀ a b c a' b' c' : ZMod 4, a * a' + b * b' + c * c' = 0 →
    ty a b c = 2 → ty a' b' c' = 2 → sg a b c = !sg a' b' c' := by decide +kernel

set_option maxRecDepth 100000 in
theorem res5 : ∀ a b c a' b' c' : ZMod 4, a * a' + b * b' + c * c' = 0 →
    ty a b c = 3 → ty a' b' c' ≠ 0 → ty a' b' c' = 2 := by decide +kernel

theorem residues (a b c a' b' c' : ZMod 4) (h : a * a' + b * b' + c * c' = 0) :
    (ty a b c = 1 → ty a' b' c' = 1 → ix a b c ≠ ix a' b' c') ∧
    (ty a b c = 1 → ty a' b' c' = 2 → ix a b c = ix a' b' c') ∧
    (ty a b c = 2 → ty a' b' c' = 2 → ix a b c = ix a' b' c' ∧ sg a b c = !sg a' b' c') ∧
    (ty a b c = 3 → ty a' b' c' ≠ 0 → ty a' b' c' = 2) :=
  ⟨res1 _ _ _ _ _ _ h, res2 _ _ _ _ _ _ h, fun x y => ⟨res3 _ _ _ _ _ _ h x y, res4 _ _ _ _ _ _ h x y⟩, res5 _ _ _ _ _ _ h⟩

set_option maxRecDepth 100000 in
theorem squares16 : ∀ a b k : ZMod 16, a.val % 4 ≠ 0 → b.val % 4 ≠ 0 →
    (a * b = k ^ 2 → a.val % 4 = b.val % 4) ∧
    (2 * a * b = k ^ 2 → (a.val % 4 = 2 → b.val % 4 ≠ 2) ∧ (a.val % 4 ≠ 2 → b.val % 4 = 2)) := by decide +kernel

theorem val16 (n : ℤ) : (((n : ZMod 16).val % 4 : ℕ) : ℤ) = n % 4 := by
  have h := ZMod.val_intCast (n := 16) n
  push_cast at h ⊢
  omega

theorem val4 (n : ℤ) : (((n : ZMod 4).val : ℕ) : ℤ) = n % 4 := by
  have h := ZMod.val_intCast (n := 4) n
  push_cast at h ⊢
  omega

theorem int_sq {n : ℤ} {r : ℚ} (h : (n : ℚ) = r ^ 2) : ∃ k : ℤ, n = k ^ 2 := by
  have : IsSquare (n : ℚ) := ⟨r, by rw [h, sq]⟩
  obtain ⟨k, hk⟩ := Rat.isSquare_intCast_iff.1 this
  exact ⟨k, by rw [hk, sq]⟩

theorem res_eq {n m : ℤ} (hn : n % 4 ≠ 0) (hm : m % 4 ≠ 0) (h : cls n = cls m) : n % 4 = m % 4 := by
  have n0 : (n : ℚ) ≠ 0 := by intro e; have : n = 0 := by exact_mod_cast e
                              omega
  have m0 : (m : ℚ) ≠ 0 := by intro e; have : m = 0 := by exact_mod_cast e
                              omega
  obtain ⟨r, hr⟩ := (cls_eq n0 m0).1 h
  obtain ⟨k, hk⟩ := int_sq (n := n * m) (by push_cast; exact hr)
  have e : (n : ZMod 16) * m = (k : ZMod 16) ^ 2 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 16) hk
  have a := val16 n; have b := val16 m
  have := (squares16 n m k (by omega) (by omega)).1 e
  omega

theorem res_dbl {n m : ℤ} (hn : n % 4 ≠ 0) (hm : m % 4 ≠ 0) (h : cls m = cls 2 * cls n) :
    (n % 4 = 2 → m % 4 ≠ 2) ∧ (n % 4 ≠ 2 → m % 4 = 2) := by
  have n0 : (n : ℚ) ≠ 0 := by intro e; have : n = 0 := by exact_mod_cast e
                              omega
  have m0 : (m : ℚ) ≠ 0 := by intro e; have : m = 0 := by exact_mod_cast e
                              omega
  rw [← cls_mul two_ne_zero n0, eq_comm] at h
  obtain ⟨r, hr⟩ := (cls_eq (mul_ne_zero two_ne_zero n0) m0).1 h
  obtain ⟨k, hk⟩ := int_sq (n := 2 * n * m) (by push_cast; exact hr)
  have e : 2 * (n : ZMod 16) * m = (k : ZMod 16) ^ 2 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 16) hk
  have a := val16 n; have b := val16 m
  have := (squares16 n m k (by omega) (by omega)).2 e
  exact ⟨fun h1 h2 => this.1 (by omega) (by omega), fun h1 => by have := this.2 (by omega); omega⟩

/-- A number 3 modulo 4 is not a sum of two rational squares. -/
theorem not_two_squares {n : ℤ} (hn : n % 4 = 3) : ∀ (N : ℕ) (d a b : ℤ), d.natAbs = N → d ≠ 0 →
    n * d ^ 2 ≠ a ^ 2 + b ^ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro d a b hd h0 e
    have s : ∀ x : ℤ, (x % 2 = 0 ∧ x ^ 2 % 4 = 0) ∨ (x % 2 = 1 ∧ x ^ 2 % 4 = 1) := by
      intro x
      rcases Int.emod_two_eq_zero_or_one x with h | h
      · left; obtain ⟨y, rfl⟩ := Int.dvd_of_emod_eq_zero h
        refine ⟨h, ?_⟩; ring_nf; omega
      · right; obtain ⟨y, hy⟩ : ∃ y, x = 2 * y + 1 := ⟨x / 2, by omega⟩
        refine ⟨h, ?_⟩; rw [hy]; ring_nf; omega
    have m : n * d ^ 2 % 4 = 3 * (d ^ 2 % 4) % 4 := by rw [Int.mul_emod, hn]
    rcases s d with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> rcases s a with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases s b with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rw [d2] at m <;> try omega
    obtain ⟨d', rfl⟩ := Int.dvd_of_emod_eq_zero d1
    obtain ⟨a', rfl⟩ := Int.dvd_of_emod_eq_zero a1
    obtain ⟨b', rfl⟩ := Int.dvd_of_emod_eq_zero b1
    exact ih d'.natAbs (by omega) d' a' b' rfl (by omega) (by linarith)

/-- The class `g` contains a sum of two squares. -/
def Sos (g : G) : Prop := ∃ s t : ℚ, s ^ 2 + t ^ 2 ≠ 0 ∧ cls (s ^ 2 + t ^ 2) = g

theorem not_sos {n : ℤ} (hn : n % 4 = 3) {g h : G} (e : g * h = cls n) : ¬(Sos g ∧ Sos h) := by
  rintro ⟨⟨s, t, h1, rfl⟩, ⟨s', t', h2, rfl⟩⟩
  have n0 : (n : ℚ) ≠ 0 := by intro e; have : n = 0 := by exact_mod_cast e
                              omega
  rw [← cls_mul h1 h2, eq_comm] at e
  obtain ⟨r, hr⟩ := (cls_eq n0 (mul_ne_zero h1 h2)).1 e
  set M := (s ^ 2 + t ^ 2) * (s' ^ 2 + t' ^ 2) with hM
  have M0 : M ≠ 0 := mul_ne_zero h1 h2
  obtain ⟨k, hk⟩ : ∃ k, k = r / M := ⟨_, rfl⟩
  have e : (n : ℚ) = M * k ^ 2 := by
    rw [hk, div_pow, ← hr]; field_simp
  obtain ⟨A, hA⟩ : ∃ A, A = (s * s' - t * t') * k := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (s * t' + t * s') * k := ⟨_, rfl⟩
  replace e : (n : ℚ) = A ^ 2 + C ^ 2 := by rw [e, hA, hC, hM]; ring
  have dA : (A.den : ℚ) ≠ 0 := by exact_mod_cast A.den_ne_zero
  have dC : (C.den : ℚ) ≠ 0 := by exact_mod_cast C.den_ne_zero
  have eA : (A.num : ℚ) = A * A.den := (Rat.mul_den_eq_num A).symm
  have eC : (C.num : ℚ) = C * C.den := (Rat.mul_den_eq_num C).symm
  refine not_two_squares hn _ ((A.den : ℤ) * C.den) (A.num * C.den) (C.num * A.den) rfl
    (mul_ne_zero (by exact_mod_cast A.den_ne_zero) (by exact_mod_cast C.den_ne_zero)) ?_
  have : ((n * ((A.den : ℤ) * C.den) ^ 2 : ℤ) : ℚ) = ((A.num * C.den) ^ 2 + (C.num * A.den) ^ 2 : ℤ) := by
    push_cast; rw [eA, eC, e]; ring
  exact_mod_cast this

/-- In the ordinary metric a label that can repeat is a sum of two squares. -/
theorem Rep.sos {d : G} (h : Rep 1 1 d) : Sos d := by
  obtain ⟨g, hg, h1, h2⟩ := h.at one_pos one_pos (f := ![1, 0, 0]) (by simp [B])
  have g0 : g 0 = 0 := by simpa [B] using h1
  have e : B 1 1 g g = g 1 ^ 2 + g 2 ^ 2 := by simp [B, g0]; ring
  exact ⟨g 1, g 2, by rw [← e]; exact (B_pos one_pos one_pos hg).ne', by rw [← e]; exact h2⟩

/-! ### Whole-number vectors -/

/-- A whole-number vector as a rational one. -/
def rv (z : Fin 3 → ℤ) : Q3 := fun i => (z i : ℚ)

def dot (z w : Fin 3 → ℤ) : ℤ := z 0 * w 0 + z 1 * w 1 + z 2 * w 2

theorem B_rv (z w : Fin 3 → ℤ) : B 1 1 (rv z) (rv w) = (dot z w : ℚ) := by simp [B, rv, dot]

theorem dot_self (z : Fin 3 → ℤ) : dot z z = normSq z := by simp [dot, normSq]; ring

theorem lab_rv (z : Fin 3 → ℤ) : lab 1 1 (rv z) = cls (normSq z : ℤ) := by rw [lab, B_rv, dot_self]

theorem halve : ∀ (N : ℕ) (z : Fin 3 → ℤ), (z 0).natAbs + (z 1).natAbs + (z 2).natAbs = N → z ≠ 0 →
    ∃ (r : ℚ) (w : Fin 3 → ℤ), r ≠ 0 ∧ (∃ i, w i % 2 = 1) ∧ rv w = r • rv z := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro z hz h0
    by_cases h : ∃ i, z i % 2 = 1
    · exact ⟨1, z, one_ne_zero, h, by simp⟩
    push Not at h
    have e : ∀ i, z i = 2 * (z i / 2) := fun i => by have := h i; omega
    have ne : ∃ i, z i ≠ 0 := by by_contra hh; push Not at hh; exact h0 (funext hh)
    have lt : (z 0 / 2).natAbs + (z 1 / 2).natAbs + (z 2 / 2).natAbs < N := by
      have e0 := e 0; have e1 := e 1; have e2 := e 2
      obtain ⟨i, hi⟩ := ne
      have : z 0 ≠ 0 ∨ z 1 ≠ 0 ∨ z 2 ≠ 0 := by
        fin_cases i
        exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]
      omega
    obtain ⟨r, w, hr, hw, hh⟩ := ih _ lt (fun i => z i / 2) rfl (by
      intro hh; obtain ⟨i, hi⟩ := ne; have := congrFun hh i; simp only [Pi.zero_apply] at this; have := e i; omega)
    refine ⟨r / 2, w, by simpa using hr, hw, ?_⟩
    rw [hh]; funext i
    simp only [Pi.smul_apply, rv, smul_eq_mul]
    have : (z i : ℚ) = 2 * ((z i / 2 : ℤ) : ℚ) := by exact_mod_cast e i
    rw [this]; ring

/-- Every rational ray has whole-number coordinates that are not all even. -/
theorem exists_primitive {u : Q3} (hu : u ≠ 0) : ∃ (r : ℚ) (w : Fin 3 → ℤ), r ≠ 0 ∧ (∃ i, w i % 2 = 1) ∧ rv w = r • u := by
  set D : ℚ := (u 0).den * (u 1).den * (u 2).den with hD
  have hd : ∀ i, ((u i).den : ℚ) ≠ 0 := fun i => by exact_mod_cast (u i).den_ne_zero
  have D0 : D ≠ 0 := mul_ne_zero (mul_ne_zero (hd 0) (hd 1)) (hd 2)
  have en : ∀ i, ((u i).num : ℚ) = u i * (u i).den := fun i => (Rat.mul_den_eq_num _).symm
  set z : Fin 3 → ℤ := ![(u 0).num * (u 1).den * (u 2).den, (u 1).num * (u 0).den * (u 2).den,
    (u 2).num * (u 0).den * (u 1).den] with hz
  have e : rv z = D • u := by
    funext i; fin_cases i <;> simp only [rv, hz, hD] <;> simp <;> rw [en] <;> ring
  have z0 : z ≠ 0 := by
    intro h
    rw [h] at e
    have : D • u = 0 := by rw [← e]; funext i; simp [rv]
    exact (smul_ne_zero D0 hu) this
  obtain ⟨r, w, hr, hw, hh⟩ := halve _ z rfl z0
  exact ⟨r * D, w, mul_ne_zero hr D0, hw, by rw [hh, e, smul_smul]⟩

/-- **The parity data of whole-number rays**, each with an odd coordinate. -/
noncomputable def par (z : V → Fin 3 → ℤ) (h : ∀ v, ∃ i, z v i % 2 = 1) :
    Par (fun v w => B 1 1 (rv (z v)) (rv (z w)) = 0) (fun v => lab 1 1 (rv (z v))) (cls 2) (cls 3) := by
  have od : ∀ v, odd4 (z v 0) = true ∨ odd4 (z v 1) = true ∨ odd4 (z v 2) = true := by
    intro v
    obtain ⟨i, hi⟩ := h v
    have k : ∀ n : ℤ, n % 2 = 1 → odd4 n = true := fun n hn => by
      have := val4 n; simp only [odd4, decide_eq_true_eq]; omega
    fin_cases i
    exacts [Or.inl (k _ hi), Or.inr (Or.inl (k _ hi)), Or.inr (Or.inr (k _ hi))]
  have rg : ∀ v, _ := fun v => ty_range (z v 0) (z v 1) (z v 2) (od v)
  have tn : ∀ v, ((ty (z v 0) (z v 1) (z v 2) : ℕ) : ℤ) = normSq (z v) % 4 := by
    intro v; rw [← val4, ty, normSq]; push_cast; rfl
  have n4 : ∀ v, normSq (z v) % 4 ≠ 0 := fun v => by have := tn v; have := rg v; omega
  have rs : ∀ v w, B 1 1 (rv (z v)) (rv (z w)) = 0 → _ := fun v w hvw =>
    residues (z v 0) (z v 1) (z v 2) (z w 0) (z w 1) (z w 2) (by
      rw [B_rv] at hvw
      have : dot (z v) (z w) = 0 := by exact_mod_cast hvw
      have := congrArg (Int.cast : ℤ → ZMod 4) this
      simpa [dot] using this)
  have ne : ∀ v, rv (z v) ≠ 0 := by
    intro v e
    obtain ⟨i, hi⟩ := h v
    have : z v i = 0 := by have := congrFun e i; simpa [rv] using this
    omega
  have cs : ∀ v (n : ℤ), n % 4 ≠ 0 → lab 1 1 (rv (z v)) = cls n → ((ty (z v 0) (z v 1) (z v 2) : ℕ) : ℤ) = n % 4 := by
    intro v n hn e
    rw [tn]; rw [lab_rv] at e; exact res_eq (n4 v) hn e
  refine
    { t := fun v => ty (z v 0) (z v 1) (z v 2)
      i := fun v => ix (z v 0) (z v 1) (z v 2)
      s := fun v => sg (z v 0) (z v 1) (z v 2)
      S := Sos
      symm := fun v w e => by rw [B_comm]; exact e
      range := rg
      uu := fun v w e => (rs v w e).1
      uv := fun v w e => (rs v w e).2.1
      vv := fun v w e => (rs v w e).2.2.1
      w := fun v w e a => (rs v w e).2.2.2 a (by have := rg w; omega)
      same := fun v w e => by
        have a := cs v _ (n4 w) (by rw [e, lab_rv]); have b := tn w; omega
      one := fun v e => by have := cs v 1 (by decide) (by rw [e]; simp [cls_one]); omega
      two := fun v e => by have := cs v 2 (by decide) (by rw [e]; simp); omega
      three := fun v e => by have := cs v 3 (by decide) (by rw [e]; simp); omega
      dbl := fun v w e => by
        rw [lab_rv, lab_rv] at e
        have := res_dbl (n4 v) (n4 w) e
        have a := tn v; have b := tn w
        exact ⟨fun h1 h2 => this.1 (by omega) (by omega), fun h1 => by have := this.2 (by omega); omega⟩
      c21 := fun e => by
        have := res_eq (n := 2) (m := 1) (by decide) (by decide) (by push_cast; rw [e, cls_one]); omega
      c31 := fun e => by
        have := res_eq (n := 3) (m := 1) (by decide) (by decide) (by push_cast; rw [e, cls_one]); omega
      base := fun u v w => lab_base one_pos one_pos (ne u) (ne v) (ne w)
      sos := fun v g k h3 e => not_sos (n := normSq (z v)) (by have := tn v; omega) (by rw [e, lab_rv])
      rep := fun v w e l => ((rep_iff one_pos one_pos _).2 ⟨_, _, ne v, ne w, e, l, rfl⟩).sos
      rep1 := fun v w e l => Rep.sos ⟨_, _, ne v, ne w, e, l, rfl⟩ }

/-- **Rational coordinates in the ordinary metric**: whole numbers, with the same right angles and labels. -/
theorem exists_whole {p q : ℚ} (hp : 0 < p) (hq : 0 < q) (h : Rep p q 1) (X : V → Q3) (h0 : ∀ v, X v ≠ 0) :
    ∃ z : V → Fin 3 → ℤ, (∀ v, ∃ i, z v i % 2 = 1) ∧ (∀ v, lab 1 1 (rv (z v)) = lab p q (X v)) ∧
      ∀ v w, B 1 1 (rv (z v)) (rv (z w)) = 0 ↔ B p q (X v) (X w) = 0 := by
  obtain ⟨φ, hφ⟩ := h.ordinary hp hq
  have ne : ∀ v, φ (X v) ≠ 0 := by
    intro v e
    have := hφ (X v) (X v)
    rw [e] at this
    exact (B_pos hp hq (h0 v)).ne' (by rw [← this]; simp [B])
  choose r z hr hz e using fun v => exists_primitive (ne v)
  refine ⟨z, hz, fun v => ?_, fun v w => ?_⟩
  · rw [e, lab_smul one_pos one_pos (hr v), lab, hφ]; rfl
  · rw [e, e, B_smul, B_smul', hφ]
    simp [hr v, hr w]

/-- **081 for a rational form**: an uncolourable family has at least five labels. -/
theorem five_labels {p q : ℚ} (hp : 0 < p) (hq : 0 < q) (X : V → Q3) (h0 : ∀ v, X v ≠ 0)
    (hn : NoCol fun v w => B p q (X v) (X w) = 0) (L : Finset G) (hL : ∀ v, lab p q (X v) ∈ L) : 5 ≤ L.card := by
  classical
  by_contra hlt
  have := ordinary_of_card hp hq X h0 hn L hL ((Finset.card_erase_le).trans (by omega))
  obtain ⟨z, hz, hl, hR⟩ := exists_whole hp hq this X h0
  have hn' : NoCol fun v w => B 1 1 (rv (z v)) (rv (z w)) = 0 := by simpa only [hR] using hn
  exact hlt ((par z hz).five hn' L fun v => by rw [hl]; exact hL v)

end FiveClasses
