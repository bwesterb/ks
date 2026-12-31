import NineTransfer.Count
import ActiveProblem.FormOf

/-!
# Section 2 of 056ar: every inactive slot gets a label of its own, and the result is a form

`Split x o B ι`: `ι` names the rays of the bases that miss `o` by labels, `B` lists these bases in terms of labels.  Active rays have one label, an inactive ray has a
separate label for each of its slots.  So `ι` is not injective, and the names of `ActiveProblem` cannot be used.
* `Split.triangle`, `Split.square`: "no new triangle or square arises on splitting the labels";
* `Split.form`: all conditions of `ActiveProblem.Form`; the support intervals and 027c are pulled back from the rays to the labels.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away mem_away
open TwoThreefold CommonMate HeightSupports
open ActiveProblem
open ActiveProblem.Names (slots extras mem_slots Blocked exists_minimal)

set_option linter.unusedSectionVars false

namespace NineTransfer

variable {V : Type} [Fintype V] {x : V → E} {o : V}

local notation "𝔾" => orthGraph x

/-- **Labels for the slots of the bases that miss `o`.** -/
structure Split {L : Type} (x : V → E) (o : V) (B : Finset (Finset L)) (ι : L → V) : Prop where
  /-- an active ray has one label -/
  active_inj : ∀ a b, ¬(orthGraph x).Adj o (ι a) → ι a = ι b → a = b
  /-- a label of an inactive ray is in one triple only -/
  once : ∀ a, (orthGraph x).Adj o (ι a) → ∀ s ∈ B, ∀ s' ∈ B, a ∈ s → a ∈ s' → s = s'
  /-- the labels of one triple name different rays -/
  inj_on : ∀ s ∈ B, ∀ a ∈ s, ∀ b ∈ s, ι a = ι b → a = b
  /-- different triples name different bases -/
  inj_base : ∀ s ∈ B, ∀ s' ∈ B, s.image ι = s'.image ι → s = s'
  bases : ∀ t, t ∈ away (orthGraph x) o ↔ ∃ s ∈ B, s.image ι = t
  cover : ∀ a, ∃ s ∈ B, a ∈ s

namespace Split
variable {L : Type} [Fintype L] {B : Finset (Finset L)} {ι : L → V}

section
variable (N : Split x o B ι)
include N

lemma base {s : Finset L} (hs : s ∈ B) : s.image ι ∈ away 𝔾 o := (N.bases _).2 ⟨s, hs, rfl⟩

lemma mem_image {s : Finset L} {a : L} (h : ¬(𝔾).Adj o (ι a)) : ι a ∈ s.image ι ↔ a ∈ s :=
  ⟨fun h1 => by obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h1; rwa [N.active_inj a b h e.symm], fun h => Finset.mem_image_of_mem _ h⟩

lemma ne_pole (a : L) : ι a ≠ o := fun e => by
  obtain ⟨s, hs, h⟩ := N.cover a
  exact (mem_away.1 (N.base hs)).2 (e ▸ Finset.mem_image_of_mem _ h)

lemma act {a : L} (h : a ∉ slots x o ι) : Act 𝔾 o (ι a) := ⟨N.ne_pole a, fun h' => h (mem_slots.2 h')⟩

lemma B_card : B.card = (away 𝔾 o).card :=
  Finset.card_bij (fun s _ => s.image ι) (fun _ hs => N.base hs) (fun s hs s' hs' e => N.inj_base s hs s' hs' e) fun t ht => by
    obtain ⟨s, h1, h2⟩ := (N.bases t).1 ht; exact ⟨s, h1, h2⟩

lemma triple_card {s : Finset L} (hs : s ∈ B) : s.card = 3 := by
  rw [← Finset.card_image_of_injOn (f := ι) fun a ha b hb e => N.inj_on s hs a ha b hb e]
  exact (mem_bases.1 (mem_away.1 (N.base hs)).1).2

lemma mates_adj {a b : L} (h : Mates B a b) : (𝔾).Adj (ι a) (ι b) ∧ Together 𝔾 (ι a) (ι b) := by
  obtain ⟨n, s, hs, h1, h2⟩ := h
  have hb := (mem_away.1 (N.base hs)).1
  have m1 := Finset.mem_image_of_mem ι h1
  have m2 := Finset.mem_image_of_mem ι h2
  exact ⟨(mem_bases.1 hb).1 _ m1 _ m2 fun e => n (N.inj_on s hs a h1 b h2 e), _, hb, m1, m2⟩

/-- For two active labels: mates iff the rays are. -/
lemma mates_of {a b : L} (na : ¬(𝔾).Adj o (ι a)) (nb : ¬(𝔾).Adj o (ι b)) (hab : a ≠ b) (h : Together 𝔾 (ι a) (ι b)) : Mates B a b := by
  obtain ⟨t, ht, h1, h2⟩ := h
  obtain ⟨s, hs, rfl⟩ := (N.bases t).1 (act_away ⟨N.ne_pole a, na⟩ ht h1)
  exact ⟨hab, s, hs, (N.mem_image na).1 h1, (N.mem_image nb).1 h2⟩

lemma slot_once {p : L} (hp : p ∈ slots x o ι) : times B p = 1 := by
  obtain ⟨s, hs, h⟩ := N.cover p
  refine Finset.card_eq_one.2 ⟨s, Finset.ext fun s' => ?_⟩
  rw [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun h1 => N.once p (mem_slots.1 hp) s' h1.1 s hs h1.2 h, by rintro rfl; exact ⟨hs, h⟩⟩

lemma times_mul {a : L} (h : ¬(𝔾).Adj o (ι a)) : times B a = mul 𝔾 (ι a) := by
  rw [← mulAway_act ⟨N.ne_pole a, h⟩]
  unfold times mulAway
  refine Finset.card_bij (fun s _ => s.image ι) (fun s hs => ?_) (fun s hs s' hs' e => N.inj_base s (Finset.mem_filter.1 hs).1 s' (Finset.mem_filter.1 hs').1 e)
    fun t ht => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨N.base h1, Finset.mem_image_of_mem _ h2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    obtain ⟨s, h3, rfl⟩ := (N.bases t).1 h1
    exact ⟨s, Finset.mem_filter.2 ⟨h3, (N.mem_image h).1 h2⟩, rfl⟩

/-- An active ray of the bases that miss `X` has a label. -/
lemma name {v : V} (h : Act 𝔾 o v) (h1 : 1 ≤ mul 𝔾 v) : ∃ a, ι a = v := by
  obtain ⟨t, ht⟩ := Finset.card_pos.1 h1
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
  obtain ⟨s, -, rfl⟩ := (N.bases t).1 (act_away h h1 h2)
  obtain ⟨a, -, e⟩ := Finset.mem_image.1 h2
  exact ⟨a, e⟩

/-! ### Retained pairs -/

omit N [Fintype L] in
lemma map_adj {F : SimpleGraph L} {u v : V} : (F.map ι).Adj u v ↔ u ≠ v ∧ ∃ a b, F.Adj a b ∧ ι a = u ∧ ι b = v := SimpleGraph.map_adj' _ _ _ _

omit N [Fintype L] in
lemma retained {F : SimpleGraph L} (hF : F ≤ extras x o ι) (ne : ∀ a, ι a ≠ o) : Retained 𝔾 o (F.map ι) := fun u v h => by
  obtain ⟨-, a, b, h1, rfl, rfl⟩ := map_adj.1 h
  exact ⟨(hF h1).1, ⟨ne a, (hF h1).2.1⟩, ne b, (hF h1).2.2⟩

lemma map_iff {F : SimpleGraph L} (hF : F ≤ extras x o ι) {a b : L} (h : ¬(𝔾).Adj o (ι a)) (h' : ¬(𝔾).Adj o (ι b)) : (F.map ι).Adj (ι a) (ι b) ↔ F.Adj a b := by
  rw [map_adj]
  constructor
  · rintro ⟨-, a', b', h1, h2, h3⟩
    rwa [N.active_inj a a' h h2.symm, N.active_inj b b' h' h3.symm]
  · intro h1; exact ⟨(hF h1).1.1.ne, a, b, h1, rfl, rfl⟩

/-- **The count of the programs is `k_F`**: inactive mates add nothing, also if the inactive ray is in several of the bases. -/
lemma count_eq (low : ∀ v, Act 𝔾 o v → mul 𝔾 v ≤ 2) {F : SimpleGraph L} (hF : F ≤ extras x o ι) {a : L} (h : ¬(𝔾).Adj o (ι a)) :
    count B F a = kF 𝔾 o (F.map ι) (ι a) := by
  let A : Finset L := Finset.univ.filter fun b => ¬(𝔾).Adj o (ι b)
  have inj : ∀ b ∈ A, ∀ c ∈ A, ι b = ι c → b = c := fun b hb c _ e => N.active_inj b c (Finset.mem_filter.1 hb).2 e
  have pos : ∀ {b}, ¬(𝔾).Adj o (ι b) → 1 ≤ times B b := fun {b} _ => by
    obtain ⟨s, hs, h⟩ := N.cover b; exact Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, h⟩⟩
  obtain ⟨M, hM⟩ : ∃ M, M = F.map ι := ⟨_, rfl⟩
  rw [← hM]
  unfold count kF
  congr 1
  · -- mates
    have e : ∑ w with Mate 𝔾 (ι a) w ∧ Act 𝔾 o w, (mul 𝔾 w - 1) = ∑ b ∈ A.filter (fun b => Mates B a b), (times B b - 1) := by
      symm
      refine Finset.sum_bij (fun b _ => ι b) (fun b hb => ?_) (fun b hb c hc e => inj b (Finset.mem_filter.1 hb).1 c (Finset.mem_filter.1 hc).1 e) (fun w hw => ?_)
        fun b hb => by rw [N.times_mul (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2]
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, N.mates_adj h2, N.ne_pole b, (Finset.mem_filter.1 h1).2⟩
      · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hw
        obtain ⟨b, rfl⟩ := N.name h2 (by obtain ⟨t, ht, -, h3⟩ := h1.2; exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, h3⟩⟩)
        exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.2⟩, N.mates_of h h2.2 (fun e => h1.1.ne (congrArg ι e)) h1.2⟩, rfl⟩
    rw [e, Finset.card_filter, Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have h1 := (Finset.mem_filter.1 hb).2
      have h2 := low _ ⟨N.ne_pole b, h1⟩
      rw [← N.times_mul h1] at h2
      have h3 := pos h1
      by_cases m : Mates B a b
      · rcases (by omega : times B b = 1 ∨ times B b = 2) with e | e <;> simp [m, e]
      · simp [m]
    · intro b _ hb
      have : b ∈ slots x o ι := mem_slots.2 (by by_contra n; exact hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, n⟩))
      rw [N.slot_once this]; simp
  · refine Finset.sum_bij (fun b _ => ι b) (fun b hb => ?_) (fun b hb c hc e => N.active_inj b c (hF (Finset.mem_filter.1 hb).2).2.2 e) (fun w hw => ?_)
      fun b hb => N.times_mul (hF (Finset.mem_filter.1 hb).2).2.2
    · have h1 := (Finset.mem_filter.1 hb).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hM ▸ (N.map_iff hF h (hF h1).2.2).2 h1⟩
    · obtain ⟨-, a', b, h1, h2, rfl⟩ := map_adj.1 (hM ▸ (Finset.mem_filter.1 hw).2)
      obtain rfl := N.active_inj a a' h h2.symm
      exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩

/-- **"This problem is impossible"**: a choice in every context without an extra pair would give a colouring together with `X`. -/
theorem unc (hK : IsKS x) : Blocked B (slots x o ι) (extras x o ι) := by
  intro c ⟨h1, h2⟩
  by_contra hcon
  push Not at hcon
  have act : ∀ a ∈ c, ¬(𝔾).Adj o (ι a) := fun a ha h => h1 a ha (mem_slots.2 h)
  refine no_colouring hK (c := insert o (ι '' c)) ?_ fun t ht => ?_
  · rintro u (rfl | ⟨a, ha, rfl⟩) w (rfl | ⟨b, hb, rfl⟩) h
    · exact h.ne rfl
    · exact act b hb h
    · exact act a ha h.symm
    · by_cases t : Together 𝔾 (ι a) (ι b)
      · obtain ⟨n, s, hs, s1, s2⟩ := N.mates_of (act a ha) (act b hb) (fun e => h.ne (congrArg ι e)) t
        exact n ((h2 s hs).unique ⟨s1, ha⟩ ⟨s2, hb⟩)
      · exact hcon a ha b hb ⟨⟨h, t⟩, act a ha, act b hb⟩
  · by_cases ho : o ∈ t
    · exact ⟨o, ho, Set.mem_insert _ _⟩
    · obtain ⟨s, hs, rfl⟩ := (N.bases t).1 (mem_away.2 ⟨ht, ho⟩)
      obtain ⟨a, ⟨a1, a2⟩, -⟩ := h2 s hs
      exact ⟨ι a, Finset.mem_image_of_mem _ a1, Or.inr ⟨a, a2, rfl⟩⟩

/-! ### The retained graph -/

/-- The ray of a vertex of the retained graph. -/
abbrev ray (o : V) (ι : L → V) (p : Option L) : V := p.elim o ι

lemma pairs {F : SimpleGraph L} (hF : F ≤ extras x o ι) : ∀ {p q : Option L}, (ActiveProblem.retained B (slots x o ι) F).Adj p q → (𝔾).Adj (ray o ι p) (ray o ι q) := by
  rintro (_ | a) (_ | b) h
  · exact h.elim
  · exact (mem_slots (a := b)).1 h
  · exact ((mem_slots (a := a)).1 h).symm
  · exact h.elim (fun h => (N.mates_adj h).1) fun h => (hF h).1.1

/-- "In the formal graph the inactive labels are nonadjacent." -/
lemma slots_apart (hK : IsKS x) {F : SimpleGraph L} (hF : F ≤ extras x o ι) {a b : L} (ha : a ∈ slots x o ι) (hb : b ∈ slots x o ι) :
    ¬(ActiveProblem.retained B (slots x o ι) F).Adj (some a) (some b) := by
  rintro (⟨n, s, hs, h1, h2⟩ | h)
  · exact n (N.inj_on s hs a h1 b h2 (one_inactive hK (N.base hs) (Finset.mem_image_of_mem _ h1) (Finset.mem_image_of_mem _ h2) (mem_slots.1 ha) (mem_slots.1 hb)))
  · exact (hF h).2.1 (mem_slots.1 ha)

/-- "... with `X` their only common neighbour." -/
lemma slots_common (hK : IsKS x) {F : SimpleGraph L} (hF : F ≤ extras x o ι) {a b : L} (ha : a ∈ slots x o ι) (hb : b ∈ slots x o ι) (n : a ≠ b)
    (e : ι a = ι b) {p : Option L} (h1 : (ActiveProblem.retained B (slots x o ι) F).Adj (some a) p) (h2 : (ActiveProblem.retained B (slots x o ι) F).Adj (some b) p) :
    p = none := by
  rcases p with _ | c
  · rfl
  exfalso
  obtain ⟨-, s, hs, s1, s2⟩ := h1.resolve_right fun h => (hF h).2.1 (mem_slots.1 ha)
  obtain ⟨m, s', hs', s3, s4⟩ := h2.resolve_right fun h => (hF h).2.1 (mem_slots.1 hb)
  have := N.inj_base s hs s' hs' (base_eq (noSquare hK) (mem_away.1 (N.base hs)).1 (mem_away.1 (N.base hs')).1 (fun e' => m (N.inj_on s' hs' b s3 c s4 e'))
    (e ▸ Finset.mem_image_of_mem ι s1) (Finset.mem_image_of_mem ι s2) (Finset.mem_image_of_mem ι s3) (Finset.mem_image_of_mem ι s4))
  subst this
  exact n (N.inj_on s hs a s1 b s3 e)

/-- **"No new triangle arises on splitting the labels"**: every triangle of the retained graph is one of the triples. -/
theorem triangle (hK : IsKS x) {F : SimpleGraph L} (hF : F ≤ extras x o ι) (p q r : Option L) (h1 : (ActiveProblem.retained B (slots x o ι) F).Adj p q)
    (h2 : (ActiveProblem.retained B (slots x o ι) F).Adj p r) (h3 : (ActiveProblem.retained B (slots x o ι) F).Adj q r) : {p, q, r} ∈ lift B := by
  -- first for three labels, one of them inactive
  have slot : ∀ a b c : L, a ∈ slots x o ι → (ActiveProblem.retained B (slots x o ι) F).Adj (some a) (some b) → (ActiveProblem.retained B (slots x o ι) F).Adj (some a) (some c) →
      b ≠ c → ({a, b, c} : Finset L) ∈ B := fun a b c ha h4 h5 n => by
    obtain ⟨n1, s, hs, s1, s2⟩ := h4.resolve_right fun h => (hF h).2.1 (mem_slots.1 ha)
    obtain ⟨n2, s', hs', s3, s4⟩ := h5.resolve_right fun h => (hF h).2.1 (mem_slots.1 ha)
    obtain rfl := N.once a (mem_slots.1 ha) s hs s' hs' s1 s3
    have : ({a, b, c} : Finset L) = s := by
      refine Finset.eq_of_subset_of_card_le (fun d hd => ?_) (by rw [N.triple_card hs, Finset.card_eq_three.2 ⟨a, b, c, n1, n2, n, rfl⟩])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl <;> assumption
    rwa [this]
  have main : ∀ a b c : L, (ActiveProblem.retained B (slots x o ι) F).Adj (some a) (some b) → (ActiveProblem.retained B (slots x o ι) F).Adj (some a) (some c) →
      (ActiveProblem.retained B (slots x o ι) F).Adj (some b) (some c) → ({a, b, c} : Finset L) ∈ B := fun a b c h4 h5 h6 => by
    have ne : ∀ {a b : L}, (ActiveProblem.retained B (slots x o ι) F).Adj (some a) (some b) → a ≠ b := fun h e => h.ne (congrArg some e)
    by_cases ha : a ∈ slots x o ι
    · exact slot a b c ha h4 h5 (ne h6)
    by_cases hb : b ∈ slots x o ι
    · have := slot b a c hb h4.symm h6 (ne h5)
      rwa [Finset.insert_comm] at this
    by_cases hc : c ∈ slots x o ι
    · have := slot c a b hc h5.symm h6.symm (ne h4)
      rwa [show ({c, a, b} : Finset L) = {a, b, c} by ext; simp; tauto] at this
    have t := TwoThreefold.triangle (N.pairs hF h4) (N.pairs hF h5) (N.pairs hF h6)
    obtain ⟨s, hs, e⟩ := (N.bases _).1 (act_away (N.act ha) t (by simp))
    have : ({a, b, c} : Finset L) = s := by
      refine Finset.eq_of_subset_of_card_le (fun d hd => ?_) (by rw [N.triple_card hs, Finset.card_eq_three.2 ⟨a, b, c, ne h4, ne h5, ne h6, rfl⟩])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      exacts [(N.mem_image (N.act ha).2).1 (by rw [e]; simp), (N.mem_image (N.act hb).2).1 (by rw [e]; simp), (N.mem_image (N.act hc).2).1 (by rw [e]; simp)]
    rwa [this]
  rcases p with _ | a <;> rcases q with _ | b <;> rcases r with _ | c
  · exact h1.elim
  · exact h1.elim
  · exact h2.elim
  · exact absurd h3 (N.slots_apart hK hF h1 h2)
  · exact h3.elim
  · exact absurd h2 (N.slots_apart hK hF h1 h3)
  · exact absurd h1 (N.slots_apart hK hF h2 h3)
  · have := Finset.mem_map_of_mem (⟨Finset.map Function.Embedding.some, Finset.map_injective _⟩ : Finset L ↪ Finset (Option L)) (main a b c h1 h2 h3)
    simpa [lift, Finset.map_insert] using this

/-- **"No new square arises on splitting the labels"**: a new one "would have to use two copies of the same label as opposite vertices". -/
theorem square (hK : IsKS x) {F : SimpleGraph L} (hF : F ≤ extras x o ι) : NoSquare (ActiveProblem.retained B (slots x o ι) F) := by
  -- two opposite vertices with one ray
  have same : ∀ p q r s : Option L, p ≠ r → q ≠ s → ray o ι p = ray o ι r → (ActiveProblem.retained B (slots x o ι) F).Adj p q → (ActiveProblem.retained B (slots x o ι) F).Adj q r →
      (ActiveProblem.retained B (slots x o ι) F).Adj r s → ¬(ActiveProblem.retained B (slots x o ι) F).Adj s p := by
    rintro (_ | a) q (_ | b) s n m e h1 h2 h3 h4
    · exact n rfl
    · exact N.ne_pole b e.symm
    · exact N.ne_pole a e
    · have nab : a ≠ b := fun e => n (congrArg some e)
      have ha : a ∈ slots x o ι := mem_slots.2 (by by_contra h; exact nab (N.active_inj a b h e))
      have hb : b ∈ slots x o ι := mem_slots.2 (by by_contra h; exact nab (N.active_inj b a h e.symm).symm)
      exact m ((N.slots_common hK hF ha hb nab e h1 h2.symm).trans (N.slots_common hK hF ha hb nab e h4.symm h3).symm)
  intro p q r s h1 h2 h3 h4 h5 h6
  by_cases e : ray o ι p = ray o ι r
  · exact same p q r s h1 h2 e h3 h4 h5 h6
  by_cases e' : ray o ι q = ray o ι s
  · exact same q r s p h2 h1.symm e' h4 h5 h6 h3
  exact noSquare hK _ _ _ _ e e' (N.pairs hF h3) (N.pairs hF h4) (N.pairs hF h5) (N.pairs hF h6)

/-! ### From labels to rays: supports and choices -/

/-- The pairs that are kept, on the rays. -/
def kept (x : V → E) (o : V) (P : SimpleGraph V) : SimpleGraph V where
  Adj u v := (orthGraph x).Adj u v ∧ (Together (orthGraph x) u v ∨ P.Adj u v ∨ u = o ∨ v = o)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp (fun ⟨t, a, b, c⟩ => ⟨t, a, c, b⟩) fun h => h.imp SimpleGraph.Adj.symm Or.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit N in
lemma realises (hK : IsKS x) (P : SimpleGraph V) : Realises (kept x o P) {v | ¬(𝔾).Adj o v} (away 𝔾 o) x (x o) where
  rays := ⟨hK.ne_zero, hK.not_parallel⟩
  pole := hK.ne_zero o
  bases t ht := by
    have h := mem_bases.1 (mem_away.1 ht).1
    exact ⟨fun a ha b hb n => ⟨n, (h.1 a ha b hb n).2⟩, h.2⟩
  pairs _ _ h := h.1.2
  active _ h h' := h h'.2

/-- A set of rays gives a set of vertices of the retained graph. -/
lemma pull {F : SimpleGraph L} (hF : F ≤ extras x o ι) {c : Set V} (h : Indep (kept x o (F.map ι)) {v | ¬(𝔾).Adj o v} c) :
    Indep (ActiveProblem.retained B (slots x o ι) F) {p | ¬(ActiveProblem.retained B (slots x o ι) F).Adj none p} {p | ray o ι p ∈ c} := by
  refine ⟨fun p hp h1 => h.1 hp (N.pairs hF h1), fun p hp q hq h1 => h.2 _ hp _ hq ⟨N.pairs hF h1, ?_⟩⟩
  rcases p with _ | a <;> rcases q with _ | b
  · exact h1.elim
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · rcases h1 with h1 | h1
    · exact Or.inl (N.mates_adj h1).2
    · exact Or.inr (Or.inl ((N.map_iff hF (hF h1).2.1 (hF h1).2.2).2 h1))

/-- The bases named by a set of triples. -/
noncomputable def down (ι : L → V) (o : V) (H : Finset (Finset (Option L))) : Finset (Finset V) := H.image fun t => t.image (ray o ι)

omit N in
lemma down_meets {H : Finset (Finset (Option L))} {c : Set V} (h : Meets (down ι o H) c) : Meets H {p | ray o ι p ∈ c} := fun t ht => by
  obtain ⟨v, hv, h1⟩ := h _ (Finset.mem_image_of_mem _ ht)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
  exact ⟨p, hp, h1⟩

lemma down_sub {H : Finset (Finset (Option L))} (h : H ⊆ lift B) : down ι o H ⊆ away 𝔾 o := fun t ht => by
  obtain ⟨t', h1, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 (h h1)
  have : (s.map Function.Embedding.some).image (ray o ι) = s.image ι := by
    ext v; simp [ray]
  change (s.map Function.Embedding.some).image (ray o ι) ∈ _
  rw [this]; exact N.base hs

/-- **The support intervals hold for the labels**: a set of triples that cannot be met with a label selected (omitted) names a set of bases that cannot be met with its ray
selected (omitted). -/
lemma supports (hK : IsKS x) {F : SimpleGraph L} (hF : F ≤ extras x o ι) (p : Option L) :
    1 - HeightSupports.B (forceSize (ActiveProblem.retained B (slots x o ι) F) {a | ¬(ActiveProblem.retained B (slots x o ι) F).Adj none a} (lift B) p) ≤
        ThreeSquares.cosSq (x o) (x (ray o ι p)) ∧
      ThreeSquares.cosSq (x o) (x (ray o ι p)) ≤
        HeightSupports.B (forbidSize (ActiveProblem.retained B (slots x o ι) F) {a | ¬(ActiveProblem.retained B (slots x o ι) F).Adj none a} (lift B) p) := by
  have R := realises (o := o) hK (F.map ι)
  obtain ⟨h1, h2⟩ := support_interval R (ray o ι p)
  have small : ∀ H : Finset (Finset (Option L)), ((down ι o H).card : ℕ∞) ≤ H.card := fun H => by exact_mod_cast Finset.card_image_le
  constructor
  · refine le_trans (sub_le_sub_left (B_mono (le_iInf₂ fun H hH => ?_)) _) h1
    refine (forceSize_le (N.down_sub hH.1) fun ⟨c, c1, c2, c3⟩ => hH.2 ⟨_, N.pull hF c1, down_meets c2, c3⟩).trans (small H)
  · refine h2.trans (B_mono (le_iInf₂ fun H hH => ?_))
    exact (forbidSize_le (N.down_sub hH.1) fun ⟨c, c1, c2, c3⟩ => hH.2 ⟨_, N.pull hF c1, down_meets c2, c3⟩).trans (small H)

end

/-! ### The form -/

/-- **The active problem is an input of the programs**: for a system in which nine bases miss `X` and no active ray is in more than two, every labelling of the slots has
a set `F` of retained pairs with all conditions of `ActiveProblem.Form`. -/
theorem form (S : Nine x o) (N : Split x o B ι) : ∃ F : SimpleGraph L, F ≤ extras x o ι ∧ Form B (slots x o ι) F := by
  have hK := S.ks
  obtain ⟨F, hF, h1, h2⟩ := exists_minimal (N.unc hK)
  refine ⟨F, hF, ?_⟩
  have hP := Split.retained hF N.ne_pole
  have R := realises (o := o) hK (F.map ι)
  have nine : (away 𝔾 o).card = 9 := by have := away_card (x := x) (o := o); have := S.nine; omega
  have lm : ∀ {t}, t ∈ B → t.map Function.Embedding.some ∈ lift B := fun ht => Finset.mem_map_of_mem _ ht
  -- a set of rays that meets all nine bases without a kept pair is impossible
  have no : ¬∃ c, Indep (kept x o (F.map ι)) {v | ¬(𝔾).Adj o v} c ∧ Meets (away 𝔾 o) c := by
    rintro ⟨c, hc, c3⟩
    obtain ⟨c1, c2⟩ := N.pull hF hc
    obtain ⟨a, ha, b, hb, h⟩ := h1 {a | ι a ∈ c} ⟨fun a ha h => c1 (a := some a) ha h, fun t ht => by
      obtain ⟨v, q1, q2⟩ := c3 _ (N.base ht)
      obtain ⟨a, a1, rfl⟩ := Finset.mem_image.1 q1
      refine ⟨a, ⟨a1, q2⟩, fun b hb => ?_⟩
      by_contra n
      exact c2 (some b) hb.2 (some a) q2 (Or.inl ⟨n, t, ht, hb.1, a1⟩)⟩
    exact c2 (some a) ha (some b) hb (Or.inr h)
  -- "omit one base and restore the ray"
  have need : ∀ a, a ∉ slots x o ι → ∀ A ∈ B, a ∈ A → (∀ t ∈ B, a ∈ t → t ≠ A → ∀ u ∈ t, u ≠ a → times B u = 1) → ∃ b, F.Adj a b := by
    intro a ha A hA haA h
    have na := (N.act ha).2
    obtain ⟨u, h3, h4, h5⟩ := needs_edge R nine.le no (v := ι a) na (N.base hA) (Finset.mem_image_of_mem _ haA) (by
      rintro t0 ht0 hat hne u hut hua
      obtain ⟨t, ht, rfl⟩ := (N.bases t0).1 ht0
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hut
      have hat := (N.mem_image na).1 hat
      by_cases ob : (𝔾).Adj o (ι b)
      · exact Or.inl fun h => h ob
      right
      rintro s0 hs0 hus
      obtain ⟨s, hs, rfl⟩ := (N.bases s0).1 hs0
      have hus := (N.mem_image ob).1 hus
      have := h t ht hat (fun e => hne (by subst e; rfl)) b hb fun e => hua (by subst e; rfl)
      rw [Finset.card_le_one.1 this.le s (Finset.mem_filter.2 ⟨hs, hus⟩) t (Finset.mem_filter.2 ⟨ht, hb⟩)])
    obtain ⟨q, h4 | h4 | h4 | h4⟩ := h4
    · obtain ⟨t, ht, t1, t2⟩ := h4
      exact absurd t2 (h5 t (act_away (N.act ha) ht t1) t1)
    · obtain ⟨-, a', b, h6, h7, -⟩ := map_adj.1 h4
      obtain rfl := N.active_inj a a' na h7.symm
      exact ⟨b, h6⟩
    · exact absurd h4 (N.ne_pole a)
    · subst h4; exact absurd q.symm na
  exact {
    ends := fun a b h => ⟨fun h3 => (hF h).2.1 (mem_slots.1 h3), fun h3 => (hF h).2.2 (mem_slots.1 h3), fun m => (hF h).1.2 (N.mates_adj m).2⟩
    slots := fun p hp => N.slot_once hp
    triangle := N.triangle hK hF
    square := N.square hK hF
    blocked := h1
    minimal := h2
    eight := fun T hT h8 => by
      have sub : down ι o (lift T) ⊆ away 𝔾 o := N.down_sub (Finset.map_subset_map.2 hT)
      obtain ⟨c, hc, c3⟩ := can_meet R sub (Finset.card_image_le.trans (by unfold lift; rwa [Finset.card_map]))
      obtain ⟨c1, c2⟩ := N.pull hF hc
      refine ⟨{a | ι a ∈ c}, fun a ha h => c1 (a := some a) ha h, fun a ha b hb => ?_, fun t ht => ?_⟩
      · exact not_or.1 (c2 (some a) ha (some b) hb)
      · obtain ⟨q, q1, q2⟩ := down_meets c3 _ (Finset.mem_map_of_mem _ ht)
        obtain ⟨a, a1, rfl⟩ := Finset.mem_map.1 q1
        exact ⟨a, a1, q2⟩
    private_needs := fun a ha h3 => by
      obtain ⟨A, hA, h4⟩ := N.cover a
      exact need a ha A hA h4 fun t ht h5 n => absurd (Finset.card_le_one.1 h3.le t (Finset.mem_filter.2 ⟨ht, h5⟩) A (Finset.mem_filter.2 ⟨hA, h4⟩)) n
    ordinary_needs := fun a h3 t ht h4 h5 => by
      obtain ⟨p, q, n, e⟩ := Finset.card_eq_two.1 h3
      have mem : ∀ s, s ∈ B ∧ a ∈ s ↔ s = p ∨ s = q := fun s => by rw [← Finset.mem_filter (p := fun s => a ∈ s), e]; simp
      obtain ⟨A, hA, h6, h7⟩ : ∃ A ∈ B, a ∈ A ∧ ∀ s ∈ B, a ∈ s → s ≠ A → s = t := by
        rcases (mem t).1 ⟨ht, h4⟩ with rfl | rfl
        · have := (mem q).2 (Or.inr rfl)
          exact ⟨q, this.1, this.2, fun s h h' n => ((mem s).1 ⟨h, h'⟩).resolve_right n⟩
        · have := (mem p).2 (Or.inl rfl)
          exact ⟨p, this.1, this.2, fun s h h' n => ((mem s).1 ⟨h, h'⟩).resolve_left n⟩
      refine need a (fun h => ?_) A hA h6 fun s hs h8 h9 => h7 s hs h8 h9 ▸ h5
      have := N.slot_once h; omega
    load_one := fun a ha => by
      have b := one_general hK hP (N.act ha)
      have := S.nine
      rw [N.times_mul (N.act ha).2, N.count_eq S.low hF (N.act ha).2]
      have e : eps 𝔾 o (ι a) ≤ if ∃ p ∈ slots x o ι, Mates B a p then 1 else 0 := by
        unfold eps
        split_ifs with h3 h4 <;> try norm_num
        apply h4
        obtain ⟨y, ⟨m1, t, ht, m2, m3⟩, h5⟩ := h3
        obtain ⟨s, hs, rfl⟩ := (N.bases t).1 (act_away (N.act ha) ht m2)
        obtain ⟨p, p1, rfl⟩ := Finset.mem_image.1 m3
        exact ⟨p, mem_slots.2 h5, fun e => m1.ne (congrArg ι e), s, hs, (N.mem_image (N.act ha).2).1 m2, p1⟩
      omega
    load_two := fun a b h => by
      have h3 := pair_general hK hP ((N.map_iff hF (hF h).2.1 (hF h).2.2).2 h)
      have := S.nine
      rw [N.count_eq S.low hF (hF h).2.1, N.count_eq S.low hF (hF h).2.2]
      omega
    load_pair := fun t ht h h3 v h4 w h5 hp n1 n2 n3 h6 => by
      have nv : v ∉ slots x o ι := fun h7 => N.slots_apart hK hF h7 hp (Or.inl ⟨n1, t, ht, h4, h3⟩)
      have nw : w ∉ slots x o ι := fun h7 => N.slots_apart hK hF h7 hp (Or.inl ⟨n2, t, ht, h5, h3⟩)
      have hB : ({ι v, ι h, ι w} : Finset V) ∈ TwoThreefold.bases 𝔾 := TwoThreefold.triangle (N.mates_adj ⟨n1, t, ht, h4, h3⟩).1 (N.mates_adj ⟨n3, t, ht, h4, h5⟩).1
        (N.mates_adj ⟨n2.symm, t, ht, h3, h5⟩).1
      rw [N.times_mul (N.act nv).2, N.count_eq S.low hF (N.act nv).2] at h6
      rw [N.times_mul (N.act nv).2, N.count_eq S.low hF (N.act nw).2]
      exact (slot_general hK hP hB (mem_slots.1 hp) (N.act nv) (by rw [S.nine]; omega)).2
    numbers := ⟨fun t => ThreeSquares.cosSq (x (ray o ι t.1)) (x (ray o ι t.2)),
      solution_of (y := fun p => x (ray o ι p)) _ (fun p => hK.ne_zero _) fun p q h => (N.pairs hF h).2,
      fun p q h => (cosSq_eq_zero (hK.ne_zero _) (hK.ne_zero _)).2 (N.pairs hF h).2, fun _ _ => cosSq_symm _ _, fun p => N.supports hK hF p⟩ }

end Split
end NineTransfer
