import FourLoose.Bits

/-!
# The search through all contact rows

A *row* says which rays are at a right angle to which slot of a base.  `go` runs through the rays and puts each into no slot or into one of the three
slots; slots are used in order, since they can be renumbered.  It is told which pairs of rays exclude each other in one slot (`near`) or in two slots
(`adj`), a test `ref` for impossible rows and a test `acc` that every row has to pass.
-/

namespace FourLoose

/-- A ray for the search: its number, the masks of the rays that cannot be in the same slot and in another slot, and its flags (`hit`). -/
inductive RD
  | mk (idx near adj hit : ℕ)

def RD.idx : RD → ℕ | mk a _ _ _ => a
def RD.near : RD → ℕ | mk _ a _ _ => a
def RD.adj : RD → ℕ | mk _ _ a _ => a
def RD.hit : RD → ℕ | mk _ _ _ a => a

/-- The search.  Lists `l`, masks `n` and flags `h` of the three slots. -/
def go (ref : ℕ → List ℕ → List ℕ → List ℕ → Bool) (acc : ℕ → ℕ → ℕ → Bool) : List RD → List ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _, _, _, _, _, _ => true
  | RD.mk i near adj hit :: rs, l₀, l₁, l₂, n₀, n₁, n₂, h₀, h₁, h₂ =>
    go ref acc rs l₀ l₁ l₂ n₀ n₁ n₂ h₀ h₁ h₂ &&
    ((!Nat.beq (near &&& n₀) 0 || !Nat.beq (adj &&& (n₁ ||| n₂)) 0 || ref i l₀ l₁ l₂) ||
      (acc (h₀ ||| hit) h₁ h₂ && go ref acc rs (i :: l₀) l₁ l₂ (n₀ ||| 2 ^ i) n₁ n₂ (h₀ ||| hit) h₁ h₂)) &&
    ((l₀.isEmpty || !Nat.beq (near &&& n₁) 0 || !Nat.beq (adj &&& (n₀ ||| n₂)) 0 || ref i l₁ l₀ l₂) ||
      (acc h₀ (h₁ ||| hit) h₂ && go ref acc rs l₀ (i :: l₁) l₂ n₀ (n₁ ||| 2 ^ i) n₂ h₀ (h₁ ||| hit) h₂)) &&
    ((l₁.isEmpty || !Nat.beq (near &&& n₂) 0 || !Nat.beq (adj &&& (n₀ ||| n₁)) 0 || ref i l₂ l₀ l₁) ||
      (acc h₀ h₁ (h₂ ||| hit) && go ref acc rs l₀ l₁ (i :: l₂) n₀ n₁ (n₂ ||| 2 ^ i) h₀ h₁ (h₂ ||| hit)))

/-- What is known about a real row `N j i` (the ray `i` is at a right angle to the slot `j`), for the data of the search. -/
structure Real (ref : ℕ → List ℕ → List ℕ → List ℕ → Bool) (D : List RD) (N : Fin 3 → ℕ → Prop) : Prop where
  near : ∀ r ∈ D, ∀ j k, N j r.idx → N j k → r.near.testBit k = false
  adj : ∀ r ∈ D, ∀ j j' k, j ≠ j' → N j r.idx → N j' k → r.adj.testBit k = false
  one : ∀ r ∈ D, ∀ j j', N j r.idx → N j' r.idx → j = j'
  ref : ∀ p q r : Fin 3, p ≠ q → p ≠ r → q ≠ r → ∀ i A B C, ref i A B C = true → N p i → (∀ a ∈ A, N p a) → (∀ a ∈ B, N q a) → (∀ a ∈ C, N r a) → False

/-- One slot of the state of the search. -/
structure Slot (Q : ℕ → Prop) (N : ℕ → Prop) (hitOf : ℕ → ℕ) (D : List RD) (l : List ℕ) (n h : ℕ) : Prop where
  real : ∀ i ∈ l, N i
  mask : ∀ k, n.testBit k = true → k ∈ l
  flag : ∀ i ∈ l, hitOf i &&& h = hitOf i
  done : ∀ i, N i → i ∈ l ∨ ∃ r ∈ D, r.idx = i
  good : Q h

lemma Slot.skip {Q N : ℕ → Prop} {hitOf : ℕ → ℕ} {r : RD} {rs : List RD} {l : List ℕ} {n h : ℕ} (s : Slot Q N hitOf (r :: rs) l n h) (no : ¬N r.idx) :
    Slot Q N hitOf rs l n h :=
  ⟨s.real, s.mask, s.flag, fun i hi => (s.done i hi).imp id fun ⟨r', h1, h2⟩ => by
    rcases List.mem_cons.1 h1 with rfl | h1
    · exact absurd (h2 ▸ hi) no
    · exact ⟨r', h1, h2⟩, s.good⟩

lemma Slot.add {Q N : ℕ → Prop} {hitOf : ℕ → ℕ} {r : RD} {rs : List RD} {l : List ℕ} {n h : ℕ} (s : Slot Q N hitOf (r :: rs) l n h) (yes : N r.idx)
    (e : hitOf r.idx = r.hit) (qa : Q (h ||| r.hit)) : Slot Q N hitOf rs (r.idx :: l) (n ||| 2 ^ r.idx) (h ||| r.hit) where
  real i hi := by
    rcases List.mem_cons.1 hi with rfl | hi
    · exact yes
    · exact s.real i hi
  mask k hk := by
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hk
    rcases hk with hk | hk
    · exact List.mem_cons_of_mem _ (s.mask k hk)
    · rw [← of_decide_eq_true hk]; exact List.mem_cons_self
  flag i hi := by
    have mono : ∀ a b c : ℕ, a &&& b = a → a &&& (b ||| c) = a := fun a b c h => Nat.eq_of_testBit_eq fun i => by
      have := congrArg (fun n => Nat.testBit n i) h
      simp only [Nat.testBit_and, Nat.testBit_or] at this ⊢
      cases h1 : a.testBit i <;> simp_all
    rcases List.mem_cons.1 hi with rfl | hi
    · rw [e, Nat.or_comm]; exact mono _ _ _ (Nat.and_self _)
    · exact mono _ _ _ (s.flag i hi)
  done i hi := by
    rcases s.done i hi with h | ⟨r', h1, h2⟩
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 h1 with rfl | h1
      · exact Or.inl (h2 ▸ List.mem_cons_self)
      · exact Or.inr ⟨r', h1, h2⟩
  good := qa

lemma clear {m n : ℕ} (h : ∀ k, n.testBit k = true → m.testBit k = false) : (!Nat.beq (m &&& n) 0) = false := by
  have : m &&& n = 0 := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases e : n.testBit i
    · simp
    · simp [h i e]
  rw [this]; rfl

/-- Up to the numbering of the slots, the row `N` has flags inside flags that pass the test. -/
def Found (Q : ℕ → Prop) (acc : ℕ → ℕ → ℕ → Bool) (N : Fin 3 → ℕ → Prop) (hitOf : ℕ → ℕ) : Prop :=
  ∃ p q r : Fin 3, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ ∃ k₀ k₁ k₂, acc k₀ k₁ k₂ = true ∧ (Q k₀ ∧ Q k₁ ∧ Q k₂) ∧ (∀ i, N p i → hitOf i &&& k₀ = hitOf i) ∧ (∀ i, N q i → hitOf i &&& k₁ = hitOf i) ∧
      ∀ i, N r i → hitOf i &&& k₂ = hitOf i

/-- **The search is complete**: every real row, up to the numbering of the slots, has flags that pass the test. -/
theorem go_sound {Q : ℕ → Prop} {ref : ℕ → List ℕ → List ℕ → List ℕ → Bool} {acc : ℕ → ℕ → ℕ → Bool} {N : Fin 3 → ℕ → Prop} {hitOf : ℕ → ℕ} :
    ∀ (D : List RD), Real ref D N → (∀ r ∈ D, hitOf r.idx = r.hit) → (∀ r ∈ D, ∀ h, Q h → Q (h ||| r.hit)) → ∀ (p q r : Fin 3), p ≠ q → p ≠ r → q ≠ r → ∀ (l₀ l₁ l₂ : List ℕ) (n₀ n₁ n₂ h₀ h₁ h₂ : ℕ),
    go ref acc D l₀ l₁ l₂ n₀ n₁ n₂ h₀ h₁ h₂ = true → acc h₀ h₁ h₂ = true → Slot Q (N p) hitOf D l₀ n₀ h₀ → Slot Q (N q) hitOf D l₁ n₁ h₁ → Slot Q (N r) hitOf D l₂ n₂ h₂ →
    (l₀ = [] → l₁ = []) → (l₁ = [] → l₂ = []) → (l₀ = [] → n₀ = 0 ∧ h₀ = 0) → (l₁ = [] → n₁ = 0 ∧ h₁ = 0) → (l₂ = [] → n₂ = 0 ∧ h₂ = 0) →
    Found Q acc N hitOf := by
  intro D
  induction D with
  | nil =>
    intro _ _ _ p q r pq pr qr l₀ l₁ l₂ n₀ n₁ n₂ h₀ h₁ h₂ _ ha s₀ s₁ s₂ _ _ _ _ _
    have all : ∀ {M : ℕ → Prop} {l n h}, Slot Q M hitOf [] l n h → ∀ i, M i → hitOf i &&& h = hitOf i := fun s i hi => by
      rcases s.done i hi with h | ⟨r, h, -⟩
      · exact s.flag i h
      · simp at h
    exact ⟨p, q, r, pq, pr, qr, h₀, h₁, h₂, ha, ⟨s₀.good, s₁.good, s₂.good⟩, all s₀, all s₁, all s₂⟩
  | cons d rs ih =>
    intro hR hh hQ p q r pq pr qr l₀ l₁ l₂ n₀ n₁ n₂ h₀ h₁ h₂ hg ha s₀ s₁ s₂ e01 e12 z₀ z₁ z₂
    have hR' : Real ref rs N := ⟨fun r hr => hR.near r (List.mem_cons_of_mem _ hr), fun r hr => hR.adj r (List.mem_cons_of_mem _ hr),
      fun r hr => hR.one r (List.mem_cons_of_mem _ hr), hR.ref⟩
    have hh' : ∀ r ∈ rs, hitOf r.idx = r.hit := fun r hr => hh r (List.mem_cons_of_mem _ hr)
    have hd : d ∈ d :: rs := List.mem_cons_self
    have IH := ih hR' hh' fun r hr => hQ r (List.mem_cons_of_mem _ hr)
    obtain ⟨i, near, adj, hit⟩ := d
    simp only [go, Bool.and_eq_true] at hg
    obtain ⟨⟨⟨g0, g1⟩, g2⟩, g3⟩ := hg
    have one := hR.one _ hd
    have hit' := hh _ hd
    have qa := hQ _ hd
    -- a slot is only tried in vain if the row is impossible
    have open' : ∀ {a b c : Fin 3} {la lb lc : List ℕ} {na nb nc ha hb hc : ℕ}, a ≠ b → a ≠ c → b ≠ c → Slot Q (N a) hitOf (RD.mk i near adj hit :: rs) la na ha →
        Slot Q (N b) hitOf (RD.mk i near adj hit :: rs) lb nb hb → Slot Q (N c) hitOf (RD.mk i near adj hit :: rs) lc nc hc → N a i →
        (!Nat.beq (near &&& na) 0) = false ∧ (!Nat.beq (adj &&& (nb ||| nc)) 0) = false ∧ ref i la lb lc = false := by
      intro a b c la lb lc na nb nc _ _ _ ab ac bc sa sb sc hN
      refine ⟨clear fun k hk => hR.near _ hd a k hN (sa.real k (sa.mask k hk)), clear fun k hk => ?_, ?_⟩
      · rw [Nat.testBit_or, Bool.or_eq_true] at hk
        rcases hk with hk | hk
        · exact hR.adj _ hd a b k ab hN (sb.real k (sb.mask k hk))
        · exact hR.adj _ hd a c k ac hN (sc.real k (sc.mask k hk))
      · by_contra h
        exact hR.ref a b c ab ac bc i la lb lc (by simpa using h) hN sa.real sb.real sc.real
    -- into the first slot
    have first : ∀ (p q r : Fin 3), p ≠ q → p ≠ r → q ≠ r → N p i → Slot Q (N p) hitOf (RD.mk i near adj hit :: rs) l₀ n₀ h₀ →
        Slot Q (N q) hitOf (RD.mk i near adj hit :: rs) l₁ n₁ h₁ → Slot Q (N r) hitOf (RD.mk i near adj hit :: rs) l₂ n₂ h₂ → Found Q acc N hitOf := by
      intro p q r pq pr qr hN s₀ s₁ s₂
      obtain ⟨c1, c2, c3⟩ := open' pq pr qr s₀ s₁ s₂ hN
      rw [c1, c2, c3, Bool.false_or, Bool.false_or, Bool.false_or, Bool.and_eq_true] at g1
      exact IH p q r pq pr qr (i :: l₀) l₁ l₂ _ _ _ _ _ _ g1.2 g1.1 (s₀.add hN hit' (qa _ s₀.good)) (s₁.skip fun h => pq (one _ _ hN h)) (s₂.skip fun h => pr (one _ _ hN h))
        (by simp) e12 (by simp) z₁ z₂
    -- into the second slot
    have second : l₀ ≠ [] → ∀ (q r : Fin 3), p ≠ q → p ≠ r → q ≠ r → N q i →
        Slot Q (N q) hitOf (RD.mk i near adj hit :: rs) l₁ n₁ h₁ → Slot Q (N r) hitOf (RD.mk i near adj hit :: rs) l₂ n₂ h₂ → Found Q acc N hitOf := by
      intro h0 q r pq pr qr hN s₁ s₂
      obtain ⟨c1, c2, c3⟩ := open' pq.symm qr pr s₁ s₀ s₂ hN
      have c0 : l₀.isEmpty = false := by cases l₀ <;> simp_all
      rw [c0, c1, c2, c3, Bool.false_or, Bool.false_or, Bool.false_or, Bool.false_or, Bool.and_eq_true] at g2
      exact IH p q r pq pr qr l₀ (i :: l₁) l₂ _ _ _ _ _ _ g2.2 g2.1 (s₀.skip fun h => pq (one _ _ h hN)) (s₁.add hN hit' (qa _ s₁.good)) (s₂.skip fun h => qr (one _ _ hN h))
        (fun h => absurd h h0) (by simp) z₀ (by simp) z₂
    by_cases hp : N p i
    · exact first p q r pq pr qr hp s₀ s₁ s₂
    by_cases hq : N q i
    · by_cases h0 : l₀ = []
      · obtain rfl := h0; obtain rfl := e01 rfl
        obtain ⟨rfl, rfl⟩ := z₀ rfl; obtain ⟨rfl, rfl⟩ := z₁ rfl
        exact first q p r pq.symm qr pr hq s₁ s₀ s₂
      · exact second h0 q r pq pr qr hq s₁ s₂
    by_cases hr : N r i
    · by_cases h1 : l₁ = []
      · obtain rfl := h1; obtain rfl := e12 rfl
        obtain ⟨rfl, rfl⟩ := z₁ rfl; obtain ⟨rfl, rfl⟩ := z₂ rfl
        by_cases h0 : l₀ = []
        · obtain rfl := h0
          obtain ⟨rfl, rfl⟩ := z₀ rfl
          exact first r q p qr.symm pr.symm pq.symm hr s₂ s₁ s₀
        · exact second h0 r q pr pq qr.symm hr s₂ s₁
      · obtain ⟨c1, c2, c3⟩ := open' pr.symm qr.symm pq s₂ s₀ s₁ hr
        have c0 : l₁.isEmpty = false := by cases l₁ <;> simp_all
        rw [c0, c1, c2, c3, Bool.false_or, Bool.false_or, Bool.false_or, Bool.false_or, Bool.and_eq_true] at g3
        exact IH p q r pq pr qr l₀ l₁ (i :: l₂) _ _ _ _ _ _ g3.2 g3.1 (s₀.skip hp) (s₁.skip hq) (s₂.add hr hit' (qa _ s₂.good)) e01 (fun h => absurd h h1) z₀ z₁ (by simp)
    exact IH p q r pq pr qr l₀ l₁ l₂ _ _ _ _ _ _ g0 ha (s₀.skip hp) (s₁.skip hq) (s₂.skip hr) e01 e12 z₀ z₁ z₂

/-- The search from the start. -/
theorem go_start {Q : ℕ → Prop} {ref : ℕ → List ℕ → List ℕ → List ℕ → Bool} {acc : ℕ → ℕ → ℕ → Bool} {N : Fin 3 → ℕ → Prop} {hitOf : ℕ → ℕ} {D : List RD} (hR : Real ref D N)
    (hh : ∀ r ∈ D, hitOf r.idx = r.hit) (Q0 : Q 0) (hQ : ∀ r ∈ D, ∀ h, Q h → Q (h ||| r.hit)) (all : ∀ j i, N j i → ∃ r ∈ D, r.idx = i) (h0 : acc 0 0 0 = true) (h : go ref acc D [] [] [] 0 0 0 0 0 0 = true) :
    Found Q acc N hitOf := by
  have s : ∀ j, Slot Q (N j) hitOf D [] 0 0 := fun j => ⟨by simp, by simp, by simp, fun i hi => Or.inr (all j i hi), Q0⟩
  exact go_sound D hR hh hQ 0 1 2 (by decide) (by decide) (by decide) _ _ _ _ _ _ _ _ _ h h0 (s 0) (s 1) (s 2) (by simp) (by simp) (by simp) (by simp) (by simp)

end FourLoose
