import FiveLoose.Five3
import FiveLoose.Four1
import FiveLoose.Tree1

/-! The groups of `roots 15 4 0 …` together. -/

namespace FiveLoose.Search

theorem glue {R : List ℕ} {Q : ℕ → Prop} {m n k : ℕ} (e : m + n = k) (h1 : ∀ G ∈ List.take m R, Q G) (h2 : ∀ G ∈ List.take n (List.drop m R), Q G) :
    ∀ G ∈ List.take k R, Q G := fun G hG => by
  subst e
  rw [List.take_add, List.mem_append] at hG
  exact hG.elim (h1 G) (h2 G)

/-- All orders of five bases are refuted. -/
theorem five_all : ∀ G ∈ roots 15 4 0 [0, 7] (base 5 15 bases3), Refuted par3 G 0 := by
  have h0 : ∀ G ∈ List.take 0 (roots 15 4 0 [0, 7] (base 5 15 bases3)), Refuted par3 G 0 := fun G hG => by simp at hG
  have h1 := glue (k := 150) rfl h0 rR0
  have h2 := glue (k := 300) rfl h1 rR1
  have h3 := glue (k := 450) rfl h2 rR2
  have h4 := glue (k := 600) rfl h3 rR3
  have h5 := glue (k := 750) rfl h4 rR4
  have h6 := glue (k := 798) rfl h5 rR5
  have h7 := glue (k := 948) rfl h6 rR6
  have h8 := glue (k := 997) rfl h7 rR7
  have h9 := glue (k := 1132) rfl h8 rR8
  have h10 := glue (k := 1192) rfl h9 rR9
  have h11 := glue (k := 1342) rfl h10 rR10
  have h12 := glue (k := 1492) rfl h11 rR11
  have h13 := glue (k := 1642) rfl h12 rR12
  have h14 := glue (k := 1792) rfl h13 rR13
  have h15 := glue (k := 1942) rfl h14 rR14
  have h16 := glue (k := 2092) rfl h15 rR15
  have h17 := glue (k := 2179) rfl h16 rR16
  have h18 := glue (k := 2329) rfl h17 rR17
  have h19 := glue (k := 2395) rfl h18 rR18
  have h20 := glue (k := 2545) rfl h19 rR19
  have h21 := glue (k := 2598) rfl h20 rR20
  have h22 := glue (k := 2748) rfl h21 rR21
  have h23 := glue (k := 2895) rfl h22 rR22
  have h24 := glue (k := 2979) rfl h23 rR23
  have h25 := glue (k := 3059) rfl h24 rR24
  have h26 := glue (k := 3118) rfl h25 rR25
  have h27 := glue (k := 3155) rfl h26 rR26
  have h28 := glue (k := 3174) rfl h27 rR27
  have h29 := glue (k := 3188) rfl h28 rR28
  have h30 := glue (k := 3198) rfl h29 rR29
  have h31 := glue (k := 3277) rfl h30 rR30
  have h32 := glue (k := 3318) rfl h31 rR31
  have h33 := glue (k := 3335) rfl h32 rR32
  have h34 := glue (k := 3358) rfl h33 rR33
  have h35 := glue (k := 3374) rfl h34 rR34
  have h36 := glue (k := 3379) rfl h35 rR35
  have h37 := glue (k := 3397) rfl h36 rR36
  have h38 := glue (k := 3419) rfl h37 rR37
  have h39 := glue (k := 3495) rfl h38 rR38
  have h40 := glue (k := 3518) rfl h39 rR39
  have h41 := glue (k := 3534) rfl h40 rR40
  have h42 := glue (k := 3555) rfl h41 rR41
  have h43 := glue (k := 3575) rfl h42 rR42
  have h44 := glue (k := 3586) rfl h43 rR43
  have h45 := glue (k := 3598) rfl h44 rR44
  have h46 := glue (k := 3600) rfl h45 rR45
  have e : (roots 15 4 0 [0, 7] (base 5 15 bases3)).length = 3600 := by decide +kernel
  rwa [List.take_of_length_le e.le] at h46

end FiveLoose.Search
