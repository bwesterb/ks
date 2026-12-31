import EightPattern.Finite

/-!
# Controls

* `shown_full`, `shown_isShown`: `shown8`, with its bases in another order, is one of the full tables; so the exception in `EveryTableClosed` is there
  for a reason (no certificate was found for it, and there is none if eight such bases exist in space).
* `changed_full`, `changed_closed`: change one contact of it, and there is a certificate, so the conclusion can hold.
* `strict_closed`: a table that needs strict inequalities, with a certificate for `strictOK`.
* `strict_wrong`: the same number is refused for the empty table.
-/

namespace EightPattern
open AlmostAllContacts

/-- `shown8` with the missing contacts `0, 5`; `1, 6`; `2, 7`. -/
def shownT : ℕ := 0x116a22182d38424196a04484d905940a22329064385a2086a1288
/-- One contact changed. -/
def changedT : ℕ := 0x116a32182d38424196604484d905940a2232906418da2086a1288

instance (t : ℕ) : Decidable (FullTable t) := by unfold FullTable; infer_instance

theorem shown_full : shownT < 8 ^ 72 ∧ FullTable shownT := by decide +kernel
theorem changed_full : changedT < 8 ^ 72 ∧ FullTable changedT := by decide +kernel

theorem shown_isShown : IsShown (fun i j => dg shownT i j - 1) := by
  refine ⟨fun i => [0, 3, 1, 4, 2, 5, 6, 7].getD i 0, fun _ => 1, by decide, fun i j hi hj e => ?_, fun i j hij => ?_⟩
  · have h : ∀ i j : Fin 8, [0, 3, 1, 4, 2, 5, 6, 7].getD i 0 = [0, 3, 1, 4, 2, 5, 6, 7].getD j 0 → i = j := by decide +kernel
    exact congrArg Fin.val (h ⟨i, hi⟩ ⟨j, hj⟩ e)
  have h : ∀ i j : Fin 8, i ≠ j → dg shownT ([0, 3, 1, 4, 2, 5, 6, 7].getD i 0) ([0, 3, 1, 4, 2, 5, 6, 7].getD j 0) - 1 = shown8 i j ∧ shown8 i j ≤ 3 := by
    decide +kernel
  obtain ⟨h1, h2⟩ := h i j hij
  show ps 1 (dg shownT _ _ - 1) = _
  rw [h1, ps_one h2]

theorem changed_closed : ∃ w, certOK 8 changedT w = true ∨ strictOK 8 changedT w = true :=
  ⟨0x13886e330006e648092e34b8d2404bffc24, Or.inl (by decide +kernel)⟩

def strictW : ℕ :=
  0x1c252d9458c9936489b224d8f64b94a54a5a26691256891a43d9a18cd0c5a84b43ce51e12cf01469ca33e599e08c90448cb24490de0c6904344b1a0e8d1fbf36f889a66fbfda7f080080099a46fbfda7f080080019a46043802060000104080820b32d8f7fb4f8325a12964d592264098f64ad9133449512344590c542d90963be4e8534e4cf03314c903218c831bc06901a146831b

theorem strict_closed : strictOK 8 0x69100021068804804000801a203658440041408010448 strictW = true := by decide +kernel
theorem strict_wrong : strictOK 8 0 strictW = false := by decide +kernel

end EightPattern
