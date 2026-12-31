import ThreeZeros.Five
import ThreeZeros.Big3
import ThreeZeros.Big7

/-! Data, written by `num/data.py`: complete lists of systems of bases and search certificates.  Every table is checked by the kernel. -/

namespace ThreeZeros
open ThreeCentres.Check

theorem lone_ok : [H3, H7].all lone = true := by decide +kernel

theorem results : ∀ L ∈ M5, easy L = true ∨ Result L := by
  have l := List.all_eq_true.1 lone_ok
  exact List.forall_mem_cons.2 ⟨Or.inl (by decide +kernel),
    List.forall_mem_cons.2 ⟨Or.inl (by decide +kernel),
    List.forall_mem_cons.2 ⟨Or.inl (by decide +kernel),
    List.forall_mem_cons.2 ⟨Or.inr (Or.inr ⟨l H3 (by simp), Or.inr ⟨rfl, g3⟩, h3_strings⟩),
    List.forall_mem_cons.2 ⟨Or.inl (by decide +kernel),
    List.forall_mem_cons.2 ⟨Or.inr h5,
    List.forall_mem_cons.2 ⟨Or.inr h6,
    List.forall_mem_cons.2 ⟨Or.inr (Or.inr ⟨l H7 (by simp), Or.inl ⟨rfl, g7⟩, h7_strings⟩),
    List.forall_mem_cons.2 ⟨Or.inr h8,
    fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩

end ThreeZeros
