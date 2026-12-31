import OneSide.Graphs

/-! # The ten configurations as parameters of the machine -/

namespace OneSide.Machine

def p_c3 : Par := ⟨0x78f1e3c78f1e3c78f, 0x120, [1, 2, 3], [([1], [2, 3]), ([2, 3], [1])], false⟩
theorem f_c3 : Fits p_c3 c3 := by
  refine ⟨by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨_, List.mem_cons_self⟩⟩ <;> decide +kernel
def p_c4t : Par := ⟨0xf9f3e7cf9f3e7cf9f, 0x34120, [1, 2, 3, 4], [([1, 3], [2, 4]), ([2, 4], [1, 3])], false⟩
theorem f_c4t : Fits p_c4t c4t := by
  refine ⟨by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨_, List.mem_cons_self⟩⟩ <;> decide +kernel
def p_c4a : Par := ⟨0xf9f3e7cf9f3e7cf9f, 0x120, [1, 2, 3, 4], [([1], [2, 3, 4]), ([2], [1, 3, 4])], false⟩
theorem f_c4a : Fits p_c4a c4a := by
  refine ⟨by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨_, List.mem_cons_self⟩⟩ <;> decide +kernel
def p_c4c : Par := ⟨0xf9f3e7cf9f3e7cf9f, 0x120, [1, 2, 3, 4], [([1], [2, 3, 4]), ([2, 3, 4], [1])], false⟩
theorem f_c4c : Fits p_c4c c4c := by
  refine ⟨by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨_, List.mem_cons_self⟩⟩ <;> decide +kernel
def p_c4d : Par := ⟨0xf9f3e7cf9f3e7cf9f, 0x120, [1, 2, 3, 4], [([1, 3], [2, 4]), ([2, 4], [1, 3])], true⟩
theorem f_c4d : Fits p_c4d c4d := by
  refine ⟨by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨_, List.mem_cons_self⟩⟩ <;> decide +kernel
def p_c4e : Par := ⟨0xf9f3e7cf9f3e7cf9f, 0x120, [1, 2, 3, 4], [([1, 3], [2, 4]), ([1, 4], [2, 3]), ([2, 3, 4], [1])], true⟩
theorem f_c4e : Fits p_c4e c4e := by
  refine ⟨by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨_, List.mem_cons_self⟩⟩ <;> decide +kernel
def p_c5 : Par := ⟨0x1fbf7efdfbf7efdfbf, 0x120, [1, 2, 3, 4, 5], [([1], [2, 3, 4, 5]), ([2, 3], [1, 4, 5]), ([2, 4], [1, 3, 5]), ([2, 5], [1, 3, 4]), ([1, 3], [2, 4, 5])], false⟩
theorem f_c5 : Fits p_c5 c5 := by
  refine ⟨by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨_, List.mem_cons_self⟩⟩ <;> decide +kernel
def p_c6z : Par := ⟨0x3fffffffffffffffff, 0x120, [1, 2, 3, 4, 5, 6], [([1], [2, 3, 4, 5, 6]), ([2, 3], [1, 4, 5, 6])], false⟩
theorem f_c6z : Fits p_c6z c6z := by
  refine ⟨by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨_, List.mem_cons_self⟩⟩ <;> decide +kernel
def p_c6o : Par := ⟨0x3fffffffffffffffff, 0x120, [1, 2, 3, 4, 5, 6], [([1, 3], [2, 4, 5, 6]), ([1, 4], [2, 3, 5, 6]), ([2, 3], [1, 4, 5, 6])], false⟩
theorem f_c6o : Fits p_c6o c6o := by
  refine ⟨by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨_, List.mem_cons_self⟩⟩ <;> decide +kernel
def p_c6t : Par := ⟨0x3fffffffffffffffff, 0x34120, [1, 2, 3, 4, 5, 6], [([1, 4], [2, 3, 5, 6]), ([2, 3], [1, 4, 5, 6]), ([2, 4, 5], [1, 3, 6]), ([2, 4, 6], [1, 3, 5])], false⟩
theorem f_c6t : Fits p_c6t c6t := by
  refine ⟨by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨_, List.mem_cons_self⟩⟩ <;> decide +kernel

end OneSide.Machine
