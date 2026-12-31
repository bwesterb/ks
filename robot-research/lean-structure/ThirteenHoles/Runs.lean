import ThirteenHoles.Runs01
import ThirteenHoles.Runs02
import ThirteenHoles.Runs03
import ThirteenHoles.Runs04
import ThirteenHoles.Runs05
import ThirteenHoles.Runs06
import ThirteenHoles.Runs07
import ThirteenHoles.Runs08
import ThirteenHoles.Runs09
import ThirteenHoles.Runs10
import ThirteenHoles.Runs11
import TwoHoles.Sound

/-! # The integer check of 052f: all runs together (file written by num/gen_runs.py) -/

namespace ThirteenHoles.Check
open TwoHoles.Check

/-- One of the runs contains the code. -/
lemma part_of {r n lo c : ℕ} (h : part r n lo = true) (h1 : lo ≤ c) (h2 : c < lo + n) : part r 1 c = true := by
  have := allB_spec _ _ _ h c h1 h2
  simp only [part, allB, seq_eq, Bool.and_true]
  exact this

lemma all1 (c : ℕ) (h : c < 243) : part 1 1 c = true := by
  exact part_of run1_000 (by omega) (by omega)

lemma all2 (c : ℕ) (h : c < 243) : part 2 1 c = true := by
  by_cases h0 : c < 22
  · exact part_of run2_000 (by omega) (by omega)
  by_cases h22 : c < 37
  · exact part_of run2_022 (by omega) (by omega)
  by_cases h37 : c < 43
  · exact part_of run2_037 (by omega) (by omega)
  by_cases h43 : c < 49
  · exact part_of run2_043 (by omega) (by omega)
  by_cases h49 : c < 58
  · exact part_of run2_049 (by omega) (by omega)
  by_cases h58 : c < 71
  · exact part_of run2_058 (by omega) (by omega)
  by_cases h71 : c < 85
  · exact part_of run2_071 (by omega) (by omega)
  by_cases h85 : c < 88
  · exact part_of run2_085 (by omega) (by omega)
  by_cases h88 : c < 92
  · exact part_of run2_088 (by omega) (by omega)
  by_cases h92 : c < 94
  · exact part_of run2_092 (by omega) (by omega)
  by_cases h94 : c < 95
  · exact part_of run2_094 (by omega) (by omega)
  by_cases h95 : c < 97
  · exact part_of run2_095 (by omega) (by omega)
  by_cases h97 : c < 98
  · exact part_of run2_097 (by omega) (by omega)
  by_cases h98 : c < 103
  · exact part_of run2_098 (by omega) (by omega)
  by_cases h103 : c < 106
  · exact part_of run2_103 (by omega) (by omega)
  by_cases h106 : c < 112
  · exact part_of run2_106 (by omega) (by omega)
  by_cases h112 : c < 114
  · exact part_of run2_112 (by omega) (by omega)
  by_cases h114 : c < 118
  · exact part_of run2_114 (by omega) (by omega)
  by_cases h118 : c < 122
  · exact part_of run2_118 (by omega) (by omega)
  by_cases h122 : c < 126
  · exact part_of run2_122 (by omega) (by omega)
  by_cases h126 : c < 132
  · exact part_of run2_126 (by omega) (by omega)
  by_cases h132 : c < 139
  · exact part_of run2_132 (by omega) (by omega)
  by_cases h139 : c < 143
  · exact part_of run2_139 (by omega) (by omega)
  by_cases h143 : c < 148
  · exact part_of run2_143 (by omega) (by omega)
  by_cases h148 : c < 152
  · exact part_of run2_148 (by omega) (by omega)
  by_cases h152 : c < 158
  · exact part_of run2_152 (by omega) (by omega)
  by_cases h158 : c < 164
  · exact part_of run2_158 (by omega) (by omega)
  by_cases h164 : c < 169
  · exact part_of run2_164 (by omega) (by omega)
  by_cases h169 : c < 174
  · exact part_of run2_169 (by omega) (by omega)
  by_cases h174 : c < 176
  · exact part_of run2_174 (by omega) (by omega)
  by_cases h176 : c < 179
  · exact part_of run2_176 (by omega) (by omega)
  by_cases h179 : c < 185
  · exact part_of run2_179 (by omega) (by omega)
  by_cases h185 : c < 193
  · exact part_of run2_185 (by omega) (by omega)
  by_cases h193 : c < 196
  · exact part_of run2_193 (by omega) (by omega)
  by_cases h196 : c < 202
  · exact part_of run2_196 (by omega) (by omega)
  by_cases h202 : c < 206
  · exact part_of run2_202 (by omega) (by omega)
  by_cases h206 : c < 212
  · exact part_of run2_206 (by omega) (by omega)
  by_cases h212 : c < 220
  · exact part_of run2_212 (by omega) (by omega)
  by_cases h220 : c < 226
  · exact part_of run2_220 (by omega) (by omega)
  by_cases h226 : c < 230
  · exact part_of run2_226 (by omega) (by omega)
  by_cases h230 : c < 236
  · exact part_of run2_230 (by omega) (by omega)
  by_cases h236 : c < 242
  · exact part_of run2_236 (by omega) (by omega)
  exact part_of run2_242 (by omega) (by omega)

lemma all3 (c : ℕ) (h : c < 243) : part 3 1 c = true := by
  by_cases h0 : c < 37
  · exact part_of run3_000 (by omega) (by omega)
  by_cases h37 : c < 50
  · exact part_of run3_037 (by omega) (by omega)
  by_cases h50 : c < 77
  · exact part_of run3_050 (by omega) (by omega)
  by_cases h77 : c < 86
  · exact part_of run3_077 (by omega) (by omega)
  by_cases h86 : c < 91
  · exact part_of run3_086 (by omega) (by omega)
  by_cases h91 : c < 94
  · exact part_of run3_091 (by omega) (by omega)
  by_cases h94 : c < 95
  · exact part_of run3_094 (by omega) (by omega)
  by_cases h95 : c < 97
  · exact part_of run3_095 (by omega) (by omega)
  by_cases h97 : c < 99
  · exact part_of run3_097 (by omega) (by omega)
  by_cases h99 : c < 104
  · exact part_of run3_099 (by omega) (by omega)
  by_cases h104 : c < 107
  · exact part_of run3_104 (by omega) (by omega)
  by_cases h107 : c < 113
  · exact part_of run3_107 (by omega) (by omega)
  by_cases h113 : c < 118
  · exact part_of run3_113 (by omega) (by omega)
  by_cases h118 : c < 122
  · exact part_of run3_118 (by omega) (by omega)
  by_cases h122 : c < 125
  · exact part_of run3_122 (by omega) (by omega)
  by_cases h125 : c < 130
  · exact part_of run3_125 (by omega) (by omega)
  by_cases h130 : c < 133
  · exact part_of run3_130 (by omega) (by omega)
  by_cases h133 : c < 139
  · exact part_of run3_133 (by omega) (by omega)
  by_cases h139 : c < 145
  · exact part_of run3_139 (by omega) (by omega)
  by_cases h145 : c < 149
  · exact part_of run3_145 (by omega) (by omega)
  by_cases h149 : c < 155
  · exact part_of run3_149 (by omega) (by omega)
  by_cases h155 : c < 161
  · exact part_of run3_155 (by omega) (by omega)
  by_cases h161 : c < 173
  · exact part_of run3_161 (by omega) (by omega)
  by_cases h173 : c < 179
  · exact part_of run3_173 (by omega) (by omega)
  by_cases h179 : c < 190
  · exact part_of run3_179 (by omega) (by omega)
  by_cases h190 : c < 196
  · exact part_of run3_190 (by omega) (by omega)
  by_cases h196 : c < 202
  · exact part_of run3_196 (by omega) (by omega)
  by_cases h202 : c < 205
  · exact part_of run3_202 (by omega) (by omega)
  by_cases h205 : c < 211
  · exact part_of run3_205 (by omega) (by omega)
  by_cases h211 : c < 214
  · exact part_of run3_211 (by omega) (by omega)
  by_cases h214 : c < 221
  · exact part_of run3_214 (by omega) (by omega)
  by_cases h221 : c < 230
  · exact part_of run3_221 (by omega) (by omega)
  by_cases h230 : c < 239
  · exact part_of run3_230 (by omega) (by omega)
  exact part_of run3_239 (by omega) (by omega)

lemma all4 (c : ℕ) (h : c < 243) : part 4 1 c = true := by
  by_cases h0 : c < 35
  · exact part_of run4_000 (by omega) (by omega)
  by_cases h35 : c < 81
  · exact part_of run4_035 (by omega) (by omega)
  by_cases h81 : c < 102
  · exact part_of run4_081 (by omega) (by omega)
  by_cases h102 : c < 122
  · exact part_of run4_102 (by omega) (by omega)
  by_cases h122 : c < 148
  · exact part_of run4_122 (by omega) (by omega)
  by_cases h148 : c < 186
  · exact part_of run4_148 (by omega) (by omega)
  by_cases h186 : c < 219
  · exact part_of run4_186 (by omega) (by omega)
  exact part_of run4_219 (by omega) (by omega)

lemma all5' (c : ℕ) (h : c < 243) : part 5 1 c = true := by
  by_cases h0 : c < 32
  · exact part_of run5_000 (by omega) (by omega)
  by_cases h32 : c < 69
  · exact part_of run5_032 (by omega) (by omega)
  by_cases h69 : c < 103
  · exact part_of run5_069 (by omega) (by omega)
  by_cases h103 : c < 148
  · exact part_of run5_103 (by omega) (by omega)
  by_cases h148 : c < 192
  · exact part_of run5_148 (by omega) (by omega)
  exact part_of run5_192 (by omega) (by omega)

lemma all6 (c : ℕ) (h : c < 243) : part 6 1 c = true := by
  by_cases h0 : c < 22
  · exact part_of run6_000 (by omega) (by omega)
  by_cases h22 : c < 45
  · exact part_of run6_022 (by omega) (by omega)
  by_cases h45 : c < 69
  · exact part_of run6_045 (by omega) (by omega)
  by_cases h69 : c < 92
  · exact part_of run6_069 (by omega) (by omega)
  by_cases h92 : c < 116
  · exact part_of run6_092 (by omega) (by omega)
  by_cases h116 : c < 144
  · exact part_of run6_116 (by omega) (by omega)
  by_cases h144 : c < 171
  · exact part_of run6_144 (by omega) (by omega)
  by_cases h171 : c < 196
  · exact part_of run6_171 (by omega) (by omega)
  by_cases h196 : c < 225
  · exact part_of run6_196 (by omega) (by omega)
  exact part_of run6_225 (by omega) (by omega)

lemma all7 (c : ℕ) (h : c < 243) : part 7 1 c = true := by
  by_cases h0 : c < 22
  · exact part_of run7_000 (by omega) (by omega)
  by_cases h22 : c < 45
  · exact part_of run7_022 (by omega) (by omega)
  by_cases h45 : c < 69
  · exact part_of run7_045 (by omega) (by omega)
  by_cases h69 : c < 92
  · exact part_of run7_069 (by omega) (by omega)
  by_cases h92 : c < 116
  · exact part_of run7_092 (by omega) (by omega)
  by_cases h116 : c < 144
  · exact part_of run7_116 (by omega) (by omega)
  by_cases h144 : c < 171
  · exact part_of run7_144 (by omega) (by omega)
  by_cases h171 : c < 196
  · exact part_of run7_171 (by omega) (by omega)
  by_cases h196 : c < 225
  · exact part_of run7_196 (by omega) (by omega)
  exact part_of run7_225 (by omega) (by omega)

/-- **The whole check.** -/
theorem all_runs (r c : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ 7) (h : c < 243) : part r 1 c = true := by
  have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [all1 c h, all2 c h, all3 c h, all4 c h, all5' c h, all6 c h, all7 c h]

end ThirteenHoles.Check
