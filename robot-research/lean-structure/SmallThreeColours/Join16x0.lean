import SmallThreeColours.Start16x3

/-! # 16 vertices: 288 graphs made of triangles, 86912 states (written by `search/data.py`), checked by the kernel -/

namespace SmallThreeColours.Order16

set_option maxRecDepth 1000000

theorem bt0_ok : bt0.All (ok 16 B (List.range 16) (keys 16)) := ⟨b0_ok, by decide +kernel, b1_ok⟩
theorem bt1_ok : bt1.All (ok 16 B (List.range 16) (keys 16)) := ⟨b2_ok, by decide +kernel, b3_ok⟩
theorem bt2_ok : bt2.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt0_ok, by decide +kernel, bt1_ok⟩
theorem bt3_ok : bt3.All (ok 16 B (List.range 16) (keys 16)) := ⟨b4_ok, by decide +kernel, b5_ok⟩
theorem bt4_ok : bt4.All (ok 16 B (List.range 16) (keys 16)) := ⟨b6_ok, by decide +kernel, b7_ok⟩
theorem bt5_ok : bt5.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt3_ok, by decide +kernel, bt4_ok⟩
theorem bt6_ok : bt6.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt2_ok, by decide +kernel, bt5_ok⟩
theorem bt7_ok : bt7.All (ok 16 B (List.range 16) (keys 16)) := ⟨b8_ok, by decide +kernel, b9_ok⟩
theorem bt8_ok : bt8.All (ok 16 B (List.range 16) (keys 16)) := ⟨b10_ok, by decide +kernel, b11_ok⟩
theorem bt9_ok : bt9.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt7_ok, by decide +kernel, bt8_ok⟩
theorem bt10_ok : bt10.All (ok 16 B (List.range 16) (keys 16)) := ⟨b12_ok, by decide +kernel, b13_ok⟩
theorem bt11_ok : bt11.All (ok 16 B (List.range 16) (keys 16)) := ⟨b14_ok, by decide +kernel, b15_ok⟩
theorem bt12_ok : bt12.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt10_ok, by decide +kernel, bt11_ok⟩
theorem bt13_ok : bt13.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt9_ok, by decide +kernel, bt12_ok⟩
theorem bt14_ok : bt14.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt6_ok, by decide +kernel, bt13_ok⟩
theorem bt15_ok : bt15.All (ok 16 B (List.range 16) (keys 16)) := ⟨b16_ok, by decide +kernel, b17_ok⟩
theorem bt16_ok : bt16.All (ok 16 B (List.range 16) (keys 16)) := ⟨b18_ok, by decide +kernel, b19_ok⟩
theorem bt17_ok : bt17.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt15_ok, by decide +kernel, bt16_ok⟩
theorem bt18_ok : bt18.All (ok 16 B (List.range 16) (keys 16)) := ⟨b20_ok, by decide +kernel, b21_ok⟩
theorem bt19_ok : bt19.All (ok 16 B (List.range 16) (keys 16)) := ⟨b22_ok, by decide +kernel, b23_ok⟩
theorem bt20_ok : bt20.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt18_ok, by decide +kernel, bt19_ok⟩
theorem bt21_ok : bt21.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt17_ok, by decide +kernel, bt20_ok⟩
theorem bt22_ok : bt22.All (ok 16 B (List.range 16) (keys 16)) := ⟨b24_ok, by decide +kernel, b25_ok⟩
theorem bt23_ok : bt23.All (ok 16 B (List.range 16) (keys 16)) := ⟨b26_ok, by decide +kernel, b27_ok⟩
theorem bt24_ok : bt24.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt22_ok, by decide +kernel, bt23_ok⟩
theorem bt25_ok : bt25.All (ok 16 B (List.range 16) (keys 16)) := ⟨b28_ok, by decide +kernel, b29_ok⟩
theorem bt26_ok : bt26.All (ok 16 B (List.range 16) (keys 16)) := ⟨b30_ok, by decide +kernel, b31_ok⟩
theorem bt27_ok : bt27.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt25_ok, by decide +kernel, bt26_ok⟩
theorem bt28_ok : bt28.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt24_ok, by decide +kernel, bt27_ok⟩
theorem bt29_ok : bt29.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt21_ok, by decide +kernel, bt28_ok⟩
theorem bt30_ok : bt30.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt14_ok, by decide +kernel, bt29_ok⟩
theorem bt31_ok : bt31.All (ok 16 B (List.range 16) (keys 16)) := ⟨b32_ok, by decide +kernel, b33_ok⟩
theorem bt32_ok : bt32.All (ok 16 B (List.range 16) (keys 16)) := ⟨b34_ok, by decide +kernel, b35_ok⟩
theorem bt33_ok : bt33.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt31_ok, by decide +kernel, bt32_ok⟩
theorem bt34_ok : bt34.All (ok 16 B (List.range 16) (keys 16)) := ⟨b36_ok, by decide +kernel, b37_ok⟩
theorem bt35_ok : bt35.All (ok 16 B (List.range 16) (keys 16)) := ⟨b38_ok, by decide +kernel, b39_ok⟩
theorem bt36_ok : bt36.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt34_ok, by decide +kernel, bt35_ok⟩
theorem bt37_ok : bt37.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt33_ok, by decide +kernel, bt36_ok⟩
theorem bt38_ok : bt38.All (ok 16 B (List.range 16) (keys 16)) := ⟨b40_ok, by decide +kernel, b41_ok⟩
theorem bt39_ok : bt39.All (ok 16 B (List.range 16) (keys 16)) := ⟨b42_ok, by decide +kernel, b43_ok⟩
theorem bt40_ok : bt40.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt38_ok, by decide +kernel, bt39_ok⟩
theorem bt41_ok : bt41.All (ok 16 B (List.range 16) (keys 16)) := ⟨b44_ok, by decide +kernel, b45_ok⟩
theorem bt42_ok : bt42.All (ok 16 B (List.range 16) (keys 16)) := ⟨b46_ok, by decide +kernel, b47_ok⟩
theorem bt43_ok : bt43.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt41_ok, by decide +kernel, bt42_ok⟩
theorem bt44_ok : bt44.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt40_ok, by decide +kernel, bt43_ok⟩
theorem bt45_ok : bt45.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt37_ok, by decide +kernel, bt44_ok⟩
theorem bt46_ok : bt46.All (ok 16 B (List.range 16) (keys 16)) := ⟨b48_ok, by decide +kernel, b49_ok⟩
theorem bt47_ok : bt47.All (ok 16 B (List.range 16) (keys 16)) := ⟨b50_ok, by decide +kernel, b51_ok⟩
theorem bt48_ok : bt48.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt46_ok, by decide +kernel, bt47_ok⟩
theorem bt49_ok : bt49.All (ok 16 B (List.range 16) (keys 16)) := ⟨b52_ok, by decide +kernel, b53_ok⟩
theorem bt50_ok : bt50.All (ok 16 B (List.range 16) (keys 16)) := ⟨b54_ok, by decide +kernel, b55_ok⟩
theorem bt51_ok : bt51.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt49_ok, by decide +kernel, bt50_ok⟩
theorem bt52_ok : bt52.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt48_ok, by decide +kernel, bt51_ok⟩
theorem bt53_ok : bt53.All (ok 16 B (List.range 16) (keys 16)) := ⟨b56_ok, by decide +kernel, b57_ok⟩
theorem bt54_ok : bt54.All (ok 16 B (List.range 16) (keys 16)) := ⟨b58_ok, by decide +kernel, b59_ok⟩
theorem bt55_ok : bt55.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt53_ok, by decide +kernel, bt54_ok⟩
theorem bt56_ok : bt56.All (ok 16 B (List.range 16) (keys 16)) := ⟨b60_ok, by decide +kernel, b61_ok⟩
theorem bt57_ok : bt57.All (ok 16 B (List.range 16) (keys 16)) := ⟨b62_ok, by decide +kernel, b63_ok⟩
theorem bt58_ok : bt58.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt56_ok, by decide +kernel, bt57_ok⟩
theorem bt59_ok : bt59.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt55_ok, by decide +kernel, bt58_ok⟩
theorem bt60_ok : bt60.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt52_ok, by decide +kernel, bt59_ok⟩
theorem bt61_ok : bt61.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt45_ok, by decide +kernel, bt60_ok⟩
theorem bt62_ok : bt62.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt30_ok, by decide +kernel, bt61_ok⟩
theorem bt63_ok : bt63.All (ok 16 B (List.range 16) (keys 16)) := ⟨b64_ok, by decide +kernel, b65_ok⟩

end SmallThreeColours.Order16
