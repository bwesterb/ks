import SmallThreeColours.Join16x0

/-! # 16 vertices: 288 graphs made of triangles, 86912 states (written by `search/data.py`), checked by the kernel -/

namespace SmallThreeColours.Order16

set_option maxRecDepth 1000000

theorem bt64_ok : bt64.All (ok 16 B (List.range 16) (keys 16)) := ⟨b66_ok, by decide +kernel, b67_ok⟩
theorem bt65_ok : bt65.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt63_ok, by decide +kernel, bt64_ok⟩
theorem bt66_ok : bt66.All (ok 16 B (List.range 16) (keys 16)) := ⟨b68_ok, by decide +kernel, b69_ok⟩
theorem bt67_ok : bt67.All (ok 16 B (List.range 16) (keys 16)) := ⟨b70_ok, by decide +kernel, b71_ok⟩
theorem bt68_ok : bt68.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt66_ok, by decide +kernel, bt67_ok⟩
theorem bt69_ok : bt69.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt65_ok, by decide +kernel, bt68_ok⟩
theorem bt70_ok : bt70.All (ok 16 B (List.range 16) (keys 16)) := ⟨b72_ok, by decide +kernel, b73_ok⟩
theorem bt71_ok : bt71.All (ok 16 B (List.range 16) (keys 16)) := ⟨b74_ok, by decide +kernel, b75_ok⟩
theorem bt72_ok : bt72.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt70_ok, by decide +kernel, bt71_ok⟩
theorem bt73_ok : bt73.All (ok 16 B (List.range 16) (keys 16)) := ⟨b76_ok, by decide +kernel, b77_ok⟩
theorem bt74_ok : bt74.All (ok 16 B (List.range 16) (keys 16)) := ⟨b78_ok, by decide +kernel, b79_ok⟩
theorem bt75_ok : bt75.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt73_ok, by decide +kernel, bt74_ok⟩
theorem bt76_ok : bt76.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt72_ok, by decide +kernel, bt75_ok⟩
theorem bt77_ok : bt77.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt69_ok, by decide +kernel, bt76_ok⟩
theorem bt78_ok : bt78.All (ok 16 B (List.range 16) (keys 16)) := ⟨b80_ok, by decide +kernel, b81_ok⟩
theorem bt79_ok : bt79.All (ok 16 B (List.range 16) (keys 16)) := ⟨b82_ok, by decide +kernel, b83_ok⟩
theorem bt80_ok : bt80.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt78_ok, by decide +kernel, bt79_ok⟩
theorem bt81_ok : bt81.All (ok 16 B (List.range 16) (keys 16)) := ⟨b84_ok, by decide +kernel, b85_ok⟩
theorem bt82_ok : bt82.All (ok 16 B (List.range 16) (keys 16)) := ⟨b86_ok, by decide +kernel, b87_ok⟩
theorem bt83_ok : bt83.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt81_ok, by decide +kernel, bt82_ok⟩
theorem bt84_ok : bt84.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt80_ok, by decide +kernel, bt83_ok⟩
theorem bt85_ok : bt85.All (ok 16 B (List.range 16) (keys 16)) := ⟨b88_ok, by decide +kernel, b89_ok⟩
theorem bt86_ok : bt86.All (ok 16 B (List.range 16) (keys 16)) := ⟨b90_ok, by decide +kernel, b91_ok⟩
theorem bt87_ok : bt87.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt85_ok, by decide +kernel, bt86_ok⟩
theorem bt88_ok : bt88.All (ok 16 B (List.range 16) (keys 16)) := ⟨b92_ok, by decide +kernel, b93_ok⟩
theorem bt89_ok : bt89.All (ok 16 B (List.range 16) (keys 16)) := ⟨b94_ok, by decide +kernel, b95_ok⟩
theorem bt90_ok : bt90.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt88_ok, by decide +kernel, bt89_ok⟩
theorem bt91_ok : bt91.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt87_ok, by decide +kernel, bt90_ok⟩
theorem bt92_ok : bt92.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt84_ok, by decide +kernel, bt91_ok⟩
theorem bt93_ok : bt93.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt77_ok, by decide +kernel, bt92_ok⟩
theorem bt94_ok : bt94.All (ok 16 B (List.range 16) (keys 16)) := ⟨b96_ok, by decide +kernel, b97_ok⟩
theorem bt95_ok : bt95.All (ok 16 B (List.range 16) (keys 16)) := ⟨b98_ok, by decide +kernel, b99_ok⟩
theorem bt96_ok : bt96.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt94_ok, by decide +kernel, bt95_ok⟩
theorem bt97_ok : bt97.All (ok 16 B (List.range 16) (keys 16)) := ⟨b100_ok, by decide +kernel, b101_ok⟩
theorem bt98_ok : bt98.All (ok 16 B (List.range 16) (keys 16)) := ⟨b102_ok, by decide +kernel, b103_ok⟩
theorem bt99_ok : bt99.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt97_ok, by decide +kernel, bt98_ok⟩
theorem bt100_ok : bt100.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt96_ok, by decide +kernel, bt99_ok⟩
theorem bt101_ok : bt101.All (ok 16 B (List.range 16) (keys 16)) := ⟨b104_ok, by decide +kernel, b105_ok⟩
theorem bt102_ok : bt102.All (ok 16 B (List.range 16) (keys 16)) := ⟨b106_ok, by decide +kernel, b107_ok⟩
theorem bt103_ok : bt103.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt101_ok, by decide +kernel, bt102_ok⟩
theorem bt104_ok : bt104.All (ok 16 B (List.range 16) (keys 16)) := ⟨b108_ok, by decide +kernel, b109_ok⟩
theorem bt105_ok : bt105.All (ok 16 B (List.range 16) (keys 16)) := ⟨b110_ok, by decide +kernel, b111_ok⟩
theorem bt106_ok : bt106.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt104_ok, by decide +kernel, bt105_ok⟩
theorem bt107_ok : bt107.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt103_ok, by decide +kernel, bt106_ok⟩
theorem bt108_ok : bt108.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt100_ok, by decide +kernel, bt107_ok⟩
theorem bt109_ok : bt109.All (ok 16 B (List.range 16) (keys 16)) := ⟨b112_ok, by decide +kernel, b113_ok⟩
theorem bt110_ok : bt110.All (ok 16 B (List.range 16) (keys 16)) := ⟨b114_ok, by decide +kernel, b115_ok⟩
theorem bt111_ok : bt111.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt109_ok, by decide +kernel, bt110_ok⟩
theorem bt112_ok : bt112.All (ok 16 B (List.range 16) (keys 16)) := ⟨b116_ok, by decide +kernel, b117_ok⟩
theorem bt113_ok : bt113.All (ok 16 B (List.range 16) (keys 16)) := ⟨b118_ok, by decide +kernel, b119_ok⟩
theorem bt114_ok : bt114.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt112_ok, by decide +kernel, bt113_ok⟩
theorem bt115_ok : bt115.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt111_ok, by decide +kernel, bt114_ok⟩
theorem bt116_ok : bt116.All (ok 16 B (List.range 16) (keys 16)) := ⟨b120_ok, by decide +kernel, b121_ok⟩
theorem bt117_ok : bt117.All (ok 16 B (List.range 16) (keys 16)) := ⟨b122_ok, by decide +kernel, b123_ok⟩
theorem bt118_ok : bt118.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt116_ok, by decide +kernel, bt117_ok⟩
theorem bt119_ok : bt119.All (ok 16 B (List.range 16) (keys 16)) := ⟨b124_ok, by decide +kernel, b125_ok⟩
theorem bt120_ok : bt120.All (ok 16 B (List.range 16) (keys 16)) := ⟨b126_ok, by decide +kernel, b127_ok⟩
theorem bt121_ok : bt121.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt119_ok, by decide +kernel, bt120_ok⟩
theorem bt122_ok : bt122.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt118_ok, by decide +kernel, bt121_ok⟩
theorem bt123_ok : bt123.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt115_ok, by decide +kernel, bt122_ok⟩
theorem bt124_ok : bt124.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt108_ok, by decide +kernel, bt123_ok⟩
theorem bt125_ok : bt125.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt93_ok, by decide +kernel, bt124_ok⟩
theorem bt126_ok : bt126.All (ok 16 B (List.range 16) (keys 16)) := ⟨bt62_ok, by decide +kernel, bt125_ok⟩

end SmallThreeColours.Order16
