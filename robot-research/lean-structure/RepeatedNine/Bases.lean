import RepeatedNine.Bases0
import RepeatedNine.Bases1
import RepeatedNine.Bases2

/-!
# Nine bases in each of the 745 graphs, by the kernel

READ THIS.  `good`: in every row of the list: nine different bases with five missing pairs (`J = 31`), at most two at a base, `E` as listed, every ray in one of them.
-/

namespace RepeatedNine

theorem good (m : Graph) : Good (rowOf m) := by
  refine of_decide_eq_true (parts (c := 5) (N := 149) (f := fun _ r _ => decide (Good r)) (by norm_num) (by norm_num) (fun k hk => ?_) m)
  interval_cases k
  exacts [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19, chunk20, chunk21, chunk22, chunk23, chunk24, chunk25, chunk26, chunk27, chunk28, chunk29, chunk30, chunk31, chunk32, chunk33, chunk34, chunk35, chunk36, chunk37, chunk38, chunk39, chunk40, chunk41, chunk42, chunk43, chunk44, chunk45, chunk46, chunk47, chunk48, chunk49, chunk50, chunk51, chunk52, chunk53, chunk54, chunk55, chunk56, chunk57, chunk58, chunk59, chunk60, chunk61, chunk62, chunk63, chunk64, chunk65, chunk66, chunk67, chunk68, chunk69, chunk70, chunk71, chunk72, chunk73, chunk74, chunk75, chunk76, chunk77, chunk78, chunk79, chunk80, chunk81, chunk82, chunk83, chunk84, chunk85, chunk86, chunk87, chunk88, chunk89, chunk90, chunk91, chunk92, chunk93, chunk94, chunk95, chunk96, chunk97, chunk98, chunk99, chunk100, chunk101, chunk102, chunk103, chunk104, chunk105, chunk106, chunk107, chunk108, chunk109, chunk110, chunk111, chunk112, chunk113, chunk114, chunk115, chunk116, chunk117, chunk118, chunk119, chunk120, chunk121, chunk122, chunk123, chunk124, chunk125, chunk126, chunk127, chunk128, chunk129, chunk130, chunk131, chunk132, chunk133, chunk134, chunk135, chunk136, chunk137, chunk138, chunk139, chunk140, chunk141, chunk142, chunk143, chunk144, chunk145, chunk146, chunk147, chunk148]

end RepeatedNine
