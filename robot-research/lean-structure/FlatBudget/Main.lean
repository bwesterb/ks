import FlatBudget.Budget
import FlatBudget.Stability
import FlatBudget.Pair

/-!
# Main theorems

`budget_theorem`, `table_theorem`: math-model 013.  `stability_theorem`: math-model 015.
The shares: `cost_private`, `cost_shared` (`Budget.lean`), `one_one`, `two_one` (`Share.lean`),
`both_win`, `both_win_eq` (`Pair.lean`).
-/

namespace FlatBudget

theorem budget_theorem : BudgetTheorem := budget

theorem table_theorem : TableTheorem := table

theorem stability_theorem : StabilityTheorem := stability

end FlatBudget
