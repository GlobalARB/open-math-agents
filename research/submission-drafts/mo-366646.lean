import OMAStatements.S_mo_366646

namespace InspectionCounterexample
open OMA.S_mo_366646

/-- One defective and one sound black gadget, three defective and two sound white gadgets. -/
def initial : Stock := ⟨1, 1, 3, 2⟩

/-- Inspect a black gadget on the first arrival. At every other decision use the
published greedy rule. The policy uses only the observable history and current color. -/
def testFirstBlack : Policy := fun h c =>
  if h.isEmpty && c == .black then true else greedy initial h c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem greedy_score : expected (greedy initial) initial 2 = 6/5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem better_score : expected testFirstBlack initial 2 = 43/35 := by
  decide +kernel

end InspectionCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366646.main) := by
  intro h
  have hx := h InspectionCounterexample.initial 2 InspectionCounterexample.testFirstBlack
  rw [InspectionCounterexample.better_score, InspectionCounterexample.greedy_score] at hx
  norm_num at hx
