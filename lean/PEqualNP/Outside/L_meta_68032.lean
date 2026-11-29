import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68032

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [17, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [19, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [22, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [24, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [25, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [15, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [20, 21] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [23, 26] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [27, 28] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [30, 29] }], output := 31 }

end PEqualNP.Outside.L_meta_68032

theorem PEqualNP.Outside.L_meta_68032 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25300508367 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_68032.witness, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_68032.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
