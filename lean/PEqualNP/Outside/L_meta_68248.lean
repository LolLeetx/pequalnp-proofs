import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68248

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [17, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [18, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [21, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [22, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [24, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [16, 19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [20, 23] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [25, 26] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [27, 28] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [30, 29] }], output := 31 }

end PEqualNP.Outside.L_meta_68248

theorem PEqualNP.Outside.L_meta_68248 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1955048825 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_68248.witness, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_68248.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
