import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68872

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [18, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [21, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [23, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [19, 20] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [22, 24] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [25, 26] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [27, 28] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [30, 29] }], output := 31 }

end PEqualNP.Outside.L_meta_68872

theorem PEqualNP.Outside.L_meta_68872 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11902869500 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_68872.witness, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_68872.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
