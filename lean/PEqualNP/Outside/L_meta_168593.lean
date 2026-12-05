import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168593

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [1, 5]⟩,
      ⟨.and, [6, 3]⟩,
      ⟨.and, [7, 3]⟩,
      ⟨.not, [4]⟩,
      ⟨.and, [8, 0]⟩,
      ⟨.or, [10, 9]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_168593

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_168593 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250072459411259391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168593.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168593.witness]
  · decide +kernel
