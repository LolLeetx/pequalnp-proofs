import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155815

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [2, 5]⟩,
      ⟨.not, [5]⟩,
      ⟨.and, [1, 4]⟩,
      ⟨.or, [8, 6]⟩,
      ⟨.or, [7, 2]⟩,
      ⟨.and, [10, 9]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_155815

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_155815 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641480532000768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_155815.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155815.witness]
  · decide +kernel
