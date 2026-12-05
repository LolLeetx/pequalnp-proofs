import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150648

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [3, 0]⟩,
      ⟨.and, [6, 5]⟩,
      ⟨.and, [6, 2]⟩,
      ⟨.and, [8, 1]⟩,
      ⟨.or, [7, 9]⟩,
      ⟨.not, [10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_150648

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_150648 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196766168137564159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_150648.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150648.witness]
  · decide +kernel
