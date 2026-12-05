import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158035

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [3, 2]⟩,
      ⟨.or, [4, 0]⟩,
      ⟨.not, [5]⟩,
      ⟨.and, [7, 8]⟩,
      ⟨.and, [9, 6]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_158035

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_158035 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4293962400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158035.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158035.witness]
  · decide +kernel
