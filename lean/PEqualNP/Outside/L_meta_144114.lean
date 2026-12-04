import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144114

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [1, 1]⟩,
      ⟨.and, [4, 6]⟩,
      ⟨.and, [5, 6]⟩,
      ⟨.or, [8, 7]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144114

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144114 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258967588864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144114.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144114.witness]
  · decide +kernel
