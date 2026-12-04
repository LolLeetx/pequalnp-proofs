import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144169

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [5, 2]⟩,
      ⟨.not, [0]⟩,
      ⟨.or, [3, 6]⟩,
      ⟨.and, [8, 7]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144169

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144169 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691236189520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144169.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144169.witness]
  · decide +kernel
