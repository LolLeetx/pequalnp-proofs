import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144138

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [5, 0]⟩,
      ⟨.or, [3, 2]⟩,
      ⟨.and, [6, 6]⟩,
      ⟨.or, [8, 7]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144138

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144138 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336677350178800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144138.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144138.witness]
  · decide +kernel
