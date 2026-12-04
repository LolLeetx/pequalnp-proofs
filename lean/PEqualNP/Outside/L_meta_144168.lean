import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144168

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [1, 0]⟩,
      ⟨.or, [4, 6]⟩,
      ⟨.and, [7, 5]⟩,
      ⟨.or, [3, 8]⟩,
      ⟨.and, [2, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_144168

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144168 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641000086335488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144168.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144168.witness]
  · decide +kernel
