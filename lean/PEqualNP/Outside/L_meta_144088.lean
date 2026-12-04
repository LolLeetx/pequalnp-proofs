import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144088

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [4, 1]⟩,
      ⟨.not, [6]⟩,
      ⟨.or, [3, 7]⟩,
      ⟨.and, [8, 5]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144088

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144088 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967074180038656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144088.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144088.witness]
  · decide +kernel
