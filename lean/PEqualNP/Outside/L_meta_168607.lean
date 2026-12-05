import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168607

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [3, 5]⟩,
      ⟨.and, [6, 2]⟩,
      ⟨.not, [7]⟩,
      ⟨.and, [8, 1]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_168607

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_168607 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868082074069503180 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168607.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168607.witness]
  · decide +kernel
