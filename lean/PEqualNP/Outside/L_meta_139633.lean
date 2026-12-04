import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139633

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [4, 5]⟩,
      ⟨.and, [6, 0]⟩],
      output := 7 }

end PEqualNP.Outside.L_meta_139633

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_139633 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382472990720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139633.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139633.witness]
  · decide +kernel
