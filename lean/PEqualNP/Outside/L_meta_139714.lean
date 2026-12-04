import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139714

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [4, 0]⟩,
      ⟨.or, [1, 6]⟩],
      output := 7 }

end PEqualNP.Outside.L_meta_139714

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_139714 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216923606038006988 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139714.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139714.witness]
  · decide +kernel
