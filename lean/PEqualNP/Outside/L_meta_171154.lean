import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171154

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [4]⟩,
      ⟨.not, [5]⟩,
      ⟨.and, [1, 3]⟩,
      ⟨.and, [0, 8]⟩,
      ⟨.or, [7, 9]⟩,
      ⟨.and, [6, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_171154

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_171154 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (149533581443071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_171154.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_171154.witness]
  · decide +kernel
