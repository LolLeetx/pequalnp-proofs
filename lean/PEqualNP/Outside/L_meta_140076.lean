import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140076

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [0, 1]⟩,
      ⟨.or, [6, 3]⟩,
      ⟨.and, [4, 7]⟩,
      ⟨.not, [8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_140076

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_140076 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (33776992918175743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140076.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140076.witness]
  · decide +kernel
