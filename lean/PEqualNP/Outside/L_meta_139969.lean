import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139969

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [3, 4]⟩,
      ⟨.not, [2]⟩,
      ⟨.and, [7, 6]⟩,
      ⟨.or, [3, 3]⟩,
      ⟨.or, [8, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_139969

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_139969 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379188984066604800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_139969.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139969.witness]
  · decide +kernel
