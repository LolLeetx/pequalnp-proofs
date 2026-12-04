import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144128

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [2, 0]⟩,
      ⟨.not, [1]⟩,
      ⟨.and, [5, 7]⟩,
      ⟨.and, [8, 6]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144128

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144128 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3617008641061683200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144128.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144128.witness]
  · decide +kernel
