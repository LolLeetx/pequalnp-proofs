import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157965

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [5, 0]⟩,
      ⟨.or, [3, 6]⟩,
      ⟨.and, [6, 4]⟩,
      ⟨.not, [7]⟩,
      ⟨.or, [8, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_157965

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_157965 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462601601679445 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157965.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157965.witness]
  · decide +kernel
