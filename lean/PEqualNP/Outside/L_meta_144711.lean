import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144711

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [4]⟩,
      ⟨.and, [0, 6]⟩,
      ⟨.or, [5, 7]⟩],
      output := 8 }

end PEqualNP.Outside.L_meta_144711

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144711 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414628010 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144711.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144711.witness]
  · decide +kernel
