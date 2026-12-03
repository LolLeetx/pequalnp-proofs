import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134583

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [0, 4]⟩,
      ⟨.or, [1, 3]⟩,
      ⟨.or, [2, 5]⟩,
      ⟨.or, [1, 5]⟩,
      ⟨.and, [6, 8]⟩,
      ⟨.or, [0, 10]⟩,
      ⟨.not, [10]⟩,
      ⟨.and, [3, 4]⟩,
      ⟨.not, [7]⟩,
      ⟨.or, [11, 14]⟩,
      ⟨.or, [12, 13]⟩,
      ⟨.or, [9, 16]⟩,
      ⟨.and, [15, 17]⟩],
      output := 18 }

end PEqualNP.Outside.L_meta_134583

theorem PEqualNP.Outside.L_meta_134583 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650323076090523 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_134583.witness (by decide +kernel)
