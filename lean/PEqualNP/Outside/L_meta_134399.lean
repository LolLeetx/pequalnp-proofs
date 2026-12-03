import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134399

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [0, 3]⟩,
      ⟨.and, [4, 5]⟩,
      ⟨.or, [6, 7]⟩,
      ⟨.and, [2, 8]⟩,
      ⟨.and, [2, 4]⟩,
      ⟨.and, [1, 10]⟩,
      ⟨.not, [11]⟩,
      ⟨.or, [3, 5]⟩,
      ⟨.not, [13]⟩,
      ⟨.or, [1, 14]⟩,
      ⟨.and, [12, 15]⟩,
      ⟨.or, [9, 16]⟩],
      output := 17 }

end PEqualNP.Outside.L_meta_134399

theorem PEqualNP.Outside.L_meta_134399 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229705755496279295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_134399.witness (by decide +kernel)
