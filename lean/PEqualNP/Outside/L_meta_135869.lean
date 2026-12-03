import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135869

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [12, 13]⟩], 14⟩

end PEqualNP.Outside.L_meta_135869

theorem PEqualNP.Outside.L_meta_135869 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 9 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18376374251410881274 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  refine ⟨PEqualNP.Outside.L_meta_135869.ckt, ?_, by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_135869.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
