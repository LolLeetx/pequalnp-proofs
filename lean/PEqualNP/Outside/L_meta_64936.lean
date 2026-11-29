import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64936_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [21, 20]⟩], 22⟩

end PEqualNP.Outside.L_meta_64936_aux

theorem PEqualNP.Outside.L_meta_64936 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332867 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64936_aux.ckt, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64936_aux.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
