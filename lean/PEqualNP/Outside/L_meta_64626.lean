import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64626_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [15, 7]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_64626_aux

theorem PEqualNP.Outside.L_meta_64626 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18298977 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64626_aux.ckt, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64626_aux.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
