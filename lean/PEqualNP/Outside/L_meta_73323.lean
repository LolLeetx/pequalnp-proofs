import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73323_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [17, 8]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [19, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [16, 18]⟩, ⟨.and, [20, 12]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [24, 23]⟩], 25⟩

end PEqualNP.Outside.L_meta_73323_aux

theorem PEqualNP.Outside.L_meta_73323 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776751 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73323_aux.ckt, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_73323_aux.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
