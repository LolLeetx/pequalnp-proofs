import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75294_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 6]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [18, 14]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [17, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_75294_aux

theorem PEqualNP.Outside.L_meta_75294 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275369 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75294_aux.ckt, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_75294_aux.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
