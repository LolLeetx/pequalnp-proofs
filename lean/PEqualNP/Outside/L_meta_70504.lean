import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70504_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [17, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [22, 21]⟩], 23⟩

end PEqualNP.Outside.L_meta_70504_aux

theorem PEqualNP.Outside.L_meta_70504 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133345 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70504_aux.ckt, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_70504_aux.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
