import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75072_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [19, 17]⟩, ⟨.and, [18, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_75072_aux

theorem PEqualNP.Outside.L_meta_75072 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32943335 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75072_aux.ckt, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_75072_aux.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
