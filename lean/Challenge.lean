import LOPPCRSpace.Statement

/-!
# Challenge: the main theorems with `sorry`

Imports `LOPPCRSpace/Statement.lean` only and is imported by nothing. The development proves
each theorem below under the same name, with the same statement (`comparator.json`).
-/

namespace LOPPCRSpace

universe u

-- Corollary L++ (constant 4): `n < 4 s + 2`, i.e. `s > (n − 2)/4`.
theorem main_semantic4 : SemanticMainStatement4 := sorry
theorem main_semantic4_OP : SemanticMainStatement4OP := sorry
theorem main_PCR_term4 : PCRTermSpaceMainStatement4.{u} := sorry
theorem main_PCR_term4_OP : PCRTermSpaceMainStatement4OP.{u} := sorry

-- Corollary L+ (constant 8)
theorem main_semantic8 : SemanticMainStatement8 := sorry
theorem main_semantic8_OP : SemanticMainStatement8OP := sorry
theorem main_PCR_term8 : PCRTermSpaceMainStatement8.{u} := sorry
theorem main_PCR_term8_OP : PCRTermSpaceMainStatement8OP.{u} := sorry

-- Theorem L (constant 12)
theorem main_semantic : SemanticMainStatement := sorry
theorem main_semantic_OP : SemanticMainStatementOP := sorry
theorem main_PCR_term : PCRTermSpaceMainStatement.{u} := sorry
theorem main_PCR_term_OP : PCRTermSpaceMainStatementOP.{u} := sorry
theorem main_PCR : PCRMainStatement := sorry
theorem main_PCR_OP : PCRMainStatementOP := sorry
theorem main_PCR_univ : PCRMainStatementUniv.{u} := sorry
theorem main_PCR_OP_univ : PCRMainStatementOPUniv.{u} := sorry

end LOPPCRSpace
