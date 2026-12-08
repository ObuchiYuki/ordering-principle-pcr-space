import LOPPCRSpace.Statement

/-!
# Unit tests: clause counts of `LOP n` and `OP n` for `n = 2, 3`

`LOP 3`: 3 linearity, 3 antisymmetry, 6 transitivity, 3 wide clauses.
`LOP 2`: 1 linearity, 1 antisymmetry, no transitivity, 2 wide clauses.
-/

namespace LOPPCRSpace

example : (linClauses 2).card = 1 := by decide
example : (antiClauses 2).card = 1 := by decide
example : (transClauses 2).card = 0 := by decide
example : (wideClauses 2).card = 2 := by decide
example : (LOP 2).card = 4 := by decide
example : (OP 2).card = 3 := by decide

example : (linClauses 3).card = 3 := by decide
example : (antiClauses 3).card = 3 := by decide
example : (transClauses 3).card = 6 := by decide
example : (wideClauses 3).card = 3 := by decide
example : (LOP 3).card = 15 := by decide
example : (OP 3).card = 12 := by decide

example : (wideClause 3 0).card = 2 := by decide

end LOPPCRSpace
