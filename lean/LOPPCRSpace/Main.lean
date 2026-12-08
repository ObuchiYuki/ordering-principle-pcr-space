import LOPPCRSpace.LemmaLBProof

/-!
# Theorem L (paper Section 4.5)

For `n ≥ 2`, every PCR refutation over any field of the linear ordering principle `LOP n`
(and of `OP n`) in distinct-monomial space `s` has `n < 12 s + 2`, i.e. `s > (n − 2)/12`;
the same holds for every semantic (configurational) refutation in term space `s`.
-/

namespace LOPPCRSpace

theorem main_PCR : PCRMainStatement := pcr_main.1

theorem main_PCR_OP : PCRMainStatementOP := pcr_main.2

theorem main_semantic : SemanticMainStatement := semantic_main

end LOPPCRSpace
