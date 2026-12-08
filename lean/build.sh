#!/bin/bash
# Local build against a prebuilt Mathlib (same rev and toolchain as lakefile.toml),
# without lake. CI uses `lake exe cache get && lake build` instead.
#   MATHLIB_PROJECT=<dir of a Lake project with Mathlib d13f23b7 built> ./build.sh
set -eo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
export PATH=$HOME/.elan/bin:$PATH
BASE=${MATHLIB_PROJECT:?set MATHLIB_PROJECT}
mkdir -p "$HERE/.build/LOPPCRSpace"
if [ ! -s "$HERE/.build/LEAN_PATH.base" ]; then
  (cd "$BASE" && lake env printenv LEAN_PATH 2>/dev/null) > "$HERE/.build/LEAN_PATH.base"
fi
export LEAN_PATH="$(cat "$HERE/.build/LEAN_PATH.base"):$HERE/.build"
MODS="Rado Statement Reduction Graphic Orders LemmaLB OrderO2 Items LemmaLBProof Main MainTerm \
LemmaLB8 LemmaLB4 Tests StatementTests RefutationTests SatTests"
for m in $MODS; do
  echo "== LOPPCRSpace.$m"
  (cd "$HERE" && nice -n 10 lean --root="$HERE" -o "$HERE/.build/LOPPCRSpace/$m.olean" "LOPPCRSpace/$m.lean")
done
echo "== LOPPCRSpace"
(cd "$HERE" && nice -n 10 lean --root="$HERE" -o "$HERE/.build/LOPPCRSpace.olean" LOPPCRSpace.lean)
echo "== Challenge"
(cd "$HERE" && nice -n 10 lean --root="$HERE" -o "$HERE/.build/Challenge.olean" Challenge.lean)
echo "== LOPPCRSpace.Axioms"
(cd "$HERE" && nice -n 10 lean --root="$HERE" LOPPCRSpace/Axioms.lean) | tee "$HERE/axioms.txt"
echo "BUILD OK"
