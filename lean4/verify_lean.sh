#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

if [[ -n "${ELAN_HOME:-}" ]]; then
  export PATH="$ELAN_HOME/bin:$PATH"
elif ! command -v lake >/dev/null 2>&1; then
  export ELAN_HOME="${ELAN_HOME:-$HOME/.elan}"
  export PATH="$ELAN_HOME/bin:$PATH"
fi
command -v lake >/dev/null || { echo 'Lake was not found.' >&2; exit 1; }

work=$(mktemp -d ./.verify_lean.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
files=(SantaClausGap2.lean)
find SantaClausGap2 -type f -name '*.lean' -print0 > "$work/files"
while IFS= read -r -d '' file; do files+=("$file"); done < "$work/files"

forbidden='sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|ofReduceBool|trustCompiler|opaque|partial|set_option'
if grep -nHE "$forbidden" "${files[@]}"; then
  echo 'Forbidden Lean construct found.' >&2
  exit 1
else
  status=$?
  [[ $status == 1 ]] || exit "$status"
fi
echo 'Forbidden-construct scan passed.'
lake --wfail build

# Track the namespace and section syntax used by this library. Include
# public helper theorems as well as the named mathematical results.
awk '
  FNR == 1 { ns = ""; depth = 0 }
  $1 == "namespace" { stack[depth++] = ns; ns = ns $2 "." }
  $1 == "section"   { stack[depth++] = ns }
  $1 == "end"       { ns = stack[--depth] }
  $1 == "theorem"   { print ns $2 }
  $1 == "@[simp]" && $2 == "theorem" { print ns $3 }
' "${files[@]}" | LC_ALL=C sort > "$work/names"

# An accidentally deleted entry point must also fail verification.
for name in matching_complex_quota_bound{,_weighted} \
    santa_claus_{single_band,two_value,no_fat,half_integral,two_config,disjoint_multi_band}_gap_two \
    santa_claus_{one_third_two_thirds,bounded_spread,adjacent_bands,selector_lemma,gap_two_sharp}; do
  grep -qxF "SantaClausGap2.$name" "$work/names" || { echo "Missing $name" >&2; exit 1; }
done

echo 'import SantaClausGap2.MainTheorem' > "$work/Check.lean"
while IFS= read -r name; do
  printf '#print axioms %s\n' "$name" >> "$work/Check.lean"
  printf "'%s' depends on axioms: [propext, Classical.choice, Quot.sound]\n" "$name" >> "$work/expected"
done < "$work/names"
lake env lean "$work/Check.lean" | tee "$work/actual"
diff -u "$work/expected" "$work/actual"

lake env leanchecker --fresh SantaClausGap2.MainTheorem
echo 'Fresh kernel replay passed.'
