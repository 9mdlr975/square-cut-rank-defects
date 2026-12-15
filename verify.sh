#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

scratch=$(mktemp -d "${TMPDIR:-/tmp}/square-lean.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT

files=(SquareCutRank.lean)
while IFS= read -r -d '' file; do
  files+=("$file")
done < <(find SquareCutRank -type f -name '*.lean' -print0)

echo 'Checking the proof sources'
forbidden='sorry|admit|axiom|native_decide|unsafe|opaque|implemented_by|set_option[[:space:]]+maxHeartbeats'
if LC_ALL=C grep -nE "(^|[^[:alnum:]_])($forbidden)([^[:alnum:]_]|$)" "${files[@]}"; then
  echo 'Found a forbidden proof construct.' >&2
  exit 1
else
  status=$?
  if [[ $status != 1 ]]; then exit "$status"; fi
fi

# Every theorem or lemma in these namespace blocks needs a matching audit command.
awk '
  $1 == "namespace" { path[depth+1] = path[depth] $2 "."; depth++ }
  $1 == "end" && depth { depth-- }
  $1 == "theorem" || $1 == "lemma" { print path[depth] $2 }
' "${files[@]}" | LC_ALL=C sort > "$scratch/declared"
awk '$1 == "#print" && $2 == "axioms" { print $3 }' VerifyAxioms.lean |
  LC_ALL=C sort > "$scratch/requested"
test -s "$scratch/declared"
diff -u "$scratch/declared" "$scratch/requested"

lake build SquareCutRank
lake env lean VerifyAxioms.lean | tee "$scratch/results"

# Reject missing, duplicate, unexpected or malformed answers, including extra axioms.
awk '
  NR == FNR { expected[$1] = 1; next }
  function fail(msg) { print msg > "/dev/stderr"; failed = 1; exit 1 }
  NF {
    q = sprintf("%c", 39)
    name = substr($1, 2, length($1)-2)
    if ($1 != q name q || !(name in expected)) fail("Unexpected output " $0)
    delete expected[name]
    count++
    answer = substr($0, length($1)+2)
    if (answer == "does not depend on any axioms") next
    # Lean can wrap a long list after a comma.
    while (answer ~ /,$/) {
      if ((getline line) <= 0 || line !~ /^[[:space:]]+/) fail("Incomplete output for " name)
      sub(/^[[:space:]]+/, "", line)
      answer = answer " " line
    }
    if (answer !~ /^depends on axioms: \[[^]]+\]$/) fail("Malformed answer for " name)
    sub(/^depends on axioms: \[/, "", answer)
    sub(/\]$/, "", answer)
    n = split(answer, deps, /, */)
    for (i=1; i<=n; i++)
      if (deps[i] != "propext" && deps[i] != "Classical.choice" && deps[i] != "Quot.sound")
        fail("Unexpected dependency " deps[i] " in " name)
  }
  END {
    if (failed) exit 1
    for (name in expected) fail("Missing output for " name)
    if (!count) fail("Empty axiom audit")
    print "Verified " count " declarations using only standard Lean axioms."
  }
' "$scratch/requested" "$scratch/results"
