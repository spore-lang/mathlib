#!/bin/sh
set -eu
cd "$(dirname "$0")/src"
compiler=${SPORE:-spore}

"$compiler" --version
"$compiler" format --check ./*.sp
"$compiler" check --deny-warnings ./*.sp
if [ "${1:-}" = "--check" ]; then
    exit 0
fi

for file in ./*.sp; do
    echo "[$file]"
    "$compiler" test "$file"
done

for chapter in network blocks words triangle cuts linear basis; do
    echo "[$chapter]"
    native=$("$compiler" run "$chapter.sp")
    reference=$("$compiler" run --interpret "$chapter.sp")
    if [ "$native" != "$reference" ]; then
        printf 'native: %s\ninterpreter: %s\n' "$native" "$reference" >&2
        exit 1
    fi
    printf '%s\n' "$native"
done
