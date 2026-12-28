#!/usr/bin/env bash
# Run on the build VM. The first argument is the Perennial checkout at
# 6f0616c0b. Its sibling directories supply the pinned Lake dependencies.
set -euo pipefail
src=$(realpath "${1:?path to Perennial at 6f0616c0b}")
test "$(git -C "$src" rev-parse HEAD)" = 6f0616c0bd7d6c995bee5fdd91de7ab8199963fe
review=$(realpath "$(dirname "$0")")
# Build the probe's error and JSON predicates against the pinned sources.
lake build +Proof.errors.ErrStr +Net.Proof.models_lab.jsoncodec.Scan.Lits
project_lean="$PWD/.lake/build/lib/lean"
mkdir -p .lake
out=$(mktemp -d "$PWD/.lake/ProbeTime.XXXXXXXX")
trap 'rm -rf "$out"' EXIT
rsync -a --exclude=/.lake --exclude=/.git "$src/" "$out/"
mkdir -p "$out/.lake/packages"
for pkg in iris Qq batteries; do
  rsync -a --exclude=/.lake "$src/../$pkg" "$out/.lake/packages/"
done
cd "$out"
# The Go overlay needs a toolchain outside the module cache.
cp -a "$(GOTOOLCHAIN=go1.26.11 go env GOROOT)" test-go
export GOROOT="$PWD/test-go" GOTOOLCHAIN=local PATH="$PWD/test-go/bin:$PATH"
go version
sed -i '/^translate = \[/a\  "Time.MarshalJSON", "Time.UnmarshalText", "parseStrictRFC3339", "RFC3339", "Time.appendStrictRFC3339",' Perennial/Code/time.toml
for tool in goose proofgen; do
  go build -o "./$tool-bin" "./goose/cmd/$tool"
done
args=(-configdir Perennial/Code -dir goose -tags purego,math_big_pure_go time)
./goose-bin -out Perennial/Code "${args[@]}"
./proofgen-bin -out Perennial/GeneratedProof "${args[@]}"
lake build +Perennial.Proof.time +Perennial.Proof.errors.Link
cp "$review"/{TimeMethods,TimeContracts}.lean .
lake env lean -o TimeMethods.olean TimeMethods.lean | tee checks.log
# Resolve the translated time module from the private build, and only the
# client predicates from the project. Never replace the shared Perennial pin.
LEAN_PATH="$out:$project_lean" lake env lean TimeContracts.lean | tee -a checks.log
if grep -q sorryAx checks.log; then exit 1; fi
