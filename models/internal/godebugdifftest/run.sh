#!/usr/bin/env bash
# run.sh: internal/godebug's Go model against the real package (diff_test.go), and the built-in defaults of the
# examples' Go modules. Nothing is written outside a temporary directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
export GOTOOLCHAIN=${GOTOOLCHAIN:-$(sed -n 's/^GO_TOOLCHAIN = "\(.*\)"/\1/p' "$root/etc/goose.py")}
unset GODEBUG
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
goroot=$(go env GOROOT)
# the model's modelSetting, its choice point a variable
{
  cat <<'EOF'
package godebug

// what diff_test.go sees of the package (an external test: package testing imports godebug)
var ModelChoose bool

func Update(def, env string)               { update(def, env) }
func ModelSetting(env, name string) string { return modelSetting(env, name) }

// Cached is the setting's cached text, and whether it has a pattern.
func Cached(name string) (string, bool) {
	v := lookup(name).value.Load()
	return v.text, v.bisect != nil
}

EOF
  sed -n '/^func modelSetting(/,/^}/p' "$root/models/internal/godebug/model.go" | sed 's/gomodel\.Choose()/ModelChoose/'
} > "$tmp/model.go"
grep -q 'if ModelChoose {' "$tmp/model.go"
# a GOROOT of links to the toolchain's with the two files added to internal/godebug (go refuses an -overlay of
# files in its module cache, where a downloaded toolchain is)
farm=$tmp/goroot
mkdir -p "$farm/src/internal/godebug"
links() { # FROM TO SKIP: links in TO to every entry of FROM but SKIP
  for e in "$1"/*; do [ "$(basename "$e")" = "$3" ] || ln -s "$e" "$2/"; done
}
links "$goroot" "$farm" src
links "$goroot/src" "$farm/src" internal
links "$goroot/src/internal" "$farm/src/internal" godebug
links "$goroot/src/internal/godebug" "$farm/src/internal/godebug" ""
cp "$tmp/model.go" "$farm/src/internal/godebug/export_model_test.go"
cp "$here/diff_test.go" "$farm/src/internal/godebug/zz_diff_test.go"
run() { # DIR TEST
  (cd "$1" && GOROOT=$farm GOTOOLCHAIN=local PATH="$goroot/bin:$PATH" \
    go test -tags godebugdiff -count=1 -vet=off -run "^$2\$" -v internal/godebug)
}
run "$root/examples" TestModelSetting | grep -v "^\[bisect-match "
for m in "$root/examples" "$root/examples/k8s/dist"; do
  echo "defaults of $m/go.mod:"
  run "$m" TestDefault
done
# the control: a module at go 1.23, before the two settings changed, does set them by default
mkdir "$tmp/old"
printf 'module old\n\ngo 1.23\n' > "$tmp/old/go.mod"
echo "control (go 1.23):"
WANT_DEFAULT=0 run "$tmp/old" TestDefault
# net/url under real launch environments, against the model
mkdir "$tmp/e2e"
printf 'module e2e\n\ngo 1.27\n' > "$tmp/e2e/go.mod"
cp "$here/e2e/main.go" "$tmp/e2e/"
echo "end to end:"
(cd "$tmp/e2e" && go build -o e2e . && ./e2e)
