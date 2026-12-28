//go:build linux

package semantics

import (
	"os"
	"strings"
)

// The process environment: what Environ returns, and that it is Getenv's
// (measured).
//
// Decision: the environment the machine's state holds is the list the
// program starts with, entry by entry: what Go's runtime_envs() returns, the
// launch environment envp (for a setuid or setgid program the Go runtime first
// sets GOTRACEBACK=none in it, runtime/security_unix.go); Getenv's values are a
// function of it (env_getenv.go), and one more operation reads its i'th entry.
// os.Environ is Go's own code over that list (copyenv and Environ,
// syscall/env_unix.go): the entries in order, in a fresh slice, but
//   - the empty entries, and
//   - an entry whose key, the text before its first '=', is an earlier entry's:
//     the first of duplicate keys wins, as in Getenv. The empty key counts
//     ("=a", "=b": "=a" is listed, "=b" is not, although Getenv("") finds
//     neither).
//
// An entry without '=' has no key: it is listed, twice if it is there twice,
// and Getenv ignores it. So a variable Getenv finds is listed, with that value,
// and a listed entry with a non-empty key holds the value Getenv finds.
//
// Lean: OsState.environ (GooseLang/Ext/Fs/Impl.lean), the list, and
// OsState.env, defined from it (envOf); the operation EnvAt (EnvAtStep: the
// i'th entry and whether there is one, nothing changes); the trusted model of
// syscall's primitive stub envAt (TrustedCode/syscall.lean: ExternalOp
// Fs.fsExt.name "EnvAt"), under syscall.Environ's Go model
// (models/syscall/model.go: Go's body over a copy read through envAt) and
// os.Environ's real body (translated). The rule above is proved, not trusted:
// envList, envOf_mem_envList, eq_of_mem_envList (Proof/syscall/EnvList.lean).
// FsInit puts no condition on environ: every finite list of strings, including
// ones execve cannot pass (an entry with a NUL byte, more than ARG_MAX bytes).
//
// Allowed: any list at launch. Excluded: Environ and Getenv disagreeing, as
// they could until 2026-12-24, when Getenv read a function of its own and
// Environ had no model (Perennial's syscall reads an arbitrary list,
// runtime_envs): the panic below.
//
// Why: measured on the stock-ext4 configuration (2026-12-24: Linux
// 7.0.0-1021-gcp, check.sh passed, Go 1.27.3, run-models-on-stock-ext4.sh -run
// "TestGetenv|TestEnviron": PASS),
// env_environ_test.go (TestEnviron, TestEnvironRandom): the test re-executes
// itself with crafted envps through syscall.ForkExec (os/exec would
// deduplicate them), calls os.Environ and syscall.Environ twice each, writing
// to the slice in between, and compares with the rule above computed from
// /proc/self/environ (the kernel's copy of what execve was given):
// duplicates, entries without '=' (one twice), "=x" twice, empty entries, no
// entries at all; every listed key against os.Getenv; then 100 random
// environments. The Go source is the other evidence: the model is its text.
//
// Client: etcd's pkg/v3/flags.SetFlagsFromEnv, which sets a flag from
// os.Getenv and then warns of os.Environ's ETCD_ names no flag has
// (verifyEnv); examples/osfs/envagree is the minimal program.
func EnvironListsGetenv() {
	// launched with envp = ["K=first", "K=second", "L", "=x"]:
	// os.Environ() is ["K=first", "L", "=x"]
	for _, e := range os.Environ() {
		if strings.HasPrefix(e, "K=") {
			return
		}
	}
	if os.Getenv("K") != "" {
		panic("os.Getenv found a variable that os.Environ does not list") // excluded
	}
}
