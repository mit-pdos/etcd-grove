// Package envagree is the minimal program that needs os.Environ and os.Getenv to
// read one environment (GooseLang/Ext/Fs/Impl.lean's OsState.environ,
// examples/osfs/semantics/env_environ.go): if no entry of os.Environ starts with
// "ETCD_", then os.Getenv("ETCD_NAME") is "". It is the shape of etcd's
// pkg/v3/flags.SetFlagsFromEnv, which reads os.Getenv for each flag and then
// checks os.Environ for ETCD_ names no flag has (verifyEnv), and of
// etcdmain's start-up, whose configuration is the command line's alone when no
// ETCD_ variable is set. Proved panic-free in
// Proof/github_com/mit_pdos/etcd_grove/examples/osfs/envagree/Check.lean.
package envagree

import (
	"os"
	"strings"
)

// Check panics if os.Getenv finds a variable that os.Environ does not list.
func Check() {
	for _, e := range os.Environ() {
		if strings.HasPrefix(e, "ETCD_") {
			return
		}
	}
	if os.Getenv("ETCD_NAME") != "" {
		panic("os.Getenv found a variable that os.Environ does not list")
	}
}
