//go:build linux

package semantics

import "os"

// A restart keeps the environment (environment assumption).
//
// Decision: every start of the program after the first is launched with the
// environment of the first: whatever restarts the program relaunches it with
// its launch environment (etcd-grove's robustness harness passes the same
// cmd.Env to every start, examples/lib/robust/run.go). A supervisor that gives
// each start variables of its own is outside the assumption, even with a fixed
// unit: systemd sets INVOCATION_ID to a new value at every start. A crash keeps the list of its entries, so what
// Getenv and Environ read.
//
// Lean: MachineCrash's last conjunct `st'.environ = st.environ`
// (GooseLang/Ext/Fs/Impl.lean, header "Restarts"); in the ghost state,
// osLocalCrashStart's `hL'.environ = hL.environ` (CrashTok.lean), so a restarted
// generation reads the values its statement's premise names of the initial
// state.
//
// Excluded (under the assumption): generation 2 below reading ETCD_VERIFY as
// "all" when generation 1 was launched with it unset.
//
// Why: assumed, about the deployment, as the other restart assumptions
// (env_restarts.go): the kernel gives a new process the envp its parent passes
// to execve, which the model cannot see; a premise on the initial state alone
// would say nothing of the second start otherwise.
func RestartSameEnv() string {
	// generation 1, launched with ETCD_VERIFY unset
	// ... crash; the supervisor relaunches the program with the same environment ...
	// generation 2
	return os.Getenv("ETCD_VERIFY") // "", as in generation 1
}
