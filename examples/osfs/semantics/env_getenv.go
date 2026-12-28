//go:build linux

package semantics

import (
	"os"
	"syscall"
)

// The process environment: what Getenv returns (measured).
//
// Decision: the environment is part of the machine's state, the one the
// kernel handed the program at launch (envp), and no step changes it. For a
// non-empty key k that contains no '=', the value is the text after the first
// '=' of the first entry that contains '=' and whose text before its first
// '=' is k; "" when there is none. For any other key (the empty key, a key
// containing '='), "". In particular: the first of duplicate keys wins; an
// entry without '=' is ignored; a value may contain '='; unset and set to ""
// are not told apart (os.Getenv does not tell them apart either; Go's
// syscall.Getenv's found is chosen by the model for ""). Go's setters
// (os.Setenv, Unsetenv, Clearenv, syscall's) have no translation or model: a
// program that reaches one is stuck.
//
// Lean: OsState.env (GooseLang/Ext/Fs/Impl.lean), defined since 2026-12-24 by
// the rule above from OsState.environ, the list of envp's entries, which
// os.Environ reads too (env_environ.go); the operation Getenv (IsFsStep "Getenv": returns st.env k,
// nothing changes); the trusted model of syscall's primitive stub envGet
// (TrustedCode/syscall.lean: ExternalOp Fs.fsExt.name "Getenv"), under
// syscall.Getenv's Go model (models/syscall/model.go) and os.Getenv's real
// body (translated). FsInit puts no condition on environ: the semantics allows
// any finite list, including ones execve cannot pass, so a theorem over every
// environ covers every real one (GODEBUG apart: the runtime's settings are read without
// Getenv; e.g. crypto/fips140's has its own opaque value and premise,
// crypto.fips140.godebugFips140, while net/url's two are read from env by
// internal/godebug's Go model, models/internal/godebug); a statement names a condition on a key as a premise
// on the machine's initial state, (extLocal Fs.fsExt σ.world).env K.
//
// Allowed: any value for any key at launch. Excluded: a read returning
// another value than the launch environment's, or two reads of one key
// returning different values (no step changes env).
//
// Why: measured on the stock-ext4 configuration (2026-12-04: Linux 7.0.0-1018-gcp, check.sh passed, Go
// 1.27.3, run-models-on-stock-ext4.sh -run TestGetenv: PASS), env_getenv_test.go
// (TestGetenv, TestGetenvRandom):
// the test re-executes itself with crafted envps through syscall.ForkExec
// (which passes them as given: os/exec would deduplicate), reads each key
// twice with os.Getenv and syscall.Getenv, and compares with the value above
// computed from /proc/self/environ (the kernel's copy of what execve was
// given, so the check does not rely on Go's own reading of it): duplicates,
// "K=", values and keys containing '=', entries without '=', empty entries,
// the empty key, unset keys; then 100 random environments. The same evidence
// as Perennial's goose/model/runtime/env_test.go, where the environment was
// core GooseLang's state.env until #80 (2026-12-04).
//
// Client: etcd's ETCD_VERIFY (client/pkg/v3/verify), gRPC's
// GRPC_BINARY_LOG_FILTER (internal/binarylog's init), net/http's proxy
// variables (etcd-dist's noProxyEnv).
func GetenvFirstWins() (string, string) {
	// launched with envp = ["K=first", "K=second", "E="]
	v := os.Getenv("K") // "first": the first of duplicate keys
	e, found := syscall.Getenv("E")
	_ = found   // true in Go ("E=" is an entry); the model chooses it for ""
	return v, e // e == "": set to empty reads as unset would
}
