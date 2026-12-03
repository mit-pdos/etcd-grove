/-
`os.Getenv(key)` (this repository's `os`, project `bboltfs`; env80, 2026-12-02, as Perennial's
`Spec/os/Getenv.lean`): translated with its body (`testlog.Getenv(key)`; `v, _ := syscall.Getenv(key)`;
`return v`), it returns the value of `key` in the environment the process was launched with (`goEnv key`,
the machine's `state.env key`, Perennial's `Lang.lean`); `internal/testlog`'s logger is nil (its
`isPkgInit`), so it reports the key to no test logger. Proved in `Proof/os/Getenv.lean`, over
`syscall.Getenv`'s Go model and Perennial's `internal/testlog`.

Until 2026-12-02 an axiom with no value (`ETCD_VERIFY`'s offness under the premise `EtcdVerifyOff` over
the opaque `etcdVerifyEnv`), beside a second axiom `os.Getenv.specEnv` (`osEnvIs`): the process
environment (#80) retired both. Lean-first.
-/
module

public import Code.os
public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory
public import Perennial.Proof.internal.testlog.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev os.Getenv.spec : Prop :=
  ∀ (key : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.internal.testlog }}
    (App (Val (@! os.Getenv)) (Val #key))
  {{ RET #(goEnv (GF := GF) key); True }}

end spec

end EtcdGrove
end Perennial
