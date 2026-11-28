/-
`put(s, i)` (`examples/etcd/restartN/restartN.go`; restart3 C2, 2026-11-15, restart1's `put`): `s.Put` of
`key(i) ↦ value(i)` through the server's own API, in a context with the request timeout, cancelled
after the call. Lean-first (no Rocq counterpart).

**The triple:** at a started member's request view (`isServerReq`, auth off) and the revocation's
built part (`srvRevokeBuilt`, from which the call borrows its `leadTimeMu` slot and `E.RD` at level 2
of the thread token, and gives them back; pr-nocrash/etcd-22774: with the server's logger field,
`srvLoggerOk`, and a reader slot of `s.lgMu` borrowed from the revocation's `raftPool` at level 1, for
`Put`'s `s.Logger()`), under `restart3`'s KV invariant (`r3Inv`), with the
driver's half of the put counter at `i < NPuts`: the thread token back, and `nil` with the counter's
half at `i + 1` (the put fired: the range holds the first `i + 1` pairs), or an error.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.restart.KV
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.restartN.Defs
public import Perennial.ProgramLogic.Bounds

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_restartN

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open etcd_restart
open etcd_restart1 (r1PutOp)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.restartN.Assumptions]

/-- See the file header. -/
abbrev put.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γc : GName) (i : Nat)
    [ReceiptBoundLe GF (2 ^ 48)],
  i < r3NPuts → E.authOn = false → srvLevels (GF := GF) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.restartN ∗
      isServerReq s E ρ ∗ srvRevokeBuilt s E ∗ srvLoggerOk s ∗ threadTok ∗
      r3Inv ρ.kv γc ∗ monoNatAuthOwn γc (1 : Qp).half i }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.restartN.put))
      (Val #s)) (Val #(W64 (i : Int))))
  {{ (err : GoInterface), RET #err; threadTok ∗
      ((⌜err = GoInterface.nil⌝ ∗ monoNatAuthOwn γc (1 : Qp).half (i + 1)) ∨
        ⌜err ≠ GoInterface.nil⌝) }}

end spec

end etcd_restartN
end EtcdGrove
end Perennial
