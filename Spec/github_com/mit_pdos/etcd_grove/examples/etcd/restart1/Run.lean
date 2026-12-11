/-
`Run(lg)` (`examples/etcd/restart1/restart1.go`; restart S7.5, step g, 2026-11-14): the member started
(`startMember`), the `NPuts` in-process `Put`s (`put`), the member stopped (`stop`), started again on its
data directory (`startMember`), and the check (`check`). Lean-first (no Rocq counterpart).

**The triple:** with a zap logger, the member's start bundle (`etcdstart.memberStartRes`: its data
directory fresh, `ETCD_VERIFY` off), the main thread's token and `Run`'s named premises (`premises`:
`bootstrap`'s contract for the first start and its restart contract, N1), at the bounds the server's
specs take: no panic.

**The member's peer address** (lease 7(b) Phase B (A), 2026-12-11): the member's start bundle holds its peer
address free, beside its other addresses (`memberStartRes`'s `some peer`), though the program never listens
there: a single member can forward a lease renewal to itself (`EtcdServer.LeaseRenew` posts to the leader's peer
URL, its own), so its network's facts (`peerAddrsOk`) must cover its own peer URL, and the start reserves the
address for the cluster's raft protocol. No other address or condition is added.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.restart1.KV
public import Perennial.ProgramLogic.Bounds

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_restart1

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.restart1.Assumptions]

/-- See the file header. -/
abbrev Run.spec : Prop :=
  ∀ (lg : Loc) (N : Nat) (id : w64)
    (ctxs : List (List w8)) (boot : List LogEntry)
    [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)] [ReceiptBoundLe GF (N + 1)],
  BootFacts id ctxs boot →
  srvLevels (GF := GF) →
  N + 7 + bootWB ≤ backend.wbInit →
  apply.backendUnderQuota → storage.diskOk →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.restart1 ∗
      zapLoggerOk lg ∗ etcdstart.memberStartRes (GF := GF) name ⟨some peerAddr, none⟩ ∗ threadTok ∗
      premises N id ctxs boot }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.restart1.Run)) (Val #lg))
  {{ (b : Bool), RET #b; True }}

end spec

end etcd_restart1
end EtcdGrove
end Perennial
