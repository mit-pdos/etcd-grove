/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4's WAL restart; branch `robust-m4-wal/2026-12-09`, not for landing).**
`openWALFromSnapshot` over the restart's store: `openWALFromSnapshot.wp_filesLentG` (`WalRestartBoot.lean`) at the
store's lens (`walStoreR_lentQ`, at the witness `walRWQ`: S0 reshape R3; `walClosedRows_unlF`, `walClosedRows_drop`) and the closed→open step
(`walStoreR_handle`; the synced mark at `|o.Hs|` is the closed arm's, walarm step 1). Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartBoot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartOps

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section lent
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable [walpb_sem : go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]
variable [raftpb_sem : go_etcd_io.raft.v3.raftpb.Assumptions]
include walpb_sem raftpb_sem

/-- **What `openWALFromSnapshot` leaves of the store** (beyond the plain post): the handle `h` chosen, the store at
`walRep h` (its born arm lent, decision (c)) and the caller's half at the dropped abstract state, the reopened WAL's
history `walHistH` (returned to the caller, which hands it to raft: `newRaftNode`'s durability invariant), and
`wal.restartOkL` at `h`. -/
def walOpenPost (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (X : WalAbs → IProp GF)
    (γw γhw : GName) (tok : IProp GF) (o : WalRPh) (md : WalMeta) (w : Loc) : IProp GF :=
  iprop(∃ (h : WalH GF) (σ : StorContents), walHdlS γhw h ∗
    ⌜h.toWalA = a ∧ h.γ.inc = o.iw ∧ h.md = md ∧ md = walMetaEnc o.ic.1 o.ic.2 ∧ walRead o.Hs = some σ⌝ ∗
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRep h w ∗ X w)) tok ∗
    ghostVar γw (1 : Qp).half o.drop.w ∗
    walHistH h (walRestartHist o.Hs) true ∗ srvWalKeep h ∗ wal.restartOkL cfg o.ic.1 o.ic.2 w h σ o.Hs)

end lent

end Robust
end EtcdGrove
end Perennial
