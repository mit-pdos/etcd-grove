/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4's WAL restart; branch `robust-m4-wal/2026-12-09`, not for landing).** The WAL's restart
operations over the restart's store (`WalRestart.lean`), from B4-R's lent forms (`RestartWalOpenLent`,
`RestartWalDropLent`) through the store's lens (`walStoreR_lent`):

- `wal.Open.wp_storeR`, `wal.WAL.ReadAll.wp_storeR`, `wal.Repair.wp_storeR`: no abstract change; code's witness
  `walRW … o` (the caller's half of the abstract state, plain) comes back at `o`.
- `wal.WAL.RecordSnapshotDrop.wp_storeR`: the witness comes back at `o.drop` (the abstract state `walAbsDrop o.Hs o.w`).
  The caller's half is a plain witness: the step is determined by the pinned history (no client choice), so no
  `osAUncX` is needed (R1 concerns a half held in the caller's own invariant; the restart's code holds it).
- `walStoreR_handle`: the closed→open step (`bootstrap.walHandleStepK.law`), the store becoming
  `walStore walStoreN γw (walRep h) tok`; the synced mark at `|Hs|` is the closed arm's (walarm step 1).

Defs tier: the callee specs and the law are hypotheses.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestart

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc WalFs go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver

section ops
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- The facts the closed rows read at the phase `o`. -/
def walClosedP (o : WalRPh) (d : WalDur) : Prop :=
  ∃ σ : StorContents, walFilesFactsC o.ic.1 o.ic.2 σ (if o.dr then walRestartHist o.Hs else o.Hs) d

end ops

end Robust
end EtcdGrove
end Perennial
