/-
`bootstrapWALFromSnapshot(cfg, be)` (`server/etcdserver/bootstrap.go` at the etcd fork's `d60ae0595`), with its body:
a restart's WAL, read at the backend's snapshot, brought up to the backend, its hard state's term handed to the
consistent index. Lean-first; bootstrap restart S2 (2026-12-02, GitHub #34's restart plan), not forcing a new cluster
(`bootstrapRestartContract`'s `cfg.ForceNewCluster' = false`, `InvRestart.lean`). Its vocabulary: the WAL's
(`OpenWalDefs.lean`, `openWALFromSnapshot`'s), the backend's meta reads (`isMetaBackend`, `InvCindex.lean`) and the
consistent index's (`isCI`, `ciRaftTerm`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.openWALFromSnapshot
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedWAL__catchUpWithBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetRaftTerm

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
  go_etcd_io.etcd.server.v3.etcdserver.cindex

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`bootstrapWALFromSnapshot(cfg, be)` on a restart's files, not forcing a new cluster**: `openWALFromSnapshot`'s
premises on the configuration and the WAL area `a`, for the backend record `bp` (read at any fraction) whose
snapshot is `so` (`snapOptCC`, at its wire content: bootstrap restart S5, 2026-12-03; until then `snapOpt`), whose backend `bb.be'` reads the meta keys of the view `View` with the reader's token
`RT` (`isMetaBackend`) and whose consistent indexer is the `*consistentIndex` `ci` (`isCI`, its raft term `rt`),
when every state of the view has a consistent index at most the files' commit (`σ.hs.Commit'`: the restart
contract's `i ≤ σ.commit`) and the pair predicate `P` survives raising the raft term to the files' term: it returns
a fresh `*bootstrappedWAL` `bw` and `nil`. `bw` holds the logger, the WAL `w` open as `openWALFromSnapshot` leaves it
(`walReopened`), its read's hard state `hp` and entries `esl` (`σr`, `walSrvP`'s objects), the backend's snapshot
pointer and the fresh metadata `mp` (member `id` of cluster `cid`), and `haveWAL` set; the read's hard state is the
files' (`hsOpt hp σ.hs`) and its entries, unwrapped, the files' (`σr.ents.map walEntUnwrap = σ.ents`); the consistent
index's raft term is raised to the files' term.

Why it is true of Go: `openWALFromSnapshot.spec`; `catchUpWithBackend` returns `nil` without a write
(`bootstrappedWAL.catchUpWithBackend.spec`, at `σr.hs = σ.hs`: `walReopenRead_eq`); `ForceNewCluster` false, so
the `restarting local member` log line (`types.ID.String` of the metadata's ids, `bwal.st.GetCommit()`); then
`be.ci.SetRaftTerm(bwal.st.GetTerm())` (`consistentIndex.SetRaftTerm.spec`). -/
abbrev bootstrapWALFromSnapshot.spec : Prop :=
  ∀ [inj : go.BasicIntoValInj] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bp : Loc) (bdq : DFrac)
    (bb : bootstrappedBackend) (sdq : DFrac) (so : Option SnapC) (a : WalA GF) (id cid : w64)
    (σ : StorContents) (Hs : WalHist) (qp : Qp) (E : CoPset) (View : MetaCI → IProp GF) (RT BL : IProp GF)
    (ci : Loc) (γ : CINames) (P : w64 → w64 → w64 → IProp GF) (rt : w64) (R : IProp GF),
  cfg.ForceNewCluster' = false → cfg.UnsafeNoFsync' = false → a.dir = cfg.DedicatedWALDir' → a.dir ≠ [] →
  WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  bb.ci' = interface.mkOk (go.GoType.PointerType consistentIndex.ty) #ci →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
      bp ↦{bdq} bb ∗ snapOptCC bb.snapshot' sdq so ∗ walFilesSnapT a id cid σ Hs (snapPairOf (so.map SnapC.model)) ∗
      walAreaHeld a qp ∗ isMetaBackend bb.be' E View RT BL ∗ RT ∗
      □ (|={⊤,E}=> ∃ m : MetaCI, View m ∗ ⌜uint.nat m.1 ≤ uint.nat σ.hs.Commit'⌝ ∗ (View m ={E,⊤}=∗ True)) ∗
      isCI ci γ P ∗ ciRaftTerm γ rt ∗
      -- (keepfix (c) step 2, 2026-12-10, coordinator-E #84 7582484398) `SetRaftTerm`'s one-shot update, frame `R`,
      -- with the meta reader's resource `RT` lent (back after the catch-up's reads)
      (∀ k : w64, ∀ t : w64, RT -∗ (⌜k = W64 0⌝ ∨ □ P k t rt) -∗
        |={⊤}=> ((⌜k = W64 0⌝ ∨ □ P k t (rtMax rt σ.hs.Term')) ∗ RT ∗ R)) }}
    (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bp))
  {{ (bw w hp : Loc) (esl : GoSlice) (mp : Loc), RET (PairV #bw #(GoInterface.nil));
      bw ↦ bootstrappedWAL.mk cfg.Logger' true w hp esl bb.snapshot' mp ∗ bp ↦{bdq} bb ∗
      snapOptCC bb.snapshot' sdq so ∗ RT ∗ ciRaftTerm γ (rtMax rt σ.hs.Term') ∗ R ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr)) ∗
      mp ↦ snapshotMetadata.mk id cid ∗ hsOpt hp σ.hs ∗
      ∃ (σr : StorContents) (esL : List Loc), walSrvP.hsIn hp σr.hs ∗ esl ↦*□ esL ∗
        WalFs.walEntsIn walSrvP esL σr.ents ∗ walReopened a inj id cid w σ Hs (snapPairOf (so.map SnapC.model)) σr ∗
        ⌜σr.hs = σ.hs ∧ σr.ents.map walEntUnwrap = σ.ents⌝ }}

end spec

end EtcdGrove
end Perennial
