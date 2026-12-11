/-
`bwal.catchUpWithBackend(cfg, be)` (`server/etcdserver/bootstrap.go` at the etcd fork's `d60ae0595`), with its body:
a restart's step between `openWALFromSnapshot` and the cluster, which brings the WAL up to a backend whose
consistent index is ahead of the WAL's commit. Lean-first; bootstrap restart S2 (2026-12-02, GitHub #34's restart
plan: "`catchUpWithBackend` (no-write case)"); the write path since M5 bootfix step 3 (2026-12-10, `CatchUpDefs.lean`).
Its vocabulary: the consistent index's meta reads (`isMetaBackend`,
`InvCindex.lean`) and the hard state's (`hsOpt`, `InvPbLog.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CatchUpDefs
public import Proof.go_etcd_io.raft.v3.InvPbLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`bwal.catchUpWithBackend(cfg, be)`** (M5 bootfix step 3, 2026-12-10, coordinator-E #84 7593263548; ledger
2026-12-10, "`catchUpWithBackend.spec` restated"): on the WAL record `w` whose hard state is `hs` (`hsOpt`), a backend
`be` whose `ReadTx()` reads the meta keys of the view `View` (`isMetaBackend`, the raft-term key's reads of which
`ViewR` holds), and the caller's fact `CIf` of every pair `schema.ReadConsistentIndex` can return (`readCIAU`):

1. the index read `ci` is at most `hs`'s commit: `nil`, nothing written, everything back (the frame `Kr` too);
2. `ci` is above it, and the term read is `0` or the raft term saved is missing or at another index
   (`bootstrap.go:786-793`): an error, nothing written, everything back;
3. otherwise the caller's write kit (`catchUpKit`, given from `Kr` at the read values: the whole share of the open WAL
   (names `γ`), and the per-record updates, chained) is used. Case (A), `inLog`: `Save(st, nil)`,
   `Sync`; `nil` with `wal.st` the new hard state `st` (`catchUpHS`), the update's `Qsv st d`, the share back and
   the history written and synced to the new length. Case (B): `buildConfStateFromV3store`, `SaveSnapshot{ci, ciTerm, cs}`, `Save(st, nil)`, `Sync`,
   `Close`, then the reopen at `sn = {ci, ciTerm, cs}` (the caller's `reopenK`); `nil` with the WAL record's five
   fields the reopen's and its post `KB`. The kit consumes the raft-term read's `ViewR (some (ci, rt))`; branch 3 does
   not give it back (ledger 2026-12-10, Round 10, E #84 7595595651).

The refusals format `cfg.BackendPath()`: the caller gives `cfg.DataDir`'s bound when the backend is ahead (ledger
2026-12-10, "the guarded `DataDir` bound", E #84 7594156391). There is no write error: the share is at the area's `a.Sio`, which covers every inode (`a.cov`). Graceful callers
(the backend not ahead) take `CIf m := ⌜m.1 ≤ hs.Commit⌝` (`readCIAU_of_le`) and `Kr := True`, and the kit by
contradiction. -/
abbrev bootstrappedWAL.catchUpWithBackend.spec : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (w : Loc) (bw : bootstrappedWAL) (hs : HardStateM)
    (be : GoInterface) (E : CoPset) (View : MetaCI → IProp GF) (RT BL : IProp GF)
    (ViewR : Option (w64 × w64) → IProp GF) (CIf : MetaCI → IProp GF)
    (a : WalA GF) (inj : go.BasicIntoValInj) (γ : WalFs.WalShN) (sdq : DFrac) (so : Option SnapC) (esL : List Loc)
    (ents : List EntryM) (Kr : IProp GF) (Qsv : HardStateM → WalDur → IProp GF)
    (Qsn : SnapshotMetadataM → WalDur → IProp GF) (Qcl : WalDur → IProp GF)
    (KB : Loc → Loc → GoSlice → Loc → Loc → IProp GF),
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; letI := inj
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      w ↦ bw ∗ hsOpt bw.st' hs ∗ isMetaBackend be E View RT BL ViewR ∗ RT ∗
      □ readCIAU E View (fun m => iprop(□ CIf m)) ∗
      □ (∀ m : MetaCI, □ CIf m -∗ ⌜uint.nat hs.Commit' < uint.nat m.1⌝ -∗ ⌜cfg.DataDir'.length < 2 ^ 60⌝) ∗ Kr ∗
      (Kr -∗ ∀ (ci ciTerm rt : w64), □ CIf (ci, ciTerm) -∗ ViewR (some (ci, rt)) -∗
        ⌜uint.nat hs.Commit' < uint.nat ci ∧ ciTerm ≠ W64 0⌝ ={⊤}=∗
        catchUpKit cfg bw hs be a inj γ sdq so esL ents ci ciTerm rt Qsv Qsn Qcl KB) }}
    (App (App (Val (w @!! go.GoType.PointerType bootstrappedWAL.ty @!! go!"catchUpWithBackend")) (Val #cfg))
      (Val #be))
  {{ (err : GoInterface), RET #err; RT ∗
      ((⌜err = GoInterface.nil⌝ ∗ w ↦ bw ∗ hsOpt bw.st' hs ∗ Kr ∗
          ∃ m : MetaCI, □ CIf m ∗ ⌜uint.nat m.1 ≤ uint.nat hs.Commit'⌝) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ w ↦ bw ∗ hsOpt bw.st' hs ∗ Kr ∗
          ∃ m : MetaCI, □ CIf m ∗ ⌜uint.nat hs.Commit' < uint.nat m.1⌝) ∨
       (⌜err = GoInterface.nil⌝ ∗ ∃ (ci ciTerm rt : w64), □ CIf (ci, ciTerm) ∗
          ⌜uint.nat hs.Commit' < uint.nat ci ∧ ciTerm ≠ W64 0⌝ ∗ snapOptCC bw.snapshot' sdq so ∗
          ((⌜catchUpInLog so ents ci ciTerm⌝ ∗ ∃ (hp : Loc) (d : WalDur),
              w ↦ { bw with st' := hp } ∗ hsOpt hp (catchUpHS hs ci ciTerm rt) ∗
              Qsv (catchUpHS hs ci ciTerm rt) d ∗ catchUpShare bw.w' a inj γ ∗
              WalFs.walLenLb bw.w' a.dir γ.inc (d.H.length + 1) ∗ WalFs.walSyncedLb a.dir γ.inc (d.H.length + 1)) ∨
           (⌜¬ catchUpInLog so ents ci ciTerm⌝ ∗ ∃ (w' hp : Loc) (esl : GoSlice) (sp' mp : Loc),
              w ↦ { bw with w' := w', st' := hp, ents' := esl, snapshot' := sp', meta' := mp } ∗
              KB w' hp esl sp' mp)))) }}

end spec

end EtcdGrove
end Perennial
