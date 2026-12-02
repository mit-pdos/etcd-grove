/-
**`(*wal.WAL).ReadAll` with `errors.Is` terminating on its error** (bootstrap restart S2, 2026-11-30): the proved
`WAL.ReadAll.spec` (`WAL__ReadAll.lean`) with one conjunct more on its error arm, `errIsTerm err`
(`Spec/fmt/ErrorfErrsNot.lean`: `errors.Is(err, t)` returns for every pointer target `t`). Lean-first.

**PROPOSED, not proved: a hypothesis** of `openWALFromSnapshot`'s proof (no axiom; the server's `Link.lean` is
unchanged). `openWALFromSnapshot` (`bootstrap.go:840-845`) tests a failed read with `errors.Is(err,
io.ErrUnexpectedEOF)`, which calls `err`'s `Is` and `Unwrap` methods: no spec of `ReadAll` says anything of
its error, so no proof of that call exists. The WAL's lower layers already give the conjunct for their errors
(`notUeof`'s `errIsTerm`, `DecDefs.lean`, since `wal-vsnap4`: the decoder's I/O errors, `walpb.ErrCRCMismatch`'s
`errTreeTerm`, `io.EOF`/`io.ErrUnexpectedEOF`, `decEnv_term`); `ReadAll`'s other errors are `errors.New` values
(`ErrSnapshotNotFound`, `ErrSnapshotMismatch`, `ErrDecoderNotFound`, ...) and `fmt.Errorf` wraps of them. True of
Go: each is a chain of `*errorString`, `*fmt.wrapError`, `*PathError` and `syscall.Errno` values, whose `Is` and
`Unwrap` methods return. To be proved by strengthening `WAL.ReadAll.spec`'s error arm in its proof (the WAL's).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__ReadAll
public import Spec.fmt.ErrorfErrsNot

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs WalEnc WalFs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- See the file header: `WAL.ReadAll.spec` with `errIsTerm err` on the error arm. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.WAL.ReadAll.specTerm (P : WalPbIn GF) (Mr : WalMarshal) :
    Prop :=
  ∀ (R : Roots) (jr : Ino) (r dir nm : GoString) (w : Loc) (s : w64 × w64) (qp qc : Qp)
    (Q : WalDur → IProp GF) (i : Nat),
  InArea r dir nm → cleanAbsPath r →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
      WalFs.walAreaOk walCodec Mr R jr r ∗ osPathS R r (DFrac.own qp) jr ∗ osCallPerm (callKey R r) qc ∗
      walOpeningF w dir s i ∗
      AU <{ ∃∃ d : WalDur, WalFs.walDiskAtI dir i d ∗
          ⌜some s = walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut) ∧
            walOpenPos (d.H.map WalOpG.toM) s.1 ≤ d.unl ∧ walCommitMono (d.H.map WalOpG.toM)⌝ }> @ walAuMask, ∅
        <{ WalFs.walDiskAtI dir i d, COMM Q d }> }}
    (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"ReadAll"))
      (Val #()))
  {{ (mdp : GoSlice) (hp : Loc) (sl : GoSlice) (err : GoInterface),
      RET (PairV (PairV (PairV #mdp #hp) #sl) #err);
      osPathS R r (DFrac.own qp) jr ∗ osCallPerm (callKey R r) qc ∗ ∃ d : WalDur, Q d ∗
      ((⌜err ≠ GoInterface.nil⌝ ∗ walReadFailedF Mr w dir ∗ errIsTerm err) ∨
       (⌜err = GoInterface.nil⌝ ∗ ∃ (σ : StorContents) (esL : List Loc),
        ⌜walReadAllOk (d.H.map WalOpG.toM) d.cut s σ⌝ ∗ P.hsIn hp σ.hs ∗ sl ↦*□ esL ∗
        walEntsIn P esL σ.ents ∗ mdp ↦*□ d.metadata ∗
        walOpenWFD P Mr w dir i (walPendDrop (d.H.map WalOpG.toM)) ∗
        WalFs.walNamed dir i ∗ WalFs.walSyncedLb dir i d.H.length ∗ WalFs.walLenLb w dir i d.H.length ∗
        WalFs.walPurgeW w dir)) }}

end spec

end EtcdGrove
end Perennial
