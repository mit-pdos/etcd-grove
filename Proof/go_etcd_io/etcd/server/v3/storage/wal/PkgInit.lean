/-
The package fact of `server/v3/storage/wal` (the part's translation, with bodies): what the WAL's
specs read of its package variables, read-only for good.

* `crcTable = crc32.MakeTable(crc32.Castagnoli)` (decoder.go, wal.go:69): the Castagnoli table
  (`walCrcTable`, which the encoder's and decoder's specs take);
* `walFsyncSec`, `walWriteSec`, `walWriteBytes` (metrics.go, untranslated `prometheus` constructors):
  metrics whose `Observe`/`Add` return (`wal.metricsInit`, `Metrics.lean`);
* `SegmentSizeBytes` (wal.go, `64 * 1000 * 1000`, a `var` only tests assign): `64000000`;
* the error variables (`wal.errVar`: each holds an `*errors.errorString` with its message cell, from
  which `wal.errVar_ok` derives that its `Error()` returns, `errOk`, and that `errors.Is` on it returns,
  `errIsTerm`, with its tree, `errTreeTerm`): those of
  `errors.New` calls (`errBadWALName`, `ErrMetadataConflict`, `ErrFileNotFound`, `ErrSnapshotMismatch`,
  `ErrSnapshotNotFound`, `ErrSliceOutOfRange`, `ErrDecoderNotFound`) and `ErrCRCMismatch`
  (`walpb.ErrCRCMismatch`'s value, `walpbInit`). (Distinctness of the errors is not stated: no spec
  compares them yet.)
* `openWALFilesFn = openWALFiles` (wal.go:57, a `var` only tests assign): the function
  `openWALFiles` (`ValidSnapshotEntries` calls through it).
* `MaxSaveBatchBytes` (wal.go, `1 << 42`, fix 0009, a `var` only tests assign): `2^42`, and
  `ErrSaveBatchTooLarge` (an `errors.New` error variable, above), `Save`'s refusal of a larger batch.

Proofs read a part through its projection (`wal.walInit_<part>`), not by position. Its `wp_initialize'`: `Init.lean` (`etc/gen-init.py`, `LFS_PKGS` and `LFS_SPECIAL`).
WAL package init, 2026-11-13.
-/
module

public import Proof.errors.ErrReadable
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.DecDefs
public import Spec.errors.ErrTree
public import Proof.errors.NewVarCell
public import Proof.errors.ErrIsTerm
public import Proof.errors.ErrTree
public import Proof.errors.ErrorStringOk
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Metrics
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.DepsPkgInit
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PkgInit
public import Proof.go_etcd_io.etcd.pkg.v3.ioutil.PkgInit

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace EtcdGrove

/-- The error variable `X` holds, read-only, an `errors.New` error: an `*errors.errorString` whose field holds
its message (`errVarCell`). Every variable it is stated of is `errors.New(...)` at the fork's `319645612`
(`etc/goose.py`, project `etcd`): `server/storage/wal/util.go:28` (`errBadWALName`), `wal.go:74-80`
(`ErrMetadataConflict`, `ErrFileNotFound`, `ErrCRCMismatch = walpb.ErrCRCMismatch`, `ErrSnapshotMismatch`,
`ErrSnapshotNotFound`, `ErrSliceOutOfRange`, `ErrDecoderNotFound`), `wal.go:1484` (`ErrSaveBatchTooLarge`),
`wal/walpb/record.go:24` (`walpb.ErrCRCMismatch`). (pinE walerr, 2026-12-16: the dynamic type pinned; until then
`∃ e, X ↦□ e ∗ errOk e ∗ errIsTerm e ∗ errTreeTerm e` of an `e` of no type, now `wal.errVar_ok`, a
lemma.) -/
def wal.errVar (X : GoString) : IProp GF :=
  iprop(∃ msg : GoString, errVarCell X msg)

instance wal.errVar_persistent (X : GoString) : Persistent (wal.errVar (GF := GF) X) := by
  unfold wal.errVar; infer_instance

/-- What the WAL's proofs read of an error variable (`wal.errVar`): its error's `Error()` returns
(`errOk`), and `errors.Is` on it returns for every pointer target (`errIsTerm`, `ValidSnapshotEntries`'
retry test on `ErrFileNotFound` and `ErrCRCMismatch`), with its tree (`errTreeTerm`: a
`fmt.Errorf("%w…")` wrap of it, in `ReadAll` and `dropStart`). -/
theorem wal.errVar_ok [_root_.Perennial.errors.Assumptions] (X : GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.errors ⊢ wal.errVar (GF := GF) X -∗
      ∃ e : GoInterfaceOk, globalAddr X ↦□ GoInterface.ok e ∗ errOk e ∗ errIsTerm (GoInterface.ok e) ∗
        errTreeTerm (GoInterface.ok e) := by
  iintro #Hi #H
  iunfold wal.errVar at H
  icases H with ⟨%msg, H⟩
  iunfold errVarCell at H
  icases H with ⟨%x, #Hx, #Hc⟩
  iexists ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩
  iframe Hx
  isplitl []
  · iapply errorString_errOk x msg
    iapply errStrCell_Error x msg
    iexact Hc
  isplitl []
  · iapply errIsTerm_errorString x
    iexact Hi
  · iapply errTreeTerm_errorString x

/-- A program can read the WAL's error variables (p2-su-err, 2026-12-24). -/
theorem wal.errVar_readable [_root_.Perennial.errors.Assumptions] (X : GoString) (v : GoInterface) :
    wal.errVar (GF := GF) X ∗ globalAddr X ↦□ v ⊢ errReadable v := by
  iintro ⟨#H, #Hv⟩
  iunfold wal.errVar at H
  icases H with ⟨%msg, H⟩
  iunfold errVarCell at H
  icases H with ⟨%x, #Hx, #Hc⟩
  icombine Hv Hx gives %h
  subst h
  iapply errReadable_errorString x
  iapply (fmtErrorOk_of_errOk ⟨_, #x⟩)
  iapply errorString_errOk x msg
  iapply errStrCell_Error x msg
  iexact Hc

/-- `wal`'s fact: the CRC table, the metrics, the segment size and the error variables, read-only. -/
abbrev wal.walInit : IProp GF :=
  iprop(WalFs.walCrcTable ∗ wal.metricsInit ∗
    globalAddr go_etcd_io.etcd.server.v3.storage.wal.SegmentSizeBytes ↦□ (W64 64000000) ∗
    wal.errVar go_etcd_io.etcd.server.v3.storage.wal.errBadWALName ∗
    wal.errVar go_etcd_io.etcd.server.v3.storage.wal.ErrMetadataConflict ∗
    wal.errVar go_etcd_io.etcd.server.v3.storage.wal.ErrFileNotFound ∗
    wal.errVar go_etcd_io.etcd.server.v3.storage.wal.ErrCRCMismatch ∗
    wal.errVar go_etcd_io.etcd.server.v3.storage.wal.ErrSnapshotMismatch ∗
    wal.errVar go_etcd_io.etcd.server.v3.storage.wal.ErrSnapshotNotFound ∗
    wal.errVar go_etcd_io.etcd.server.v3.storage.wal.ErrSliceOutOfRange ∗
    wal.errVar go_etcd_io.etcd.server.v3.storage.wal.ErrDecoderNotFound ∗
    globalAddr go_etcd_io.etcd.server.v3.storage.wal.openWALFilesFn ↦□
      functions go_etcd_io.etcd.server.v3.storage.wal.openWALFiles [] ∗
    globalAddr go_etcd_io.etcd.server.v3.storage.wal.MaxSaveBatchBytes ↦□ (W64 4398046511104) ∗
    wal.errVar go_etcd_io.etcd.server.v3.storage.wal.ErrSaveBatchTooLarge)

/-! The fact's parts, by name (proofs use these, not `walInit`'s positions, so that a new
conjunct breaks none of them). -/

theorem wal.walInit_crcTable : wal.walInit (GF := GF) ⊢ WalFs.walCrcTable := by
  unfold wal.walInit
  iintro ⟨#H, -⟩
  iexact H

theorem wal.walInit_metrics : wal.walInit (GF := GF) ⊢ wal.metricsInit := by
  unfold wal.walInit
  iintro ⟨-, #H, -⟩
  iexact H

theorem wal.walInit_segSize : wal.walInit (GF := GF) ⊢ globalAddr go_etcd_io.etcd.server.v3.storage.wal.SegmentSizeBytes ↦□ (W64 64000000) := by
  unfold wal.walInit
  iintro ⟨-, -, #H, -⟩
  iexact H

theorem wal.walInit_errBadWALName : wal.walInit (GF := GF) ⊢ wal.errVar go_etcd_io.etcd.server.v3.storage.wal.errBadWALName := by
  unfold wal.walInit
  iintro ⟨-, -, -, #H, -⟩
  iexact H

theorem wal.walInit_ErrMetadataConflict : wal.walInit (GF := GF) ⊢ wal.errVar go_etcd_io.etcd.server.v3.storage.wal.ErrMetadataConflict := by
  unfold wal.walInit
  iintro ⟨-, -, -, -, #H, -⟩
  iexact H

theorem wal.walInit_ErrFileNotFound : wal.walInit (GF := GF) ⊢ wal.errVar go_etcd_io.etcd.server.v3.storage.wal.ErrFileNotFound := by
  unfold wal.walInit
  iintro ⟨-, -, -, -, -, #H, -⟩
  iexact H

theorem wal.walInit_ErrCRCMismatch : wal.walInit (GF := GF) ⊢ wal.errVar go_etcd_io.etcd.server.v3.storage.wal.ErrCRCMismatch := by
  unfold wal.walInit
  iintro ⟨-, -, -, -, -, -, #H, -⟩
  iexact H

theorem wal.walInit_ErrSnapshotMismatch : wal.walInit (GF := GF) ⊢ wal.errVar go_etcd_io.etcd.server.v3.storage.wal.ErrSnapshotMismatch := by
  unfold wal.walInit
  iintro ⟨-, -, -, -, -, -, -, #H, -⟩
  iexact H

theorem wal.walInit_ErrSnapshotNotFound : wal.walInit (GF := GF) ⊢ wal.errVar go_etcd_io.etcd.server.v3.storage.wal.ErrSnapshotNotFound := by
  unfold wal.walInit
  iintro ⟨-, -, -, -, -, -, -, -, #H, -⟩
  iexact H

theorem wal.walInit_ErrSliceOutOfRange : wal.walInit (GF := GF) ⊢ wal.errVar go_etcd_io.etcd.server.v3.storage.wal.ErrSliceOutOfRange := by
  unfold wal.walInit
  iintro ⟨-, -, -, -, -, -, -, -, -, #H, -⟩
  iexact H

theorem wal.walInit_ErrDecoderNotFound : wal.walInit (GF := GF) ⊢ wal.errVar go_etcd_io.etcd.server.v3.storage.wal.ErrDecoderNotFound := by
  unfold wal.walInit
  iintro ⟨-, -, -, -, -, -, -, -, -, -, #H, -⟩
  iexact H

theorem wal.walInit_openWALFilesFn : wal.walInit (GF := GF) ⊢ globalAddr go_etcd_io.etcd.server.v3.storage.wal.openWALFilesFn ↦□
      functions go_etcd_io.etcd.server.v3.storage.wal.openWALFiles [] := by
  unfold wal.walInit
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, #H, -⟩
  iexact H

theorem wal.walInit_maxSaveBatch : wal.walInit (GF := GF) ⊢
    globalAddr go_etcd_io.etcd.server.v3.storage.wal.MaxSaveBatchBytes ↦□ (W64 4398046511104) := by
  unfold wal.walInit
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, #H, -⟩
  iexact H

theorem wal.walInit_ErrSaveBatchTooLarge : wal.walInit (GF := GF) ⊢
    wal.errVar go_etcd_io.etcd.server.v3.storage.wal.ErrSaveBatchTooLarge := by
  unfold wal.walInit
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, #H⟩
  iexact H

end EtcdGrove

namespace go_etcd_io.etcd.server.v3.storage.wal

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal :=
  define_is_pkg_init EtcdGrove.wal.walInit
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.server.v3.storage.wal

end init

end Perennial
