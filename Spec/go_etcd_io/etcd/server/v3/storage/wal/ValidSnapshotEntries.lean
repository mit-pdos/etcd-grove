/-
`wal.ValidSnapshotEntries` over `fsExt` (W8 of `notes/wal-fsext-plan.md`; the W7-W12 log, W8): the main
tree's axiom `Spec/go_etcd_io/etcd/server/v3/storage/wal/ValidSnapshotEntries.lean` restated with plan §3's
binders (over `fsExt`: the WAL layer `walAreaOk`, the area's spine and `walAreaRes`, the call permission, the
update at `walAuMask`, plan §11), as `Repair`'s and `OpenForRead`'s (the same directory read the same way:
`readWALNames`, then every segment opened read-only). S/ = `server/storage/wal/` at the pin with the local fork
patches. Proved in `Proof/go_etcd_io/etcd/server/v3/storage/wal/ValidSnapshotEntries.lean`. Lean-first.
-/
module

public import Spec.errors.ErrOf
public import Spec.errors.ErrReadable
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.VseTorn
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.storage.WalDisk
public import GeneratedProof.go_etcd_io.etcd.server.v3.storage.wal
public import Spec.go_uber_org.zap.Defs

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

/-- **`ValidSnapshotEntries(lg, dir)`** (S/wal.go:698-791): up to three attempts of
`validSnapshotEntries` (the retry on an error `errors.Is` takes for `os.ErrNotExist`), each reading the
WAL's names (`readWALNames`), opening every segment read-only (`openWALFilesFn`, `openWALFiles` in read
mode, from the first), decoding them to the end (`io.EOF` and `io.ErrUnexpectedEOF` both accepted) and
keeping the snapshot records at or below the last state record's commit. Its result is
`walValidSnaps` of the history from the read position `cut` (the first remaining segment's start), or
an error; with no WAL at `dir` (`o = none`) it fails (`readWALNames`). Or the files hold a record whose
`Type` a crash tore to 0 (`walTornI`): the loop has no `default` arm (S/wal.go:1080-1114) and reads on past
it, so its commit may be the torn `Save`'s; then the list is `walValidSnaps` of the history extended by
operations `os`, each a state-only `Save`, a snapshot or a drop (`TornOp`) that stands, up to a `Save`'s entries
(`walOpVse`), for an operation `q` of the WAL's pre-crash history `H0` (`walPreH`, fixed for the generation) past
its own history (both up to the operations that write nothing, `walNzH`), normalized (`normOp`) at the last state
of `q`'s own prefix `A` of `H0` (`H0 = A ++ q :: B`), which covers the history (ledger 2026-12-13, W06 torn arm);
when `os` is not empty, the history is (so erased) a prefix of `H0` (TORN, ledger 2026-12-07 and its amendments:
only membership is claimed, not order). `ReadAll` on this incarnation fails (its premise).

The caller holds the lock token (`walUnlockedTok`, framed, as the main tree's: W4a.1, finding F-W4b-2):
no handle of the generation is open, so the whole history is in the segments and no segment changes
while they are read (the token pins them: the program's halves of the segments and of the directory's
claim, `walParked`), nor does a purge remove one (so the retry loop never sees a removed file, but the
proof does not need that: every attempt reads the same pinned files). Logically atomic, committed
unchanged at the pin (no step changes the state), as `Repair`'s. -/
abbrev wal.ValidSnapshotEntries.spec (Mr : WalMarshal) : Prop :=
  ∀ (lg : Loc) (R : Roots) (jr : Ino) (r dir nm : GoString) (qp : Qp) (Q : Option WalDur → IProp GF) (ic : Nat),
  InArea r dir nm → NameOk nm → cleanAbsPath r → PathFits dir →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      WalFs.walAreaOk walCodec Mr R jr r ∗ osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗
      osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI dir ic o }> @ walAuMask, ∅
        <{ WalFs.walDirIsI dir ic o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q o }>) }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #dir))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
      osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗ osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
      ∃ o : Option WalDur, Q o ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ∃ (d : WalDur) (ps : List Loc), ⌜o = some d⌝ ∗ sl ↦*□ ps ∗
        (walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM) d.cut) ∨
         WalFs.walTornI dir ic ∗ ∃ (H0 : List (WalOpG WalEnt)) (os : WalHist), WalFs.walPreH dir H0 ∗
           ⌜(os = [] ∨ walNzH d.H <+: walNzH H0) ∧
             ∀ o ∈ os, TornOp o ∧ ∃ q ∈ (walNzH H0).drop (walNzH d.H).length, ∃ A B, H0 = A ++ q :: B ∧
               walNzH d.H <+: walNzH A ∧ walOpVse o = walOpVse (normOp (walLastHS (A.map WalOpG.toM)) q.toM)⌝ ∗
           walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM ++ os) d.cut))) }}

/-- `spec` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`), and `err = nil` said of the other
outcome (p2-su-err, 2026-12-24). -/
abbrev wal.ValidSnapshotEntries.specErr (Er : GoInterface → IProp GF) (Mr : WalMarshal) : Prop :=
  ∀ (lg : Loc) (R : Roots) (jr : Ino) (r dir nm : GoString) (qp : Qp) (Q : Option WalDur → IProp GF) (ic : Nat),
  InArea r dir nm → NameOk nm → cleanAbsPath r → PathFits dir →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      WalFs.walAreaOk walCodec Mr R jr r ∗ osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗
      osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI dir ic o }> @ walAuMask, ∅
        <{ WalFs.walDirIsI dir ic o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q o }>) }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #dir))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
      osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗ osCallPerm (callKey R r) 1 ∗ WalFs.walUnlockedTok ∗
      ∃ o : Option WalDur, Q o ∗
      (Er err ∨ ⌜err = GoInterface.nil⌝ ∗ ∃ (d : WalDur) (ps : List Loc), ⌜o = some d⌝ ∗ sl ↦*□ ps ∗
        (walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM) d.cut) ∨
         WalFs.walTornI dir ic ∗ ∃ (H0 : List (WalOpG WalEnt)) (os : WalHist), WalFs.walPreH dir H0 ∗
           ⌜(os = [] ∨ walNzH d.H <+: walNzH H0) ∧
             ∀ o ∈ os, TornOp o ∧ ∃ q ∈ (walNzH H0).drop (walNzH d.H).length, ∃ A B, H0 = A ++ q :: B ∧
               walNzH d.H <+: walNzH A ∧ walOpVse o = walOpVse (normOp (walLastHS (A.map WalOpG.toM)) q.toM)⌝ ∗
           walSnapsAt ps (walValidSnaps (d.H.map WalOpG.toM ++ os) d.cut))) }}

/-- **A program can read `ValidSnapshotEntries`' error** (`errReadable`). -/
abbrev wal.ValidSnapshotEntries.specRd (Mr : WalMarshal) : Prop :=
  wal.ValidSnapshotEntries.specErr errReadable (W := W) Mr

/-- At `errNe`: from `spec`. -/
theorem wal.ValidSnapshotEntries.specErr_errNe {Mr : WalMarshal} (h : wal.ValidSnapshotEntries.spec (W := W) Mr) :
    wal.ValidSnapshotEntries.specErr errNe (W := W) Mr := by
  intro lg R jr r dir nm qp Q ic h1 h2 h3 h4
  iintro %Φ Hpre HΦ
  wp_apply (h lg R jr r dir nm qp Q ic h1 h2 h3 h4) $$ Hpre as %sl %err ⟨H1, H2, H3, H4, %o, HQ, Hr⟩
  iapply HΦ
  iframe H1 H2 H3 H4
  iexists o
  iframe HQ
  cases err with
  | ok ei => ileft; ipureintro; intro h; cases h
  | nil =>
    icases Hr with (%h | H)
    · exact absurd rfl h
    · iright; iframe H; ipureintro; rfl

end spec

end EtcdGrove
end Perennial
