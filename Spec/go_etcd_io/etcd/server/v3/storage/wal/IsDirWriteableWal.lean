/-
**`fileutil.IsDirWriteable(dir)` of a present WAL's directory, the WAL unlocked** (B1, `bootstrapWalDirWriteable`,
option (A) of `notes/bootstrap-restart-s5.md`, decided by the WAL owner and coordinator-E on #50, 2026-12-04).
`IsDirWriteable` (client/pkg/fileutil/fileutil.go:36-45) writes the empty file `dir/.touch`
(`os.WriteFile`: `O_WRONLY|O_CREATE|O_TRUNC`) and removes it. In the WAL area (`walAreaOk`, the area's
program part `walAreaRes`, the free lock token), with a WAL in `dir` (`walDiskAtI dir i d`: `dir = r/nm`
holds the WAL's directory), it returns an error `fmt` formats, or nil, and leaves the WAL as it was: the
WAL's state (`walDiskAtI`), the area's part and the token given back. `.touch` is neither a `.wal` name nor
one the WAL directory's claim leaves out (the pipeline's, `walTmps`), so the probe's create and remove are
steps of the WAL directory's claim the WAL invariant accepts (its others, `walOthersL`: a leftover file at a
non-`.wal` name, which a crash between the create and the remove, or an error, may leave and the next probe
truncates). Proved in `Proof/go_etcd_io/etcd/server/v3/storage/wal/IsDirWriteableWal.lean` (the claim
taken out as `wal.Exist` does, the create and the remove committed inside the `os` calls' updates with the
invariant open, as `Repair`'s `.broken` file and the purge's leftover removal). Lean-first.

(B4-R R9, 2026-12-06, `notes/specs-only/ledger.md`) **The caller's view of the WAL is a crash-aware update**, in
`wal.Exist.spec`'s shape (bbolt's `ncAU`), in place of `walDiskAtI dir i d` held through the call: the probe reads
the WAL's state once, at its start step (the claim pinned, `walInv_existStartNc`), where it fires the update; the
update commits the state unchanged and says a WAL is there (`o ≠ none`). So a client whose WAL rests on a
crash-aware invariant (the server's keep slot, `srvFilesLent`) can open it inside (`bootstrapWalDirWriteable.
wp_filesLent`), and a client holding `walDiskAtI` builds the update at once (`walDiskAtI_auNc`, the plain instance
`bootstrapWalDirWriteable.wp_proof`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Codec
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.fileutil
public import Spec.fmt.ErrorOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs WalEnc WalFs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [W : WalGS GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specWal (Mr : WalMarshal) : Prop :=
  ∀ (R : Roots) (jr : Ino) (r dir nm : GoString) (ic : Nat) (qc : Qp) (Q : Option WalDur → IProp GF),
  InArea r dir nm → dir.length < 2 ^ 60 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      WalFs.walAreaOk walCodec Mr R jr r ∗ walAreaRes jr ∗ osCallPerm (callKey R dir) qc ∗
      WalFs.walUnlockedTok ∗
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI dir ic o }> @ walAuMask, ∅
          <{ WalFs.walDirIsI dir ic o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ⌜o ≠ none⌝ ∗ Q o }>) }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #dir))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ walAreaRes jr ∗ osCallPerm (callKey R dir) qc ∗
      WalFs.walUnlockedTok ∗ ∃ o : Option WalDur, Q o }}

end spec

end EtcdGrove
end Perennial
