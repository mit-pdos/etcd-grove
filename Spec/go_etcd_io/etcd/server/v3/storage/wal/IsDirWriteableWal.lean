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
  ∀ (R : Roots) (jr : Ino) (r dir nm : GoString) (i : Nat) (d : WalDur) (qc : Qp),
  InArea r dir nm → dir.length < 2 ^ 60 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      WalFs.walAreaOk walCodec Mr R jr r ∗ walAreaRes jr ∗ osCallPerm (callKey R dir) qc ∗
      WalFs.walUnlockedTok ∗ WalFs.walDiskAtI dir i d }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable)) (Val #dir))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ walAreaRes jr ∗ osCallPerm (callKey R dir) qc ∗
      WalFs.walUnlockedTok ∗ WalFs.walDiskAtI dir i d }}

end spec

end EtcdGrove
end Perennial
