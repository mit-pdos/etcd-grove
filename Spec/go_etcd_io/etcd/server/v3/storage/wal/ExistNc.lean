/-
`wal.Exist` with a crash-aware client update (R4 item A, 2026-12-05, `notes/etcd-crash-b4r-r4.md`): `wal.Exist.spec`
with its update in bbolt's `ncAU` form (`Spec/go_etcd_io/bbolt/Api.lean`, K-8c): an update that the client builds
only given the generation's `notCrashed`, which its commit gives back. A client whose state rests on a crash-aware
invariant (`inv N (P ∨ crashed ∗ Q)`: the server's keep slot `srvKeepInv`, through `srvFilesLent`) can give it;
`wal.Exist.spec` follows (the plain update ignores the token). `Exist` fires it at its start step, where it holds
the token (`wp_notCrashed_acc`). Proved in `Proof/go_etcd_io/etcd/server/v3/storage/wal/Exist.lean`
(`wal.Exist.wp_proofNc`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Exist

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
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`Exist(dir)` with a crash-aware update**: `wal.Exist.spec`, the update given `notCrashed` and giving it back
at its commit. -/
abbrev wal.Exist.specNc (C : WalCodec) (Mr : WalMarshal) : Prop :=
  ∀ (R : Roots) (jr : Ino) (r dir nm : GoString) (qp : Qp) (Q : Option WalDur → IProp GF) (ic : Nat),
  InArea r dir nm → NameOk nm →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
      WalFs.walAreaOk C Mr R jr r ∗ osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗ osCallPerm (callKey R r) 1 ∗
      WalFs.walUnlockedTok ∗
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI dir ic o }> @ walAuMask, ∅
          <{ WalFs.walDirIsI dir ic o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ Q o }>) }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #dir))
  {{ (b : Bool), RET #b; osPathS R r (DFrac.own qp) jr ∗ walAreaRes jr ∗ osCallPerm (callKey R r) 1 ∗
      WalFs.walUnlockedTok ∗ ∃ o : Option WalDur, Q o ∗ ⌜b = false → wal.ExistFalseOk o⌝ ∗
        ⌜o = none → FsNoErrAt dir → b = false⌝ }}

end spec

end EtcdGrove
end Perennial
