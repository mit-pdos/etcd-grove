/- Lean-first (no Rocq counterpart).

`(*WAL).renameWAL(tmpdirpath)` with no error (2026-12-11, `wal.Create.specNE`'s, d4 decision "Create: error-free (a)";
`notes/specs-only/ledger.md`): `WAL.renameWAL.spec` where the file system does not fail (`FsNoErr`) and the area, `nm`
and `nm.tmp` fit: `RemoveAll(dir)` of the absent `nm` returns `nil`, the rename succeeds, and `OpenDir(dir)` too
(`OpenDir.specNE`): only the post's first arm (`renameWALPostNE`), committed with `w` returned.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__renameWAL

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs WalEnc WalFs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]

set_option linter.unusedVariables false in
/-- `renameWALPost`'s first arm only: committed, `w` returned. -/
def renameWALPostNE (P : WalPbIn GF) (Mr : WalMarshal) (R : Roots) (jr J : Ino) (r dir : GoString)
    (N : NameSet) (h : NamesH) (qp : Qp) (dq : DFrac) (w lg : Loc) (mds : GoSlice) (md : List w8)
    (e lt f : Loc) (snapi enti : w64) (fd : w64) (fname : GoString) (d : OsFd) (c : w32) (off : w64)
    (U : Option (Nat × Nat) → IProp GF) (Sp : IProp GF)
    (SpR UH : Nat × Nat → IProp GF) (w' : Loc) (err : GoInterface) : IProp GF :=
  iprop(osPathS R r (DFrac.own qp) jr ∗
    (⌜err = interface.nil ∧ w' = w⌝ ∗
        ∃ (x : Nat × Nat) (fp : Loc) (γ : PipeNames) (sz : w64) (df : Loc) (dfd : w64),
        ⌜fp ≠ null⌝ ∗ UH x ∗ SpR x ∗ walPreIn w lg dir mds md e lt f snapi enti ∗
        walLockIn e f fd fname d c off ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"fp" w ↦ fp ∗
        isFilePipe fp γ R dir dq J sz ∗ pipeMain γ 0 ∗ tmpClaim J (pipeTmp 1) ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"dirFile" w ↦ df ∗
        os.ownFile df dfd dir (DFrac.own 1) ∗ osDirFdS dfd J .idle ∗ osPathS R dir dq J ∗
        osCallPerm (callKey R r) (1 : Qp).half.half ∗ osCallPerm (callKey R r) (1 : Qp).half))

end defs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.WAL.renameWAL.specNE (P : WalPbIn GF) (Mr : WalMarshal) :
    Prop :=
  ∀ (R : Roots) (jr J : Ino) (r dir nm tmp : GoString) (N : NameSet) (h : NamesH) (lb : Nat)
    (qp : Qp) (dq : DFrac) (w lg : Loc) (mds : GoSlice) (md : List w8) (e lt f : Loc)
    (snapi enti : w64) (fd : w64) (fname : GoString) (d : OsFd) (c : w32) (off : w64)
    (U : Option (Nat × Nat) → IProp GF) (Sp : IProp GF) (SpR UH : Nat × Nat → IProp GF),
  RenameWALOk R jr J r dir nm tmp N h lb dq U Sp SpR UH →
  FsNoErr → PathFits r → PathFits (child r tmp) → PathFits (child r nm) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ osInv ∗
      osSharedInv R ∗ osPathS R r (DFrac.own qp) jr ∗ osCallPerm (callKey R r) 1 ∗ osLogLb lb ∗
      osNames jr N (DFrac.own (1 : Qp).half) h ∗
      osAUnc (osNames jr N (DFrac.own (1 : Qp).half) h)
        (renDirOut jr J N tmp nm h (DFrac.own (1 : Qp).half) lb) U ∗
      Sp ∗ walTmpsRes J ∗ walPreIn w lg dir mds md e lt f snapi enti ∗
      walLockIn e f fd fname d c off ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"fp" w ↦ (null : Loc) ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"dirFile" w ↦ (null : Loc) }}
    (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
      go!"renameWAL")) (Val #(child r tmp)))
  {{ (w' : Loc) (err : GoInterface), RET (PairV #w' #err);
      renameWALPostNE P Mr R jr J r dir N h qp dq w lg mds md e lt f snapi enti fd fname d c off U Sp
        SpR UH w' err }}

end spec

end EtcdGrove
end Perennial
