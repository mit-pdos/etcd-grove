/- Lean-first (no Rocq counterpart).
TEMPORARY placeholders (sorry) for `wp_createSegNE` and `os.File.Seek.wp_endNE`, being proved on branch
d4-wcne-small/2026-12-11; deleted once that branch is merged here.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateSeg
public import Proof.os.Off
public import GooseLang.Ext.Fs.NoErrSpecsOpen

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions] [go.BasicIntoValInj]

theorem os.File.Seek.wp_endNE {Sio : IoSet} [FsStepSat (NoIoErr Sio)] (hS : ∀ st i, Sio.ino st i)
    (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (o : w64)
    (dq dqm : DFrac) (d : OsFd) (m : OsMeta) (hfd : 0 ≤ fd.toInt) (hsz : m.size ≤ 0xffffffff000) :
    {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
        osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino dqm m }}
      (App (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Seek")) (Val #(W64 0)))
        (Val #(W64 2)))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); os.ownFile f fd name dqf ∗
        osFd fd dq d ∗ osMeta d.ino dqm m ∗ ⌜n = W64 m.size ∧ err = interface.nil⌝ ∗
        os.ownOff f (W64 m.size) }} := by
  sorry

end proof

namespace WalFs
section proof2
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions]

theorem wp_createSegNE
    (wp_create : go_etcd_io.etcd.server.v3.storage.wal.createNewWALFile.specLocked (GF := GF)
      (hG := hG))
    (wp_open : os.OpenFile.specCreateSnc (GF := GF) (hG := hG))
    (R : Roots) (dir : GoString) (dq : DFrac) (j : Ino) (b : GoString) (h : NamesH) (qc : Qp)
    (hb : NameOk b) (hcur : h.cur !! b = none) (hfs : FsNoErr) (hpf : PathFits (child dir b)) :
    {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
        osSharedInv R ∗ osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗ osNames j (.only [b]) (DFrac.own 1) h }}
      (App (App (Val #(functions go_etcd_io.etcd.server.v3.storage.wal.createNewWALFile
          [go.GoType.PointerType go_etcd_io.etcd.client.pkg.v3.fileutil.LockedFile.ty]))
          (Val #(child dir b))) (Val #false))
    {{ (lf : Loc) (err : GoInterface), RET (PairV #lf #err);
        osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗ ∃ o, crOut j (.only [b]) b h (DFrac.own 1) o ∗ crMeta o ∗
        (⌜err = interface.nil⌝ ∗ ∃ (f : Loc) (fd : w64) (i : Ino) (lo lk : Option Bool),
            ⌜0 ≤ fd.toInt ∧ crIno b h o i⌝ ∗
            fileutil.lockedFile lf f ∗ os.ownFile f fd (child dir b) (DFrac.own 1) ∗
            os.ownOff f (W64 0) ∗
            osFd fd (DFrac.own 1) ⟨i, false, true, lo, lk⟩ ∗ fdLocksW fd ⟨i, false, true, lo, lk⟩) }} := by
  sorry

end proof2
end WalFs

end EtcdGrove
end Perennial
