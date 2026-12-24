/- Lean-first (no Rocq counterpart).

`wp_createSegNE`: `CreateSeg.lean`'s `wp_createSeg` with no error, where the file system does not fail
(`FsNoErr`) and the segment's path fits (`PathFits (child dir b)`): the error arm refuted by its
witnesses, the lock's (`createNewWALFile.specLocked`'s `lockPostW (¬ FsNoErrIno)`) and the open's
(`os.OpenFile.specCreateSnc`'s `¬ FsNoErr ∨ ¬ PathFits (child d b)`, carried through `A`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateSeg

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions]

/-- **`createNewWALFile(dir/b, false)` of a name absent from the whole claim held, no error** (see the
file header). -/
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
        ⌜err = interface.nil⌝ ∗ ∃ (f : Loc) (fd : w64) (i : Ino) (lo lk : Option Bool),
            ⌜0 ≤ fd.toInt ∧ crIno b h o i⌝ ∗
            fileutil.lockedFile lf f ∗ os.ownFile f fd (child dir b) (DFrac.own 1) ∗
            os.ownOff f (W64 0) ∗
            osFd fd (DFrac.own 1) ⟨i, false, true, lo, lk⟩ ∗ fdLocksW fd ⟨i, false, true, lo, lk⟩ }} := by
  iintro %Φ ⟨#Hos, #Hpkg, #Hsi, Hp, Hperm, Hn⟩ HΦ
  ihave #Hospkg : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  obtain ⟨hfl, hcr, htr⟩ := walOpenFlag_create
  let A : Option (Nat × Nat × Ino) → Bool → IProp GF := fun o ok =>
    iprop(osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗ crOut j (.only [b]) b h (DFrac.own 1) o ∗ crMeta o ∗
      ⌜ok = false → (¬ FsNoErr ∨ ¬ PathFits (child dir b))⌝)
  have hnd : ∀ J, h.cur !! b ≠ some (.dir J) := by
    intro J hJ; rw [hcur] at hJ; cases hJ
  have hT : fileutil.OpenTriple
      iprop(isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗
        osNames j (.only [b]) (DFrac.own 1) h)
      (child dir b) (wal.walOpenFlag false) (W32 384) A (crIno b h) := by
    unfold fileutil.OpenTriple
    iintro %Ψ ⟨#Hospkg, #Hos, #Hsi, Hp, Hperm, Hn⟩ HΨ
    icases (osNames_join j _ _ _ h (Qp.half_add_half 1)).2 $$ Hn with ⟨Hn, Hr⟩
    ihave Hau := osAUnc_triv (A := Option (Nat × Nat × Ino))
      (osNames (GF := GF) j (.only [b]) (DFrac.own (1 : Qp).half) h)
      (fun o => iprop(crOut j (.only [b]) b h (DFrac.own (1 : Qp).half) o ∗ crMeta o)) $$ Hr
    iapply wp_open dir b (wal.walOpenFlag false) (W32 384) R j (.only [b]) dq h (some (1 : Qp).half) (1 : Qp).half
      qc (fun o => iprop(crOut j (.only [b]) b h (DFrac.own (1 : Qp).half) o ∗ crMeta o)) hfl hcr htr (by decide) hb (by simp [NameSet.Mem]) hnd
      (Qp.half_add_half 1) $$ [$Hospkg $Hos $Hsi $Hp $Hperm $Hn $Hau]
    inext
    iintro %f %err ⟨Hp, Hperm, %o, ⟨Ho1, Hm⟩, Ho2, Hr⟩
    iapply HΨ
    unfold fileutil.openPost
    iexists o
    ihave Ho := crOut_join j b h o $$ [$Ho1 $Ho2]
    icases Hr with (⟨%fd, %i, %hres, Hf, Hoff, Hfd⟩ | ⟨%herr, Hok⟩)
    · obtain ⟨rfl, hfd, hi⟩ := hres
      ileft
      isplitr
      · ipureintro; rfl
      isplitl [Hp Hperm Ho Hm]
      · simp only [A]
        iframe
        ipureintro; intro hf; cases hf
      iexists fd, i
      iframe
      ipureintro; exact ⟨hfd, hi⟩
    · iright
      isplitr
      · ipureintro; exact ⟨herr.1, herr.2.1⟩
      iframe Hok
      simp only [A]
      iframe
      ipureintro; intro _; exact herr.2.2
  wp_apply wp_create (child dir b) false _ _ A (crIno b h) hT $$ [$Hospkg $Hos $Hpkg $Hsi $Hp $Hperm $Hn]
    as %lf %err Hpost
  unfold fileutil.lockPostW
  icases Hpost with ⟨%o, (⟨%he, HA, %f, %fd, %i, %k, %hc, Hlf, Hf, Hoff, Hfd, Hlk, #Hkind⟩ | ⟨%he, -, %ok, HA, %hWk⟩)⟩
  · simp only [A]
    icases HA with ⟨Hp, Hperm, Ho, Hm, -⟩
    iapply HΦ
    iframe Hp Hperm
    iexists o
    iframe Ho Hm
    isplitr
    · ipureintro; exact he
    ihave Hfd := lkFd_openW k i _ fd false true rfl rfl $$ [$Hfd $Hlk $Hkind]
    icases Hfd with ⟨%lo, %lk, Hfd, Hlks⟩
    iexists f, fd, i, lo, lk
    iframe
    ipureintro; exact hc
  · simp only [A]
    icases HA with ⟨-, -, -, -, %hA⟩
    cases ok with
    | true => exact absurd hfs.on (hWk rfl)
    | false =>
      rcases hA rfl with h1 | h1
      · exact absurd hfs h1
      · exact absurd hpf h1

end proof

end WalFs
end EtcdGrove
end Perennial
