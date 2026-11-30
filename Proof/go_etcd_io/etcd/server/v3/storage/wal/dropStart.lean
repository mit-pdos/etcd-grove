/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/dropStart.lean` (R3-38).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.dropStart
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__GetIndex
public import Spec.fmt.ErrorfErrs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

theorem go_etcd_io.etcd.server.v3.storage.wal.dropStart.wp_proof
    (wp_SnapIndex : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.spec (GF := GF) (hG := hG))
    (wp_Errorf : fmt.ErrorfErrs.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.dropStart.spec (GF := GF) (hG := hG) := by
  intro sl disc ok sp s
  wp_start as Hsp
  wp_auto
  cases ok
  · (try wp_auto)
    ihave #Hwi : (wal.walInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    ihave #HeX := wal.walInit_ErrSliceOutOfRange $$ Hwi
    iunfold wal.errVar at HeX
    icases HeX with ⟨%eX, #HeX, #HeXok, -⟩
    (try wp_auto)
    wp_apply wp_SnapIndex sp s $$ Hsp
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_apply wp_Errorf _ _ [GoInterface.ok eX, interface.mkOk go.uint64 #s.1] [eX] ?wf
      $$ [Hasl] as %e1 #He1
    case wf => errargs_wf
    · iframe
      iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => errOk (GF := GF) e)).2
      iexact HeXok
    (try wp_auto)
    iapply HΦ
    ipureintro
    simp
  · (try wp_auto)
    iapply HΦ
    ipureintro
    simp

end proof

end EtcdGrove
end Perennial
