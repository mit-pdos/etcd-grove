/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/dropStart.lean` (R3-38).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.dropStart
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__GetIndex
public import Spec.fmt.ErrorfWraps
public import Proof.errors.ErrReadable
public import Proof.errors.ErrTree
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
    (wp_ErrorfW : fmt.ErrorfWraps.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.dropStart.spec (GF := GF) (hG := hG) := by
  intro sl disc ok sp s
  wp_start as Hsp
  wp_auto
  cases ok
  · (try wp_auto)
    ihave #Hwi : (wal.walInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    ihave #HeX := wal.walInit_ErrSliceOutOfRange $$ Hwi
    ihave #Herrs_HeX : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
    · iPkgInit
    ihave #HeXv := HeX
    ihave #HeX_ok := wal.errVar_ok _ $$ Herrs_HeX HeX
    icases HeX_ok with ⟨%eX, #HeX, #HeXok, -, #HeXtr⟩
    ihave #HeXrd := wal.errVar_readable _ (GoInterface.ok eX) $$ [HeXv HeX]
    · iframe HeXv HeX
    (try wp_auto)
    wp_apply wp_SnapIndex sp s $$ Hsp
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_apply wp_ErrorfW _ _ [GoInterface.ok eX, interface.mkOk go.uint64 #s.1] [eX] eX ?wf ?w1 (by simp)
      $$ [Hasl] as %e1 ⟨#He1, #HwE⟩
    case wf => errargs_wf
    case w1 => wraps_err
    · iframe
      iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => errOk (GF := GF) e)).2
      iexact HeXok
    (try wp_auto)
    iapply HΦ
    isplitr
    · ipureintro; simp
    iright
    ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
    · iPkgInit
    isplitl
    · ihave #Htr := errTreeTerm_wrapsTo e1 _ $$ [HwE HeXtr]
      · iframe HwE HeXtr
      iapply errIsTerm_of_tree $$ Herrs Htr
    · iapply errReadable_wrapsTo e1 _; iframe HwE He1 HeXrd
  · (try wp_auto)
    iapply HΦ
    isplitr
    · ipureintro; simp
    ileft; ipureintro; rfl

end proof

end EtcdGrove
end Perennial
