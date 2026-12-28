/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/snap/NewMessage.lean` (D22 S-h, 2026-10-20; an
axiom until 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.NewMessage
public import Spec.go_etcd_io.etcd.pkg.v3.ioutil.NewExactReadCloser
public import Spec.google_golang_org.protobuf.proto.SizePb
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.PerTypeMessage

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode snap

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]

theorem snap.NewMessage.wp_proof
    (hNew : ioutil.NewExactReadCloser.spec (GF := GF) (hG := hG))
    (hSize : proto.SizePb.spec (GF := GF) (hG := hG))
    (hMsg : PbCodecOk (pbMessageC (GF := GF))) :
    snap.NewMessage.spec (GF := GF) (hG := hG) := by
  intro ml st rc sz size image
  wp_start as ⟨#Hml, #Hsz, Hrd, #Hcl, %hsz⟩
  iunfold msgSzC at Hsz
  icases Hsz with ⟨%c, #Hc, %hc⟩
  have wpS := hSize pbMessageC hMsg ml c
  simp only [pbMessageC_ty, pbMessageC_roC, pbMessageC_size] at wpS
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.ioutil $$ []
  · iPkgInit
  ihave #Hi : (ioutil.ioutilInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hio
  iapply wp_fupd
  wp_auto
  wp_apply hNew rc sz size image hsz.1 $$ [$Hrd $Hcl] as %l ⟨Hrs, #Hclose⟩
  (try wp_auto)
  wp_apply wpS $$ [$Hc] as %n %hn
  have hn := hn (by omega)
  (try wp_auto)
  wp_apply chan.wp_make2 (V := Bool) (W64 1) as %cc %γc ⟨#Hch, %hcap, Hoc⟩
  · ipureintro; word
  imod start_bag (V := Bool) (fun _ => iprop(True)) _ cc γc (by simp) $$ Hch Hoc with #Hbag
  iStructNamed «$r0»
  ipersist «Message»
  ipersist «ReadCloser»
  ipersist «TotalSize»
  ipersist «closeC»
  (try wp_auto)
  imodintro
  iapply HΦ
  iexists _
  iframe Hrs
  isplitl
  · unfold msgIs msgRO
    imodintro
    iframe «Message»
    isplitr
    · iexists _; iframe «TotalSize»; ipureintro; word
    isplitr
    · iexists _
      iframe «ReadCloser»
      isplitr
      · ipureintro; rfl
      iintro !> %Ψ !> - HΨ
      wp_apply Hclose as %err #Herr
      iapply HΨ
      iunfold ioutil.exactCloseErr at Herr
      iunfold closeErr
      icases Herr with (%h | #Hg)
      · ileft; ipureintro; exact h
      icases Hi with ⟨-, #Hshort⟩
      iunfold _root_.Perennial.errors.newVar at Hshort
      icases Hshort with ⟨%x, #Hg', -, #HM⟩
      icombine Hg Hg' gives %hx
      iright
      iexists x, _
      iframe HM
      ipureintro; exact hx
    isplitr
    · iexists cc, γc; iframe «closeC» Hbag
    iexists st; iexact Hml
  iexists _, cc, γc
  iframe «TotalSize» Hbag
  unfold msgCloseC msgCloseRO
  imodintro
  iexact «closeC»

end proof

end EtcdGrove
end Perennial
