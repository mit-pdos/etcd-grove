/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer__Compact
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthAdmin__isPermitted
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.togRPCError
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.TogRPCErrorPlain
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.header__fill
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.CmpErrUnlisted

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.kvServer.Compact.wp_proof
    (hP : v3rpc.AuthAdmin.isPermitted.spec (GF := GF) (hG := hG))
    (hTog : v3rpc.togRPCError.spec (GF := GF) (hG := hG))
    (hFill : v3rpc.header.fill.spec (GF := GF) (hG := hG)) :
    v3rpc.kvServer.Compact.spec (GF := GF) (hG := hG) := by
  intro p s A cid mid n aa E ctx cd tok au r Pin Q na
  wp_start as ⟨#Hsrv, #Haaf, #Haa, #Hlb, #Hctx, #Hlib, #HtokA, #Hdis, HRD, HPin, #Hin⟩
  ihave #HtokC := auth.tokGate_of_au au E.authMode (GoInterface.ok ctx) tok $$ [$HtokA $Hdis]
  ihave #Hsrv' := Hsrv
  iunfold v3rpc.kvServerIs at Hsrv'
  icases Hsrv' with ⟨%Hpn, #Hhdr, #Hkv, #Hn, -⟩
  (try wp_auto)
  wp_apply (hP aa s E ctx cd tok au na) $$ [$HRD] as %err ⟨HRD, #HoutC⟩
  · iframe #
  ihave #Hout := adminOut_of_C _ _ _ _ _ $$ HoutC
  iunfold adminOut at Hout
  icases Hout with ⟨#Herr, #Htok⟩
  (try wp_auto)
  rcases err with ei | _
  · (try wp_auto)
    wp_apply (v3rpc.togRPCError_out hTog) $$ [] as %e ⟨%He, #HSe, #Hgo⟩
    · iframe #
      iapply (v3rpc.srvErrIs_applyErrIs (GoInterface.ok ei) (by intro h; cases h)) $$ Herr
    (try wp_auto)
    iapply HΦ
    iframe HRD
    iframe HSe
    iunfold v3rpc.compactOutC
    iright
    isplitr
    · ipureintro; exact ⟨rfl, He⟩
    iright; iframe HPin
    iexists (GoInterface.ok ei)
    iframe Hgo
    isplitr
    · ipureintro; intro h; cases h
    iunfold adminOutC at HoutC
    icases HoutC with ⟨-, #Hw⟩
    iapply Hw; intro h; cases h
  · (try wp_auto)
    ispecialize Htok $$ %rfl
    icases Htok with ⟨%ai, #Htk⟩
    iunfold v3rpc.compactOk at Hin
    ispecialize Hin $$ %ai
    wp_apply Hin $$ [$HPin $HRD] as %resp %err2 ⟨HRD, Hans⟩
    · iframe #
    icases Hans with (⟨%Hok, %h, %rv, #Hhf, Hw, Hrev, HQ⟩ | ⟨%Hrn, #Hse, #HcE, HQ⟩)
    · obtain ⟨He, Hrn⟩ := Hok
      subst He
      (try wp_auto)
      wp_apply hFill $$ [$Hw $Hrev] as ⟨Hf, %rv', Hrev'⟩
      · iframe #
      (try wp_auto)
      iapply HΦ
      iframe HRD
      isplitl
      rotate_left
      · iapply go_etcd_io.etcd.cache.v3.srvErrOk_nil
      iunfold v3rpc.compactOutC
      ileft
      isplitr
      · ipureintro; exact ⟨rfl, Hrn⟩
      iexists h, rv, rv'
      iframe
      iframe #
    · ihave #Hse' := Hse
      iunfold v3rpc.srvErrIs at Hse'
      icases Hse' with ⟨%Hen, -⟩
      subst Hrn
      cases err2 with
      | nil => exact absurd rfl Hen
      | ok ei =>
        (try wp_auto)
        -- (G4′) the server's error's message unlisted, a marshal error no context error
        ihave #Pr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
        · iPkgInit
        ihave #Pa : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
        · iPkgInit
        ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
        · iPkgInit
        ihave #Pm : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
        · iPkgInit
        ihave ⟨#Hu, #Hh⟩ := v3rpc.cmpErrIs_unlisted E.authMode (GoInterface.ok ei)
          (by intro h; cases h) $$ Pr Pa Pe Pm HcE
        ihave #Hu := errMsgUnlisted_mono _ _ (fun m => m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs ∧
            m ∉ go_etcd_io.etcd.cache.v3.refusalDescs ∧ m ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc)
            (fun _ h => ⟨h.1.1, h.2, kvMsgOk_notNoSpace h.1⟩) $$ Hu
        wp_apply (hTog (fun m => m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs ∧
            m ∉ go_etcd_io.etcd.cache.v3.refusalDescs ∧ m ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc) (proto.marshalErrIs (GoInterface.ok ei))
            (GoInterface.ok ei)) $$ [] as %e ⟨%He, #HSe, #Hgo⟩
        · iframe #
        (try wp_auto)
        iapply HΦ
        iframe HRD
        iframe HSe
        iunfold v3rpc.compactOutC
        iright
        isplitr
        · ipureintro; exact ⟨rfl, He⟩
        ileft; iframe HQ
        iexists (GoInterface.ok ei)
        iframe HcE Hgo
        ipureintro; intro h; cases h

end proof

end EtcdGrove
end Perennial
