/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__RoleGrantPermission.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__RoleGrantPermission

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.RoleGrantPermission.wp_proof : EtcdServer.RoleGrantPermission.spec (GF := GF) (hG := hG) := by
  intro s ctx r name w P Q
  wp_start as ⟨⟨%cr, #Hr, %hcr⟩, HP, #Hraft⟩
  obtain ⟨rfl, rfl, hkf, hsz⟩ := hcr
  (try wp_auto)
  ihave Hirr := irrReqOwn_lit «$a1_ptr» { EtcdPb.irrEmpty with authRoleGrantPermission := some cr } _ _
    ⟨nofun, nofun, nofun, nofun, nofun, fun g p hg hp => by cases hg; exact hkf p hp⟩ rfl (by irr_size hsz) $$ [«$a1»]
  · iframe «$a1»
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    simp only [EtcdPb.irrOptsRo, EtcdPb.irrEmpty, EtcdPb.optRo]
    repeat (isplitr; · first | (ipureintro; trivial) | (iExactEq Hr; rfl))
    first | (ipureintro; trivial) | (iExactEq Hr; rfl)
  iunfold authRaftOk at Hraft
  ispecialize Hraft $$ %«$a1_ptr»
  wp_apply Hraft $$ [HP Hirr] as %resp %err ⟨#Herr, Hout⟩
  · iframe HP; iExactEq Hirr; rfl
  icases Hout with (⟨%He, %l, %Hl, HQ⟩ | ⟨⟨%Hres, %He⟩, HQ⟩)
  · subst He
    subst Hl
    (try wp_auto)
    iapply HΦ
    iframe Herr
    iunfold authEntryOut
    ileft
    iframe HQ
    ipureintro; rfl
  · subst Hres
    rcases err with ei | _
    · (try wp_auto)
      iapply HΦ
      iframe Herr
      iunfold authEntryOut
      iright
      iframe HQ
      ipureintro; exact ⟨rfl, He⟩
    · exact absurd rfl He

end proof

end EtcdGrove
end Perennial
