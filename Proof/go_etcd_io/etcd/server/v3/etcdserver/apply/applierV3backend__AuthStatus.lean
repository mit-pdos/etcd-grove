/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend__AuthStatus
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend__newHeader

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

theorem apply.applierV3backend.AuthStatus.wp_proof
    (hHdr : apply.applierV3backend.newHeader.spec (GF := GF) (hG := hG)) :
    apply.applierV3backend.AuthStatus.spec (GF := GF) (hG := hG) := by
  intro E p log
  wp_start as ⟨#Hb, Htt, Hkv⟩
  ihave #Hb' := Hb
  iunfold apply.backendIs at Hb'
  icases Hb' with ⟨%opts, #Hopts, #Hok⟩
  iunfold apply.backendOptsOk at Hok
  icases Hok with ⟨-, -, -, -, -, #Has, -⟩
  iunfold apply.isAuthStore at Has
  icases Has with ⟨%ai, %Hai, -, -, -, -, -, #HEn, #HRev, -⟩
  iStructNamed Hopts
  wp_auto
  rw [Hai]
  iunfold apply.kvOwn at Hkv
  icases Hkv with ⟨⟨%cr, Hsw⟩, Hbk, Hll, Hard⟩
  wp_apply HEn $$ [$Hard] as %en ⟨Hard, -⟩
  wp_apply HRev as %rev -
  wp_apply (hHdr E p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, -⟩
  irename «$r0» => Hl
  generalize «$r0_ptr» = l at *
  iapply HΦ
  isplitl [Htt]
  · iexact Htt
  isplitl; rotate_left
  · first | iexact HeI | iapply applyErrIs_nil
  iunfold apply.kvOwn
  iframe Hbk Hll Hard
  iexists cr; iexact Hsw

end proof

end EtcdGrove
end Perennial
