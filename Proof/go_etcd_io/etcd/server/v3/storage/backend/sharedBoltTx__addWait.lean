/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/sharedBoltTx__addWait.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.sharedBoltTx__addWait
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ReadLemmas
@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

theorem backend.sharedBoltTx.addWait.wp_proof :
    backend.sharedBoltTx.addWait.spec (GF := GF) (hG := hG) := by
  intro γ st dq rtx D wg γw γo γt q
  wp_start as ⟨Hwg, #Hwgi, Hwo, Hrdt⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_rdAdd γ rtx D wg γw γo γt q $$ [$Hwgi $Hwo $Hrdt] as ⟨%k, %qr, Hwo, Hsh⟩
  iapply HΦ
  iexists k, qr
  iframe

end proof

end EtcdGrove
end Perennial
