/-
Proof of `Spec/go_etcd_io/etcd/client/v3/progressRequest__toPB.lean` (the watch slice's unit W-C). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.progressRequest__toPB
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchIface
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchIfaceU

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem progressRequest.toPB.wp_proof : progressRequest.toPB.spec (GF := GF) (hG := hG) := by
  intro pr
  wp_start
  iapply wp_fupd
  wp_auto
  rename_i cr ow
  irename «$r0» => Hp
  generalize «$r0_ptr» = p at *
  irename : (ow ↦ (_ : etcdserverpb.WatchRequest_ProgressRequest) : IProp GF) => How
  irename : (cr ↦ zero_val etcdserverpb.WatchProgressRequest : IProp GF) => Hcr
  ihave Hs : iprop(|={⊤}=> (v3rpc.pbWatchRequestU (GF := GF)).send p .progress) $$ [Hp How Hcr]
  · iapply v3rpc.pbWatchRequestU_send_progress p
    unfold v3rpc.watchReqLit
    iexists _
    iframe Hp
    isplitr
    · ipureintro; rfl
    dsimp only
    iexists ow, cr, _
    iframe How Hcr
    ipureintro; exact ⟨rfl, rfl⟩
  imod Hs with Hs
  imodintro
  iapply HΦ
  iexact Hs

end proof

end EtcdGrove
end Perennial
