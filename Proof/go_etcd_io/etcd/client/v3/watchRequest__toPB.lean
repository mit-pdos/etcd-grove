/-
Proof of `Spec/go_etcd_io/etcd/client/v3/watchRequest__toPB.lean` (the watch slice's unit W-C). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.watchRequest__toPB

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

theorem watchRequest.toPB.wp_proof : watchRequest.toPB.spec (GF := GF) (hG := hG) := by
  intro wr key ed rv pn flt dq sr bd pk fr fl
  wp_start as ⟨#Hk, #He, Hrv, #Hpn, #Hflt, #Hfs, #Hpkv, #Hfr⟩
  iapply wp_fupd
  wp_auto
  wp_apply wp_string_to_bytes key as %ksl ⟨Hks, -⟩
  wp_apply wp_string_to_bytes ed as %esl ⟨Hes, -⟩
  rename_i cr ow
  irename «$r0» => Hp
  generalize «$r0_ptr» = p at *
  irename : (ow ↦ (_ : etcdserverpb.WatchRequest_CreateRequest) : IProp GF) => How
  irename : (cr ↦ (_ : etcdserverpb.WatchCreateRequest) : IProp GF) => Hcr
  imodintro
  iapply HΦ
  iframe Hrv
  unfold v3rpc.watchReqLit
  iexists _
  iframe Hp
  isplitr
  · ipureintro; rfl
  dsimp only
  iexists ow, cr, _, (DFrac.own 1), (DFrac.own 1), DFrac.discard
  iframe How Hcr
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [createOf]
  iframe Hks Hes Hfs

end proof

end EtcdGrove
end Perennial
