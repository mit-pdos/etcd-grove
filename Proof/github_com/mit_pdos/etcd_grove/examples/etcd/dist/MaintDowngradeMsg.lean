/- Heap models of Maintenance.Downgrade's messages (#102 item 10), in the
form of `MaintMsg.lean`. The store laws and
the registrations are the `p2-dglib` branch's version of this file, which replaces this one. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsg
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeResponse

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net EtcdPb go_etcd_io.etcd.api.v3

instance DowngradeReqC.msgCountable : Pos.Countable DowngradeReqC :=
  .ofInjective (fun r => Pos.Countable.encode (r.action, r.version, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance DowngradeRespC.msgCountable : Pos.Countable DowngradeRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.version, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

section wire
variable [GooseExts] [GoGlobalContext]

abbrev downgradeReqWire : ProtoWire :=
  ⟨etcdserverpb.DowngradeRequest.ty, DowngradeReqC, downgradeReqTree, inferInstance⟩

abbrev downgradeRespWire : ProtoWire :=
  ⟨etcdserverpb.DowngradeResponse.ty, DowngradeRespC, downgradeRespTree, inferInstance⟩

end wire

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*pb.DowngradeRequest`** on the wire: the caller's literal, its action and version (no unknown fields). -/
def pbDowngradeRequest : ProtoMsg GF where
  ty := etcdserverpb.DowngradeRequest.ty
  M := DowngradeReqC
  tree := downgradeReqTree
  send p m := iprop(∃ v : etcdserverpb.DowngradeRequest, p ↦ v ∗
    ⌜m = ⟨v.Action', v.Version', []⟩ ∧ v.unknownFields' = slice.nil⌝)
  wireLen := downgradeReqSize
  recv := downgradeReqRoC
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.DowngradeRequest))
  own p := iprop(∃ v : etcdserverpb.DowngradeRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

def pbDowngradeRequestT : ProtoMsgT GF := { pbDowngradeRequest with }

@[simp] theorem pbDowngradeRequest_wire :
    (pbDowngradeRequest (GF := GF)).wire = downgradeReqWire := rfl

/-- **The decoded `*pb.DowngradeResponse` `p`**, read-only: the cluster version it reports. -/
def downgradeRespRd (p : Loc) (m : DowngradeRespC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ p.[etcdserverpb.DowngradeResponse, go!"Version"] ↦□ m.version)

instance downgradeRespRd_persistent (p : Loc) (m : DowngradeRespC) :
    Persistent (downgradeRespRd (GF := GF) p m) := by
  unfold downgradeRespRd; infer_instance

/-- **A `*pb.DowngradeResponse`** on the wire: sent frozen; the client reads `downgradeRespRd`. -/
def pbDowngradeResponse : ProtoMsg GF where
  ty := etcdserverpb.DowngradeResponse.ty
  M := DowngradeRespC
  tree := downgradeRespTree
  send := downgradeRespRoC
  recv := downgradeRespRd
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.DowngradeResponse))
  own p := iprop(∃ v : etcdserverpb.DowngradeResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

def pbDowngradeResponseT : ProtoMsgT GF := { pbDowngradeResponse with }

@[simp] theorem pbDowngradeResponse_wire :
    (pbDowngradeResponse (GF := GF)).wire = downgradeRespWire := rfl

end defs

end etcd_dist
end EtcdGrove
end Perennial
