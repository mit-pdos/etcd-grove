/- The Status receive model exposes the three fields used to choose a
leadership target, and whether a downgrade is enabled. A missing header remains distinguishable from an ID of zero. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintWire

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3


variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def pbStatusRequest : ProtoMsg GF where
  ty := etcdserverpb.StatusRequest.ty
  M := StatusReqC
  tree := statusReqTree
  send p m := iprop(∃ v : etcdserverpb.StatusRequest, p ↦ v ∗
    ⌜m = ⟨[]⟩ ∧ v.unknownFields' = slice.nil⌝)
  wireLen := statusReqSize
  recv := statusReqRoC
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.StatusRequest))
  own p := iprop(∃ v : etcdserverpb.StatusRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

def pbStatusRequestT : ProtoMsgT GF := { pbStatusRequest with }

@[simp] theorem pbStatusRequest_wire :
    (pbStatusRequest (GF := GF)).wire = statusReqWire := rfl

def statusMemberAt (p : Loc) (h : Option HdrC) : IProp GF :=
  match h with
  | none => iprop(⌜p = null⌝)
  | some v => iprop(⌜p ≠ null⌝ ∗ p.[etcdserverpb.ResponseHeader, go!"MemberId"] ↦□ v.memberId)

instance statusMemberAt_persistent (p : Loc) (h : Option HdrC) :
    Persistent (statusMemberAt (GF := GF) p h) := by
  cases h <;> unfold statusMemberAt <;> infer_instance

/-- The decoded reply's `DowngradeInfo`: `nil`, or a message whose `Enabled` can be read. -/
def statusDowngradeAt (p : Loc) (d : Option DowngradeInfoC) : IProp GF :=
  match d with
  | none => iprop(⌜p = null⌝)
  | some v => iprop(⌜p ≠ null⌝ ∗ p.[etcdserverpb.DowngradeInfo, go!"Enabled"] ↦□ v.enabled)

instance statusDowngradeAt_persistent (p : Loc) (d : Option DowngradeInfoC) :
    Persistent (statusDowngradeAt (GF := GF) p d) := by
  cases d <;> unfold statusDowngradeAt <;> infer_instance

def maintStatusRecv (p : Loc) (m : StatusRespC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ ∃ ph pd : Loc,
    p.[etcdserverpb.StatusResponse, go!"Header"] ↦□ ph ∗ statusMemberAt ph m.header ∗
    p.[etcdserverpb.StatusResponse, go!"Leader"] ↦□ m.leader ∗
    p.[etcdserverpb.StatusResponse, go!"IsLearner"] ↦□ m.isLearner ∗
    p.[etcdserverpb.StatusResponse, go!"DowngradeInfo"] ↦□ pd ∗ statusDowngradeAt pd m.downgradeInfo)

instance maintStatusRecv_persistent (p : Loc) (m : StatusRespC) :
    Persistent (maintStatusRecv (GF := GF) p m) := by
  unfold maintStatusRecv
  infer_instance

def pbStatusResponse : ProtoMsg GF where
  ty := etcdserverpb.StatusResponse.ty
  M := StatusRespC
  tree := statusRespTree
  send := statusRespRoC
  recv := maintStatusRecv
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.StatusResponse))
  own p := iprop(∃ v : etcdserverpb.StatusResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- `pbStatusResponse`: a type etcd's log interceptor does not read. -/
theorem pbStatusResponse_notKv : ¬ kvRespTy (pbStatusResponse (GF := GF)).ty := by
  simp [kvRespTy, pbStatusResponse, etcdserverpb.StatusResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

def pbStatusResponseT : ProtoMsgT GF := { pbStatusResponse with }

@[simp] theorem pbStatusResponse_wire :
    (pbStatusResponse (GF := GF)).wire = statusRespWire := rfl

end etcd_dist
end EtcdGrove
end Perennial
