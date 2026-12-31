/-
**`Authenticate`'s messages** (`InvClientAuth.lean` until 2026-12-28): the request's model is the user name and the
password, the response's the token. Below `AuthMsgCodec.lean`, whose `pbAuthenticateRequestU` the token fetch's
definitions (`InvClientAuth.lean`) are stated at.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthConn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateResponse

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## `Authenticate`'s messages -/

/-! ### The messages' stored forms (moved here from the `PerType*` files at phase 7 S2's
interface, 2026-11-24: a `ProtoMsg` holds its `tree`) -/

/-- **The store of an authentication request**: the user's name and password. -/
def authenticateReqTree (m : GoString × GoString) : VTree :=
  .strct etcdserverpb.AuthenticateRequest.ty
    [(go!"Name", go.string), (go!"Password", go.string)] [.leaf #m.1, .leaf #m.2]

/-- **The store of an authentication reply**: its token (its `Header` left `nil`: the model does
not hold it). -/
def authenticateRepTree (t : GoString) : VTree :=
  .strct etcdserverpb.AuthenticateResponse.ty [(go!"Token", go.string)] [.leaf #t]

/-- **A `*pb.AuthenticateRequest`** on the wire: the user's name and password; a decoded copy's
`Password` the handler's own (`EtcdServer.Authenticate` clears it when it returns, the fix of
CVE-2021-28235; C1's review, F1); its encoding below `grpcMsgMax`, the bound the sender proves for `Invoke`
(landing B1 of #91). -/
def pbAuthenticateRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthenticateRequest.ty
  M := GoString × GoString
  tree := authenticateReqTree
  send inp m := iprop(∃ req : etcdserverpb.AuthenticateRequest, inp ↦ req ∗
    ⌜req.Name' = m.1 ∧ req.Password' = m.2 ∧ req.unknownFields' = slice.nil⌝)
  wireLen m := m.1.length + m.2.length + wireSlack
  recv r m := iprop(⌜r ≠ null⌝ ∗
    structFieldRef etcdserverpb.AuthenticateRequest go!"Name" r ↦□ m.1 ∗
    ⌜EtcdPb.authenticateReqSize ⟨m.1, m.2, []⟩ < grpcMsgMax⌝)
  recv_persistent _ _ := inferInstance
  recvOwn r m := iprop(structFieldRef etcdserverpb.AuthenticateRequest go!"Password" r ↦ m.2)
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthenticateRequest))
  own l := iprop(∃ v : etcdserverpb.AuthenticateRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

open EtcdPb in
/-- **The encodings of an authentication reply holding the token `t`** (heap-free): any `Header`, well-formed unknown
fields, its own none. -/
def authenticateRepEnc : GoString → List w8 → Prop :=
  wireEncRel (fun c : AuthenticateRespC => c.token)
    (fun c => models_lab.pbcodec.utf8Valid c.token = true ∧ authenticateRespUfValid c ∧ c.uf = []) authenticateRespEnc

/-- **A `*pb.AuthenticateResponse`** on the wire: its token; the sender's is frozen
(`EtcdPb.authenticateRespRoC`: its `Header` and the header's fields, its `Token`, read-only, both levels'
hidden cells in protobuf's invariant, as `pbRangeResponse`'s `rangeRespMsg`) with no unknown fields
(the stage A Freeze review's A2: the server's is fresh). Until 2026-12-05 the sender's was owned and
held nothing of its `Header` (#81 R-W D10, ledger 2026-12-05). -/
def pbAuthenticateResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthenticateResponse.ty
  M := GoString
  tree := authenticateRepTree
  enc := some authenticateRepEnc
  send r t := iprop(∃ c : EtcdPb.AuthenticateRespC, EtcdPb.authenticateRespRoC r c ∗ ⌜c.token = t ∧ c.uf = []⌝)
  recv r t := iprop(⌜r ≠ null⌝ ∗
    structFieldRef etcdserverpb.AuthenticateResponse go!"Token" r ↦□ t)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthenticateResponse))
  own l := iprop(∃ v : etcdserverpb.AuthenticateResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

end defs

end EtcdGrove
end Perennial
