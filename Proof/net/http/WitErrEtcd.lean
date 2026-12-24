/-
**The witness of `transportErrEtcdTree_okP`** (#99 gate (B2), 2026-12-19; consistency-only, `Interp.lean`), stated at the
interpreted record `httpTransportErrInterp` (`WitErr.lean`). Under the shared reading an error `Client.Do` makes is of
dynamic type `context.deadlineExceededError` (`modelErr`, `InterpErr.lean`), a leaf without an `Is` method, not of
`EtcdError`'s type: a one-error tree (`hkvEtcdIsOk_leaf`), whatever the context (`ctxCauseOk` unused). Untrusted.
-/
module

public import Proof.net.http.WitErr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.TransportErrEtcdCore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVErrs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
open scoped http

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`transportErrEtcdTree_okP` under the shared reading** (see the file header). -/
theorem transportErrEtcdTree_okP_witness
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.TypeAssumptions]
    [_root_.Perennial.google_golang_org.grpc.codes.Code.TypeAssumptions]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.context.Assumptions] :
    transportErrEtcdTree_specP (httpTransportErrInterp : http.HttpPreds GF) := by
  intro ctx err
  iintro ⟨-, HT⟩
  ihave %Hty := http.transportErrP_lit_ty ctx err $$ HT
  obtain ⟨ii, rfl, hty⟩ := Hty
  obtain ⟨t, v⟩ := ii
  simp only at hty
  subst hty
  have hl := deadlineExceededError_leaf (GF := GF) v
  iapply hkvEtcdIsOk_leaf _ hl.1 hl.2 (fun h => by
    exfalso; revert h
    unfold go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty _root_.Perennial.context.deadlineExceededError.ty
    simp)

end witnesses

end EtcdGrove
end Perennial
