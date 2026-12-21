/-
`json.Unmarshal(data, resp)` into a fresh `*etcdserverpb.HashKVResponse` (`HashByRev`'s
`json.Unmarshal(b, hashResp)`, `server/etcdserver/corrupt.go:620`; #99, helper "http", 2026-12-19), at the bytes
the peer handler writes, `hkvJson x` (`JsonEncHashKV.lean`): no error, a `Header` allocated, and the decoded answer
`x` (`hkvAnsOf`). The encoding/json model's `Unmarshal` dispatches a `*HashKVResponse` to its generated
`JSONModelUnmarshal` (jsongen's same-package method). `isPkgInit strings` (the decoder's `FoldEq`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonEncHashKV
public import Proof.encoding.json.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open go_etcd_io.etcd.api.v3 in
/-- See the file header. -/
abbrev encoding.json.UnmarshalHashKVResponsePtr.spec : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (x : HkvAnsM) (p : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ isPkgInit (PROP := IProp GF) pkg_id.strings ∗
      sl ↦*{dq} hkvJson x ∗ p ↦ (zero_val etcdserverpb.HashKVResponse) }}
    (App (App (Val (@! _root_.Perennial.encoding.json.Unmarshal)) (Val #sl))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.HashKVResponse.ty) #p)))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ sl ↦*{dq} hkvJson x ∗
      ∃ (v : etcdserverpb.HashKVResponse) (h : etcdserverpb.ResponseHeader),
        p ↦ v ∗ v.Header' ↦ h ∗ ⌜v.Header' ≠ null ∧ hkvAnsOf v h = x⌝ }}

end spec

end EtcdGrove
end Perennial
