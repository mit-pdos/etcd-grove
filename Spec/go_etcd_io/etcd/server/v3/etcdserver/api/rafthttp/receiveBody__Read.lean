/-
`(*receiveBody).Read(p)` (`transport.go`; etcd's fix of the in-process restart race, 2026-12-28): the request body of a
snapshot receive, whose reads fail once the transport stopped. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.SnapReceives
public import Proof.net.http.Boundary

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode sync go_etcd_io.etcd.server.v3.etcdserver.api

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`b.Read(p)`** of a receive's body `b` over a streamed request body `rd` (`http.bodyStream`): what `rd.Read(p)` gives
(`http.bodyStreamRead_spec`), or, once the receives are stopped, nothing read and an error that is not `io.EOF`. -/
abbrev rafthttp.receiveBody.Read.spec : Prop :=
  ∀ (b s : Loc) (γv γf : GName) (Sh : Qp → IProp GF) (q0 : Qp) (rd : GoInterface) (Pre Φs : List w8 → Prop)
    (r : List w8) (p : GoSlice) (xs : List w8) (e : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      b.[rafthttp.receiveBody, go!"r"] ↦□ rd ∗ b.[rafthttp.receiveBody, go!"s"] ↦□ s ∗
      snapRecvOk s γv γf Sh q0 ∗ http.bodyStream rd Pre Φs r ∗ p ↦* xs ∗ http.ioEOF e }}
    (App (Val (b @!! go.GoType.PointerType rafthttp.receiveBody.ty @!! go!"Read")) (Val #p))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ Pre (r ++ ys) ∧ (err = e → Φs (r ++ ys))⌝ ∗
      p ↦* (ys ++ xs.drop ys.length) ∗ http.bodyStream rd Pre Φs (r ++ ys) ∗ http.errStrOk err ∗
      ⌜_root_.Perennial.io.ptrTyped err⌝ }}

end spec

end EtcdGrove
end Perennial
