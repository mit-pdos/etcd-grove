/-
`json.Marshal` of a `*internal.Update` (boxed in `any`) with a nil `Metadata`: client/v3/naming's
`endpointManager.Update` (`json.Marshal(internalUpdate)`, `endpoints_impl.go`; #102 item 7). No error; the
fresh bytes `internal.updateJson` of the pointee (the encoding/json model's dispatch to the generated
`JSONModelMarshalPtr`), the record read at any fraction and given back. Proved in
`Proof/encoding/json/MarshalUpdatePtr.lean`.
-/
module

public import Proof.encoding.json.Base
public import Proof.go_etcd_io.etcd.client.v3.naming.endpoints.internal.Json
public import GeneratedProof.go_etcd_io.etcd.client.v3.naming.endpoints.internal

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open go_etcd_io.etcd.client.v3.naming.endpoints in
/-- See the file header. -/
abbrev encoding.json.MarshalUpdatePtr.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (u : internal.Update), u.Metadata' = GoInterface.nil →
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ l ↦{dq} u }}
    (App (Val (@! _root_.Perennial.encoding.json.Marshal))
      (Val #(interface.mkOk (go.GoType.PointerType internal.Update.ty) #l)))
  {{ (sl : GoSlice), RET (PairV #sl #GoInterface.nil);
      sl ↦* internal.updateJson u.Op' u.Addr' ∗ ownSliceCap w8 sl (DFrac.own 1) ∗ l ↦{dq} u }}

end spec

end EtcdGrove
end Perennial
