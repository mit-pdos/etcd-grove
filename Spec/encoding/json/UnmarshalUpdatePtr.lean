/-
`json.Unmarshal(data, &u)` into a `*internal.Update`, on what `json.Marshal` writes for an `Update`
(`internal.updateJson`) whose address is valid UTF-8 (`internal.utf8Valid_of_ascii`: any ASCII one) and
whose `Metadata` is nil: client/v3/naming's `NewWatchChannel` and `List` (`endpoints_impl.go`; #102 item 7).
Into any `Update` whose `Metadata` is nil (theirs is zero): no error, and it holds the operation and the
address. The encoding/json model's `Unmarshal` dispatches a `*Update` to its generated
`JSONModelUnmarshal`. Proved in `Proof/encoding/json/UnmarshalUpdatePtr.lean`.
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
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open go_etcd_io.etcd.client.v3.naming.endpoints in
/-- See the file header. -/
abbrev encoding.json.UnmarshalUpdatePtr.spec : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (op : w8) (addr : GoString) (p : Loc) (u : internal.Update),
  utf8Valid addr → u.Metadata' = GoInterface.nil →
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ sl ↦*{dq} internal.updateJson op addr ∗ p ↦ u }}
    (App (App (Val (@! _root_.Perennial.encoding.json.Unmarshal)) (Val #sl))
      (Val #(interface.mkOk (go.GoType.PointerType internal.Update.ty) #p)))
  {{ RET #GoInterface.nil; sl ↦*{dq} internal.updateJson op addr ∗
      p ↦ (⟨op, addr, GoInterface.nil⟩ : internal.Update) }}

end spec

end EtcdGrove
end Perennial
