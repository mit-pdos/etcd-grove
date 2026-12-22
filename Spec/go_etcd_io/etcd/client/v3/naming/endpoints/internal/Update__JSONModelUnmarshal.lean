/-
`(*Update).JSONModelUnmarshal(data, v)` (jsongen's same-package method, `json_model_gen.go`; the encoding/json
model's `Unmarshal` dispatches a `*Update` to it; #102 item 7) on what `json.Marshal` writes for an `Update`
with a valid UTF-8 address and a nil `Metadata`, into any `Update` whose `Metadata` is nil: no error, and
`*p` holds the operation and the address.
-/
module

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
variable [package_sem : go_etcd_io.etcd.client.v3.naming.endpoints.internal.Assumptions]

open go_etcd_io.etcd.client.v3.naming.endpoints in
/-- See the file header. -/
abbrev internal.Update.JSONModelUnmarshal.spec : Prop :=
  ∀ (jr : Loc) (data : GoSlice) (dq : DFrac) (op : w8) (addr : GoString) (p : Loc)
    (u : internal.Update), utf8Valid addr → u.Metadata' = GoInterface.nil →
  {{ (data ↦*{dq} internal.updateJson op addr ∗ p ↦ u : IProp GF) }}
    (App (App (Val (jr @!! go.GoType.PointerType internal.Update.ty @!! go!"JSONModelUnmarshal"))
      (Val #data)) (Val #(interface.mkOk (go.GoType.PointerType internal.Update.ty) #p)))
  {{ RET #GoInterface.nil; data ↦*{dq} internal.updateJson op addr ∗
      p ↦ (⟨op, addr, GoInterface.nil⟩ : internal.Update) }}

end spec

end EtcdGrove
end Perennial
