/-
`json.Unmarshal(b, &vers)` into a fresh `version.Versions` (`getVersion`, `server/etcdserver/cluster_util.go`; #102 item
11, 2026-12-22), on any bytes: some error, and the `Versions` holds something; without an error, of bytes read from an
answer a member may give at `/version` (a prefix `b` of a `w` with `version.versionsBodyOk w`), the server version
decoded is this build's, or empty (`null`). The encoding/json model's `Unmarshal` dispatches a `*Versions` to its
generated `JSONModelUnmarshal` (jsongen's same-package method). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.version.Json
public import Proof.encoding.json.Base
public import GeneratedProof.go_etcd_io.etcd.api.v3.version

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

/-- See the file header. -/
abbrev encoding.json.UnmarshalVersionsPtr.spec : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (b : List w8) (p : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ isPkgInit (PROP := IProp GF) pkg_id.strings ∗
      sl ↦*{dq} b ∗ p ↦ (zero_val go_etcd_io.etcd.api.v3.version.Versions) }}
    (App (App (Val (@! _root_.Perennial.encoding.json.Unmarshal)) (Val #sl))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.api.v3.version.Versions.ty) #p)))
  {{ (err : GoInterface), RET #err; sl ↦*{dq} b ∗
      ∃ v : go_etcd_io.etcd.api.v3.version.Versions, p ↦ v ∗
        ⌜err = GoInterface.nil → ∀ w, b <+: w → version.versionsBodyOk w →
          v.Server' = go!"3.8.0-alpha.0" ∨ v.Server' = go!""⌝ }}

end spec

end EtcdGrove
end Perennial
