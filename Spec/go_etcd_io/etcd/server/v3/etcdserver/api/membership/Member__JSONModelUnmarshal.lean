/-
`(*Member).JSONModelUnmarshal(data, v)` (jsongen's same-package method, membership's
`json_model_gen.go`; the encoding/json model's element dispatch calls it for each `T` of a `**Member`
or a slice of `*Member`) on bytes `membership.memDecode` decodes from the `Member` `*p` holds (its URL
slices nil) to `m`: `nil`, and `*p` holds `m` (its URL slices fresh, holding `m`'s URL lists).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDecMember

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- See the file header. -/
abbrev membership.Member.JSONModelUnmarshal.spec : Prop :=
  ∀ (jr : Loc) (data : GoSlice) (dq : DFrac) (bs : List w8) (p : Loc) (v : membership.Member)
    (m : apply.MemberM),
  v.RaftAttributes'.PeerURLs' = slice.nil → v.Attributes'.ClientURLs' = slice.nil →
  membership.memDecode (membership.memberM0 v) bs = some m →
  {{ (data ↦*{dq} bs ∗ p ↦ v : IProp GF) }}
    (App (App (Val (jr @!! go.GoType.PointerType membership.Member.ty
        @!! go!"JSONModelUnmarshal")) (Val #data))
      (Val #(interface.mkOk (go.GoType.PointerType membership.Member.ty) #p)))
  {{ RET #GoInterface.nil; data ↦*{dq} bs ∗ membership.memDecPost p m }}

end spec

end EtcdGrove
end Perennial
