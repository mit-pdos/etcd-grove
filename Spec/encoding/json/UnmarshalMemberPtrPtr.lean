/-
`json.Unmarshal(data, &m)` into a `**membership.Member` (`snapshotmeta.ReadMembers`'s
`json.Unmarshal(v, &m)`, `read.go:54-70` at the etcd pin: `m := &Member{ID: memberID}`), of bytes
whose decoding the model knows (`membership.memDecode`, the subset `JsonDec.lean` describes, from the
`Member` `*m` holds, its URL slices nil) to `mm`: no error, `m` unchanged (a non-nil `*m` is decoded
into, merging), and `*m` holds `mm` (its URL slices fresh). Proved through the encoding/json model's
element dispatch, its pointer route (`Proof/encoding/json/UnmarshalMemberPtrPtr.lean`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDecMember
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
variable [mem_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- See the file header. -/
abbrev encoding.json.UnmarshalMemberPtrPtr.spec : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (bs : List w8) (q l : Loc) (v : membership.Member)
    (mm : apply.MemberM),
  v.RaftAttributes'.PeerURLs' = slice.nil → v.Attributes'.ClientURLs' = slice.nil →
  membership.memDecode (membership.memberM0 v) bs = some mm →
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ sl ↦*{dq} bs ∗ q ↦ l ∗ l ↦ v }}
    (App (App (Val (@! _root_.Perennial.encoding.json.Unmarshal)) (Val #sl))
      (Val #(interface.mkOk (go.GoType.PointerType (go.GoType.PointerType membership.Member.ty))
        #q)))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ sl ↦*{dq} bs ∗ q ↦ l ∗
      membership.memDecPost l mm }}

end spec

end EtcdGrove
end Perennial
