/-
`json.Unmarshal(b, &membs)` into a nil `[]*membership.Member` (`getClusterFromRemotePeers`' decode of a
`/members` answer; #85 imb leg, 2026-12-04), of bytes whose elements the model decodes without getting stuck
(`membersElemsOk`). Proved over the encoding/json model's slice route (`Proof/encoding/json/UnmarshalMembers.lean`,
h18, 2026-12-04): the model dispatches the unnamed `*[]*Member` per element (`unmarshalElems`) to `*Member`'s
generated `JSONModelUnmarshal`, whose total spec asks `memNoStuck` of each element (`membersElemsOk`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RemoteCluster
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.MembersElems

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

/-- **`json.Unmarshal(b, &membs)` into a nil `[]*membership.Member`**, of bytes each of whose non-`null` array
elements decodes without jsongen's decoder getting stuck (`membersElemsOk`: the premise of `*Member`'s total
`JSONModelUnmarshal`, a repeated URL key; h18, 2026-12-04: the only premise on the bytes): an error (`*p` some
slice), or `nil` and `*p` a slice each of whose elements is `nil` or an owned member (`membership.memberAt _ 1`, what
`membership.NewClusterFromMembers` takes), a `nil` element only when the bytes are a JSON array with a `null`
element (`membersNullElem`: Go decodes a `null` element, and only it, to a nil `*Member`); the bytes given back.
Its shape is the encoding/json model's slice route's (`Perennial.encoding.json.Unmarshal.spec`, third conjunct, its
post `sliceRet`): on an error `*p` is `slice.nil` (some slice here); `[]` decodes to a fresh empty slice and `null`
to a nil slice with a nil error (both an empty list here: `slice.nil ↦* []`); each element is the element codec's
(`*Member`'s `JSONModelUnmarshal`), whose post at a `null` element is a nil pointer. `membership`'s initialization
is asked too: the element codec's methods are its package's. -/
abbrev encoding.json.UnmarshalMembers.spec : Prop :=
  ∀ (sl : GoSlice) (bs : List w8) (dq : DFrac) (p : Loc),
  membersElemsOk bs →
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      sl ↦*{dq} bs ∗ p ↦ (slice.nil : GoSlice) }}
    (App (App (Val (@! _root_.Perennial.encoding.json.Unmarshal)) (Val #sl))
      (Val #(interface.mkOk (go.GoType.PointerType (go.GoType.SliceType (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member.ty))) #p)))
  {{ (err : GoInterface), RET #err; sl ↦*{dq} bs ∗
      (⌜err ≠ GoInterface.nil⌝ ∗ (∃ s : GoSlice, p ↦ s) ∨
       ⌜err = GoInterface.nil⌝ ∗ ∃ (s : GoSlice) (ls : List Loc) (mms : List apply.MemberM),
         p ↦ s ∗ s ↦* ls ∗ ⌜null ∈ ls → membersNullElem bs⌝ ∗
         [∗list] l; mm ∈ ls; mms, ⌜l = null⌝ ∨ membership.memberAt l 1 mm) }}

end spec

end EtcdGrove
end Perennial
