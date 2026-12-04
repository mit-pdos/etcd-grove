/-
`jdecMember_Member(b, i, key, p, e)` (jsongen's decoder of one member of a `Member`'s JSON object,
membership's `json_model_gen.go`), any bytes where it is not stuck (`membership.memMember bs i key st =
some (st', k)`: the field of that exact JSON name, else the first that equals it under case folding,
decoded from `i`; else the value skipped): `*p` goes from `st` to `st'` (`membership.memOwnT`), the error
slot from `st.err` to `st'.err`, `k` the index after the value. `isPkgInit membership` (for `FoldEq`'s
`strings`). (Until json-member2, 2026-12-04: `memDecode`'s subset, exact keys, plain values.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDecMemberT
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Init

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
abbrev membership.jdecMember_Member.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (key : GoString) (p e : Loc)
    (st st' : membership.MemSt) (k : Nat),
  membership.memMember bs (uint.nat i) key st = some (st', k) →
  {{ (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      b ↦*{dq} bs ∗ membership.memOwnT p st ∗ membership.errOwn e st.err : IProp GF) }}
    (App (App (App (App (App (Val (@! membership.jdecMember_Member)) (Val #b)) (Val #i))
      (Val #key)) (Val #p)) (Val #e))
  {{ RET #(W64 (k : Int));
      b ↦*{dq} bs ∗ membership.memOwnT p st' ∗ membership.errOwn e st'.err }}

end spec

end EtcdGrove
end Perennial
