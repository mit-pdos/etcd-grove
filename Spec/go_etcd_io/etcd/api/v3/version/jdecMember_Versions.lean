/-
`jdecMember_Versions(b, i, key, p, e)` (jsongen's decoder of one member of a `Versions`'s JSON object, version's
`json_model_gen.go`), any bytes where its helpers' specs hold (`version.verMember bs i key st = some (st', k)`:
the string decoded into the field of that name, exactly or under case folding; else skipped): `*p` goes from
`st.v` to `st'.v`, the error slot from `st.err` to `st'.err`, `k` the index after the value. `isPkgInit strings`
(`FoldEq`'s). #102 item 11, 2026-12-22.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.version.JsonDec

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
variable [package_sem : go_etcd_io.etcd.api.v3.version.Assumptions]

open go_etcd_io.etcd.api.v3 in
/-- See the file header. -/
abbrev version.jdecMember_Versions.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (key : GoString) (p e : Loc)
    (st st' : version.VerSt) (k : Nat),
  version.verMember bs (uint.nat i) key st = some (st', k) →
  {{ (isPkgInit (PROP := IProp GF) pkg_id.strings ∗ b ↦*{dq} bs ∗
      p ↦ st.v ∗
      etcdserverpb.errOwn e st.err : IProp GF) }}
    (App (App (App (App (App (Val (@! version.jdecMember_Versions)) (Val #b)) (Val #i))
      (Val #key)) (Val #p)) (Val #e))
  {{ RET #(W64 (k : Int));
      b ↦*{dq} bs ∗ p ↦ st'.v ∗
      etcdserverpb.errOwn e st'.err }}

end spec

end EtcdGrove
end Perennial
