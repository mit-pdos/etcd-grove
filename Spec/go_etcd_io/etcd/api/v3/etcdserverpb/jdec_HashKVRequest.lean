/-
`jdec_HashKVRequest(b, i, p, e)` (jsongen's decoder of a `HashKVRequest`, etcdserverpb's
`json_model_gen.go`), any bytes where its helpers' specs hold (`etcdserverpb.hkvDec bs i st = some (st',
k)`): `*p`'s `Revision` goes from `st.rev` to `st'.rev`, the error slot from `st.err` to `st'.err`, `k`
the index after the value. `isPkgInit strings` (`FoldEq`'s). #85 hashkv2, 2026-12-04.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonDecHashKV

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
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

open go_etcd_io.etcd.api.v3 in
/-- See the file header. -/
abbrev etcdserverpb.jdec_HashKVRequest.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (p e : Loc)
    (st st' : etcdserverpb.HkvSt) (k : Nat),
  etcdserverpb.hkvDec bs (uint.nat i) st = some (st', k) →
  {{ (isPkgInit (PROP := IProp GF) pkg_id.strings ∗ b ↦*{dq} bs ∗
      structFieldRef etcdserverpb.HashKVRequest go!"Revision" p ↦ st.rev ∗
      etcdserverpb.errOwn e st.err : IProp GF) }}
    (App (App (App (App (Val (@! etcdserverpb.jdec_HashKVRequest)) (Val #b)) (Val #i)) (Val #p))
      (Val #e))
  {{ RET #(W64 (k : Int));
      b ↦*{dq} bs ∗ structFieldRef etcdserverpb.HashKVRequest go!"Revision" p ↦ st'.rev ∗
      etcdserverpb.errOwn e st'.err }}

end spec

end EtcdGrove
end Perennial
