/-
`jdec_Versions(b, i, p, e)` (jsongen's decoder of a `Versions`, version's `json_model_gen.go`), any bytes where its
helpers' specs hold (`version.verDec bs i st = some (st', k)`): `*p` goes from `st.v` to `st'.v`, the error slot
from `st.err` to `st'.err`, `k` the index after the value. `isPkgInit strings` (`FoldEq`'s). #102 item 11, 2026-12-22.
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
abbrev version.jdec_Versions.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (p e : Loc)
    (st st' : version.VerSt) (k : Nat),
  version.verDec bs (uint.nat i) st = some (st', k) →
  {{ (isPkgInit (PROP := IProp GF) pkg_id.strings ∗ b ↦*{dq} bs ∗
      p ↦ st.v ∗
      etcdserverpb.errOwn e st.err : IProp GF) }}
    (App (App (App (App (Val (@! version.jdec_Versions)) (Val #b)) (Val #i)) (Val #p))
      (Val #e))
  {{ RET #(W64 (k : Int));
      b ↦*{dq} bs ∗ p ↦ st'.v ∗
      etcdserverpb.errOwn e st'.err }}

end spec

end EtcdGrove
end Perennial
