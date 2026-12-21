/-
`(*clientv3.RangeStreamResponse).Err()` (`client/v3/kv.go`; #101 item 7, the streamed range). Lean-first
(no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `r.Err()` (I-N): the chunk's `closeErr`, read at any fraction (a chunk's error, set only on the
terminal chunk of a stream that failed mid-flight). -/
abbrev RangeStreamResponse.Err.spec : Prop :=
  ∀ (r : Loc) (e : GoInterface) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      r.[go_etcd_io.etcd.client.v3.RangeStreamResponse, go!"closeErr"] ↦{dq} e }}
    (App (Val (r @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.RangeStreamResponse.ty @!! go!"Err"))
      (Val #()))
  {{ RET #e; r.[go_etcd_io.etcd.client.v3.RangeStreamResponse, go!"closeErr"] ↦{dq} e }}

end spec

end EtcdGrove
end Perennial
