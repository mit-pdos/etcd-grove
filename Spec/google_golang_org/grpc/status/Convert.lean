/-
`status.Convert(err)` (grpc's `status/status.go:131-134`, `s, _ := FromError(err); return s`, with its
body; grpc-s0, 2026-12-03, #81 group S stage 0: the server transport's `closeStream` callers and
`SendHeader`). Proved in `Proof/google_golang_org/grpc/status/Convert.lean`, over `FromError`'s spec.
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.google_golang_org.grpc.status.StatusRO

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.cache.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `status.Convert(err)` of an error grpc's `status` accepts (`statusErrOk`), whose description is
`m` (`descIs`) and code `c` (`statusCodeIs`), each fixed before the call as in `status.FromError`'s
spec: some `*Status` `s` whose `Code()` returns `c` and `Message()` returns `m` (`FromError`'s status,
its boolean dropped). -/
abbrev status.Convert.spec : Prop :=
  ∀ (err : GoInterface) (m : GoString) (c : w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.status ∗ statusErrOk err ∗
      descIs err m ∗ statusCodeIs err c }}
    (App (Val (@! google_golang_org.grpc.status.Convert')) (Val #err))
  {{ (s : Loc), RET #s;
      □ (∀ Φ : val → IProp GF, ▷ Φ #c -∗
        WP (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.status.Status.ty @!! go!"Code"))
          (Val #())) {{ Φ }}) ∗
      □ (∀ Φ : val → IProp GF, ▷ Φ #m -∗
        WP (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.status.Status.ty @!! go!"Message"))
          (Val #())) {{ Φ }}) }}

end spec

end EtcdGrove
end Perennial
