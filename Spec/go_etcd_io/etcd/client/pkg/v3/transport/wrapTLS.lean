/-
`transport.wrapTLS(scheme, tlsinfo, l)` (`listener.go`), the scheme neither `"https"` nor `"unixs"`: `l`.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.ListenerBase

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.client.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev transport.wrapTLS.spec : Prop :=
  ∀ (scheme : GoString) (t : Loc) (l : GoInterface),
  scheme ≠ go!"https" → scheme ≠ go!"unixs" →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport }}
    (App (App (App (Val (@! transport.wrapTLS)) (Val #scheme)) (Val #t)) (Val #l))
  {{ RET (PairV #l #interface.nil); True }}

end spec

end EtcdGrove
end Perennial
