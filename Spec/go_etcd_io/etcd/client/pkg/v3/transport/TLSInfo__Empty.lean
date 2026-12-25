/-
`(TLSInfo).Empty()` (`listener.go`): no certificate and no key file.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.OptsDefs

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
abbrev transport.TLSInfo.Empty.spec : Prop :=
  ∀ (ti : transport.TLSInfo),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport }}
    (App (Val (ti @!! transport.TLSInfo.ty @!! go!"Empty")) (Val #()))
  {{ (b : Bool), RET #b; ⌜b = true ↔ ti.CertFile' = go!"" ∧ ti.KeyFile' = go!""⌝ }}

end spec

end EtcdGrove
end Perennial
