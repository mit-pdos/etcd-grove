/-
`transport.WithSkipTLSInfoCheck` (`listener_opts.go`): the option that sets whether to skip the check that an `https` listener has a TLS configuration.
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
abbrev transport.WithSkipTLSInfoCheck.spec : Prop :=
  ∀ (b : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport }}
    (App (Val (@! transport.WithSkipTLSInfoCheck)) (Val #b))
  {{ (f : GoFunc), RET #f; transport.optOk f (fun v => { v with skipTLSInfoCheck' := b }) }}

end spec

end EtcdGrove
end Perennial
