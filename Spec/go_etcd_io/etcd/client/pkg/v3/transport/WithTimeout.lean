/-
`transport.WithTimeout` (`listener_opts.go`): the option that sets the read and write timeouts.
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
abbrev transport.WithTimeout.spec : Prop :=
  ∀ (rd wt : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport }}
    (App (App (Val (@! transport.WithTimeout)) (Val #rd)) (Val #wt))
  {{ (f : GoFunc), RET #f; transport.optOk f (fun v => { v with writeTimeout' := wt, readTimeout' := rd }) }}

end spec

end EtcdGrove
end Perennial
