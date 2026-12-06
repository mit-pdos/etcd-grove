/- Lean-first (no Rocq counterpart).

`dial(d)`: a connection to the server, dialed until one is made. Over the server's address speaking
the conversation protocol (`etcdapiAddr`, `Proto.lean`): the checker's end of a fresh connection,
nothing written or read, with its fresh token (for the slot's registration) and its read deadline's
token (`dialed`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Proto

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Net
open github_com.anishathalye.porcupine
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- See the file header. -/
abbrev dial.spec : Prop :=
  ∀ (d : EDeployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ etcdapiAddr d.Server' }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dial)) (Val #d))
  {{ (c : GoInterface), RET #c; dialed c d.Server' }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
