/- Lean-first (no Rocq counterpart).

`randomOneShot(d, h, txn)`: `oneShot` of `txn` with random operations. Over a client's handle of round
`ρ`'s history and the server's address, for the transactions `client` passes (no operation yet; a
one-shot transaction, or a view or shared view of a read-only one): the handle back.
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
abbrev randomOneShot.spec : Prop :=
  ∀ (d : EDeployment) (h : Loc) (ρ : Nat) (q : Qp) (w c : Bool) (how : w8),
  oneShotHow how ⟨w, [], c⟩ →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ etcdapiAddr d.Server' ∗ histOwn h ρ q }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.randomOneShot)) (Val #d)) (Val #h))
      (Val #(github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Txn.mk w slice.nil c how)))
  {{ RET #(); histOwn h ρ q }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
