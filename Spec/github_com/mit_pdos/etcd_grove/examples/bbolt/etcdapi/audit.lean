/- Lean-first (no Rocq counterpart).

`audit(d, h)`: reads the whole database by views of one `opHash`, until one is answered. Over the
right to record, in round `ρ`'s history, transactions that never commit (`histView`: the audit records
only views) and the server's address: a fresh state map holding the state
`stEnd es` a durable prefix `es` of the log ends in (the answered view's read event ends `es`), which
extends `es0`, any prefix durable at the call.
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
abbrev audit.spec : Prop :=
  ∀ (d : EDeployment) (h : Loc) (ρ : Nat) (q : Qp) (es0 : List Ev),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ etcdapiAddr d.Server' ∗ histView h ρ q ∗ evDur es0 }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.audit)) (Val #d)) (Val #h))
  {{ (l : Loc), RET #l; histView h ρ q ∗ ∃ es : List Ev, stateOwn (DFrac.own 1) l (stEnd es) ∗ evDur es ∗
      ⌜es0 <+: es⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
