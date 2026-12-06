/- Lean-first (no Rocq counterpart).

`modelFrom(start)`: bbolt's sequential specification from the state `D`, as a porcupine model
(`etcdapiS dec D`, `ModelDefs.lean`), through any decoder `dec` of porcupine's operations: the
closures do not depend on it, the checker picks the one of its history (`decOfHist`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI
open github_com.anishathalye.porcupine
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- See the file header. -/
abbrev modelFrom.spec : Prop :=
  ∀ (l : Loc) (D : Data),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗ stateRep l D }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.modelFrom)) (Val #l))
  {{ (m : Model), RET #m; ∀ dec : Decoder, isModel (etcdapiS (GF := GF) dec D) m }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
