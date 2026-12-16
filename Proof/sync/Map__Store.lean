/-
The proof of `Spec/sync/Map__Store.lean`: Perennial's result `sync.Map.wp_Store` (`Perennial/Proof/sync/Map__Store.lean`,
over the translated body of Perennial's Go model of `sync.Map`, `goose/model/overlay/sync/map.go`), whose
statement this spec restates in the main tree's names.
-/
module

public import Spec.sync.Map__Store
public import Perennial.Proof.sync.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.sync.Assumptions]

theorem sync.Map.Store.wp_proof : sync.Map.Store.spec (GF := GF) (hG := hG) :=
  _root_.Perennial.sync.Map.wp_Store

end proof

end EtcdGrove
end Perennial
