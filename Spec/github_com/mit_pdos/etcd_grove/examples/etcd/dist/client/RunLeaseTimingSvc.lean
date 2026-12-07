/-
`RunLeaseTiming(nodes, caches, ops, maxTTL)` (`examples/etcd/dist/client/client.go`), with the orchestrator's share:
`leasetiming.Run` (`Spec/.../leasetiming/Run.lean`), then `Tally(h, caches).String()` for the note. Lean-first (no
Rocq counterpart).

The strengthened form of the interim `RunLeaseTiming.spec` (`RunLeaseTiming.lean`), under its own name, as
`leasetiming.Node.specSvc` is of `Node.spec`: `MainReady`'s kind-11 arm calls the interim spec, and the start gives
no share yet (`wlShare_leaseTiming`). Its premises and precondition are `Run.spec`'s: `ltDo.law` for the nodes'
service `ltSvc U` (`leasetiming/RunLaw.lean`), the masks and bounds, the nodes' `svcAddr`s, `mapCtx`, the library
state at `ltM`'s initial state and the call resources. It returns (no panic: porcupine never finds the history not
linearizable, and `Tally`'s type assertions hold).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KVWorkDefs
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Run

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open github_com.mit_pdos.etcd_grove.examples.lib.remote github_com.mit_pdos.etcd_grove.examples.lib
open EtcdGrove.leasetiming

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev RunLeaseTiming.specSvc : Prop :=
  ∀ [π : NetProtoGS] [ρ : RemoteGS]
    (U : Input → (Output → IProp GF) → IProp GF) (libState : LtSt → IProp GF) (Eapp : CoPset)
    (P : GoString → IProp GF) (nodes : GoSlice) (ns : List GoString) (caches ops maxTTL : w64),
  ltDo.law U (ltKeys go!"lt/" (W64 3)) (genOk go!"lt/" (W64 3) caches maxTTL (ltWait maxTTL)) libState Eapp P maxTTL →
  (↑lintest.lintestN : CoPset) ⊆ ⊤ \ Eapp → receiptBound GF ≤ 2 ^ 63 →
  (ns.length : Int) < 2 ^ 31 → 0 ≤ sint.Z ops → (ns.length : Int) * sint.Z ops < 2 ^ 60 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      nodes ↦*□ ns ∗ mapCtx (Gg := hG.goose_globalGS) (I := Input) ∗
      ([∗list] a ∈ ns, svcAddr (Gg := hG.goose_globalGS) (ltSvc U).toRSvc a) ∗
      libState (ltS (GF := GF) (ltKeys go!"lt/" (W64 3))).M.init ∗
      [∗list] a ∈ ns, perclient.calls (P a) (sint.nat ops) }}
    (App (App (App (App (Val (@! client.RunLeaseTiming)) (Val #nodes)) (Val #caches)) (Val #ops))
      (Val #maxTTL))
  {{ (r : client.Result), RET #r; True }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
