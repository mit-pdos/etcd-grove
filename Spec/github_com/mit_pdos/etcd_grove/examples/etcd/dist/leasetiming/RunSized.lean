/- Lean-first (no Rocq counterpart).

`RunSized(pfx, nkeys, maxWait, nodes, caches, ops, maxTTL)` (`examples/etcd/dist/leasetiming`): the orchestrator. It
returns (porcupine never finds the history not linearizable: no panic) a history linearizable against `ltM`, given

- `ltDo.law` (`RunLaw.lean`) for the nodes' service `ltSvc U`, the keys `ltKeys pfx nkeys`, `Gen`'s inputs
  (`genOk`), a library state `libState` (at `ltM`'s initial state in the precondition) over a mask `Eapp` apart from
  lintest's, and per-call resources `P a` of each node `a` (`ops` of them each);
- the nodes' addresses, each serving `ltSvc U` (`svcAddr`), and `remote`'s slot map (`mapCtx`);
- the bounds `perclient.History` and the model need: fewer than `2^31` nodes and keys, fewer than `2^60` operations.

Its proof is `RunSized.wp_proof`, from the law; the law is the pending-writes invariant (`RunLaw.lean`'s header).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RunLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open github_com.mit_pdos.etcd_grove.examples.lib.remote github_com.mit_pdos.etcd_grove.examples.lib
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- See the file header. -/
abbrev RunSized.spec : Prop :=
  ∀ (U : Input → (Output → IProp GF) → IProp GF) (libState : LtSt → IProp GF) (Eapp : CoPset)
    (P : GoString → IProp GF) (pfx : GoString) (nkeys maxWait : w64) (nodes : GoSlice) (ns : List GoString)
    (caches ops maxTTL : w64),
  ltDo.law U (ltKeys pfx nkeys) (genOk pfx nkeys caches maxTTL maxWait) libState Eapp P maxTTL →
  (↑lintest.lintestN : CoPset) ⊆ ⊤ \ Eapp → receiptBound GF ≤ 2 ^ 63 →
  sint.Z nkeys < 2 ^ 31 → (ns.length : Int) < 2 ^ 31 → 0 ≤ sint.Z ops → (ns.length : Int) * sint.Z ops < 2 ^ 60 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      nodes ↦*□ ns ∗ mapCtx (Gg := hG.goose_globalGS) (I := Input) ∗
      ([∗list] a ∈ ns, svcAddr (Gg := hG.goose_globalGS) (ltSvc U).toRSvc a) ∗
      libState (ltS (GF := GF) (ltKeys pfx nkeys)).M.init ∗
      [∗list] a ∈ ns, perclient.calls (P a) (sint.nat ops) }}
    (App (App (App (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RunSized))
      (Val #pfx)) (Val #nkeys)) (Val #maxWait)) (Val #nodes)) (Val #caches)) (Val #ops)) (Val #maxTTL))
  {{ (sl : GoSlice) (hs : List Operation), RET #sl; sl ↦*□ hs ∗ opsIoOk (ltS (GF := GF) (ltKeys pfx nkeys)) hs ∗
      ⌜Linearizable (ltS (GF := GF) (ltKeys pfx nkeys)).M (histOf hs) ∧ (hs.length : Int) < 2 ^ 60⌝ }}

end spec

end leasetiming
end EtcdGrove
end Perennial
