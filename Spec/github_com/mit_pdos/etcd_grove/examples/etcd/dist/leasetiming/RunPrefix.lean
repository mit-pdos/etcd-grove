/- Lean-first (no Rocq counterpart).

`RunPrefix(pfx, nodes, caches, ops, maxTTL)` (`examples/etcd/dist/leasetiming`): `RunSized` on `NKeys` (3) keys under
`pfx`, idle waits of at most `clampTTL(maxTTL)` seconds (`ltWait maxTTL`); its spec is `RunSized.spec`'s at those.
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
abbrev RunPrefix.spec : Prop :=
  ∀ (U : Input → (Output → IProp GF) → IProp GF) (libState : LtSt → IProp GF) (Eapp : CoPset)
    (P : GoString → IProp GF) (pfx : GoString) (nodes : GoSlice) (ns : List GoString) (caches ops maxTTL : w64),
  ltDo.law U (ltKeys pfx (W64 3)) (genOk pfx (W64 3) caches maxTTL (ltWait maxTTL)) libState Eapp P maxTTL →
  (↑lintest.lintestN : CoPset) ⊆ ⊤ \ Eapp → receiptBound GF ≤ 2 ^ 63 →
  (ns.length : Int) < 2 ^ 31 → 0 ≤ sint.Z ops → (ns.length : Int) * sint.Z ops < 2 ^ 60 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      nodes ↦*□ ns ∗ mapCtx (Gg := hG.goose_globalGS) (I := Input) ∗
      ([∗list] a ∈ ns, svcAddr (Gg := hG.goose_globalGS) (ltSvc U).toRSvc a) ∗
      libState (ltS (GF := GF) (ltKeys pfx (W64 3))).M.init ∗
      [∗list] a ∈ ns, perclient.calls (P a) (sint.nat ops) }}
    (App (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RunPrefix))
      (Val #pfx)) (Val #nodes)) (Val #caches)) (Val #ops)) (Val #maxTTL))
  {{ (sl : GoSlice) (hs : List Operation), RET #sl; sl ↦*□ hs ∗ opsIoOk (ltS (GF := GF) (ltKeys pfx (W64 3))) hs ∗
      ⌜Linearizable (ltS (GF := GF) (ltKeys pfx (W64 3))).M (histOf hs) ∧ (hs.length : Int) < 2 ^ 60⌝ }}

end spec

end leasetiming
end EtcdGrove
end Perennial
