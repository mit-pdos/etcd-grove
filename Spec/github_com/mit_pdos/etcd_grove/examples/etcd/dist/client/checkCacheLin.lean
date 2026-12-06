/- Lean-first (no Rocq counterpart).

`checkCacheLin(ops)` (`examples/etcd/dist/client/watch.go`): porcupine's check of the history `ops` against
txnlin's model (`txnwork.Model()`, `linkvtxnS L` at a decoding table `L`) without a timeout. For a history porcupine can check (`HistOk`,
every operation's `ioOk`) that is linearizable, the verdict is `Ok`: no panic, and `true`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Defs
public import Proof.github_com.anishathalye.porcupine.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory EtcdGrove.etcd_txnlin

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev checkCacheLin.spec : Prop :=
  ∀ (osl : GoSlice) (hs : List Operation) (L : List (OpV × (InM × OutM))),
  HistOk hs → Linearizable (linkvtxnS (GF := GF) L).M (histOf hs) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      osl ↦*□ hs ∗ opsIoOk (linkvtxnS (GF := GF) L) hs }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checkCacheLin)) (Val #osl))
  {{ (b : Bool), RET #b; ⌜b = true⌝ }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
