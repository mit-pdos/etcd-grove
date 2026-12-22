/- Lean-first (no Rocq counterpart).

`callRange(cli, key, end, o)` (txnwork.go): a range of `key` (or of `[key, end)`, or from `key` on) with
the options `o` (`rangeOpts(end, o)`: sorted, limited, keys only; options `Gen` draws, `optOkG`; a key
that is not empty) through a KV client of `γ` (`kvCli`, with the sort enumerations' names the client's
gets check, `sortNamesOk`), in a context with the request timeout, with the caller's read update of `γ`'s
state (`□`: a linearizable read may fire it more than once; or none, `Q` trivial): an unknown outcome's
output (`errOutM`), or, for a state `σ` the read is answered at (`□ Q σ`), an output that is, on a store
of workload keys (`GoodSt`), the Go model's output of the range at `σ` up to `outEqual` (`rangeMatch`:
etcd orders ties of a sort any way; `range_refine`). The request fits a gRPC message (`opSizeOk`).
Written 2026-12-06 (kvscw, #84).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.RangeRefine
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CallDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- See the file header. -/
abbrev callRange.spec : Prop :=
  ∀ (cl api : Loc) (γ : KVNames) (key e : GoString) (o : ROpt) (Q : KVState → IProp GF),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  key ≠ [] → optOkG o → opSizeOk (opGetModel key (rangeOptsM e o)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvCli cl api γ ∗
      sortNamesOk ∗
      □ (⌜Q = fun _ => iprop(True)⌝ ∨
        AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>)) }}
    (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.callRange))
      (Val #cl)) (Val #key)) (Val #e)) (Val #o))
  {{ (y : Output), RET #y; levelTok 0 ∗ (⌜y = errOutput⌝ ∨
      ∃ (σ : KVState) (ym : OutM), □ Q σ ∗ outOwn y ym ∗
        ⌜(ym.res = [] ∧ ym.prev = []) ∧ (GoodSt (gstOf σ) → outEqualL (rangeInM key e o) [] ym
          (mrunL (rangeInM key e o) (gstOf σ)).2.1 = true)⌝) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
