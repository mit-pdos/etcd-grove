/- Lean-first (no Rocq counterpart).

`collectPrev(wch, upTo)` (`examples/etcd/dist/client/watch.go`; #101 item 11): `etcdstart.Collect`
(copied) that also returns each event's previous key-value (its `PrevKv` pointer, `nil` if the response
has none). The triple is `etcdstart.Collect.spec`'s with the per-event fact `F` taking the event's
`PrevKv` pointer as well: it reads a client watch channel whose responses say the caller's `Ok`
(`isRespChan`; the consumer at its position `c0`) until an event at `upTo` or above; with `true`, the
events read, in order, and their pointers, one per event, each pair meeting `F` at its position, the
last event at `upTo` or above (none read only at `upTo = 0`).

What a response says is the caller's (`Hresp`, from its persistent resources `A`): the relation `I` it
keeps between the events read and the consumer's cursor, the response's events' `PrevKv` fields
(`eventsPkAt`), and each event's `F` (`evWev`, at its position among those read, with its pointer); its
close error, if any, is one grpc's `status` accepts (`Hce`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.RespChan
public import Proof.go_etcd_io.etcd.client.v3.WatchStateDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver etcdstart

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev collectPrev.spec : Prop :=
  ∀ (Ok : RespOk GF) (I : Nat → w64 → Prop)
    (F : Nat → wev → Loc → IProp GF) (A : IProp GF) (wch : Loc) (γ : EtcdWatchNames) (upTo c0 : w64),
  I 0 c0 →
  (∀ (c c' : w64) (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel),
    Persistent (Ok c c' v r)) →
  (∀ (c c' : w64) (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel),
    Ok c c' v r ⊢ go_etcd_io.etcd.cache.v3.statusErrOk v.closeErr') →
  (∀ (n : Nat) (c c' : w64) (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel),
    ¬ watchErr v → I n c →
    ⊢ □ A -∗ Ok c c' v r ={⊤}=∗
      ⌜I (n + r.events.length) c'⌝ ∗ eventsPkAt v.Events' r.events ∗
      □ ∀ (j : Nat) (e : EvModel), ⌜r.events[j]? = some e⌝ -∗
        ∃ kvv : EtcdKv, kvValAt e.kv kvv ∗ F (n + j) (evWev e kvv.value) e.prevKv) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isRespChan wch γ Ok ∗ etcdWatchConsumer γ 0 c0 ∗ □ A }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.collectPrev)) (Val #wch))
      (Val #upTo))
  {{ (sl psl : GoSlice) (ok : Bool), RET (PairV (PairV #sl #psl) #ok);
      ⌜ok = true⌝ -∗ ∃ (evs : List wev) (ps : List Loc), sl ↦* evs ∗ psl ↦* ps ∗
        ⌜ps.length = evs.length⌝ ∗
        ⌜upTo = W64 0 ∨ ∃ e, evs.getLast? = some e ∧ sint.Z upTo ≤ sint.Z e.Rev'⌝ ∗
        □ ∀ (i : Nat) (e : wev) (p : Loc), ⌜evs[i]? = some e⌝ -∗ ⌜ps[i]? = some p⌝ -∗ F i e p }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
