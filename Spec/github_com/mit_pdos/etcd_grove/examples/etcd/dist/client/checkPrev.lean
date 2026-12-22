/- Lean-first (no Rocq counterpart).

`checkPrev(evs, prevs)` (`examples/etcd/dist/client/watch.go`; #101 item 11): panics unless every
previous key-value the watch reported (`prevs[i]`, of the event `evs[i]`) is its key's whole key-value
at the revision before the event, as the events before it make it (`putsRec`: the last put's value and
revision, the first one's revision as the create revision, their number as the version, no lease; a
key's first put has none); a `nil` one is allowed.

**The triple:** from the package's `isPkgInit`, the events `evs` and the pointers `ps` (read-only, as
many pointers as events), each non-nil `ps[i]` a `*KeyValue` holding the record `putsRec` gives the key
of `evs[i]` after `evs.take i` (none a key's first put, `putsRec ... = some r`), `checkPrev` returns.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WatchPrevDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI go_etcd_io.etcd.cache.v3 etcdstart

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- See the file header. -/
abbrev checkPrev.spec : Prop :=
  ∀ (esl psl : GoSlice) (evs : List wev) (ps : List Loc),
  ps.length = evs.length →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      esl ↦*□ evs ∗ psl ↦*□ ps ∗
      □ ∀ (i : Nat) (e : wev) (p : Loc), ⌜evs[i]? = some e⌝ -∗ ⌜ps[i]? = some p⌝ -∗ ⌜p ≠ null⌝ -∗
        ∃ r : KVRec, ⌜putsRec e.Key' (evs.take i) = some r⌝ ∗ kvValAt p (r.toKv e.Key') }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checkPrev)) (Val #esl))
      (Val #psl))
  {{ RET #(); True }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
