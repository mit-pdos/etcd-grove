/-
`getRemotePeerURLs(cl, local)` (`cluster_util.go:129-140` at the etcd pin): the peer URLs of the cluster's
members not named `local`, sorted (#85 imb leg, 2026-12-04, `notes/bootstrap-imb-leg.md` P1;
`isMemberBootstrapped`'s first callee, on the cluster `bootstrapNewClusterNoWAL` has not yet shared).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RemotePeers

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`getRemotePeerURLs(cl, name)`** of a cluster not yet shared (its mutex owned and unlocked, its
members map at some fraction, at most `2^62` members and `2^62` peer URLs of the members not named
`name`: `sort.Sort`'s and `sort.Strings`' bounds): a fresh slice of the peer URLs of the members not
named `name`, each member's once (`remotePeerURLsOf` of an enumeration of the map, `memVals`), sorted
(Go's byte-wise string order); the mutex unlocked again and the members map given back. -/
abbrev getRemotePeerURLs.spec : Prop :=
  ∀ (cl : Loc) (name : GoString) (q : Qp) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM),
  GMap.size ms ≤ 2 ^ 62 →
  (∀ vs, membership.memVals mem vs → (remotePeerURLsOf vs name).length ≤ 2 ^ 62) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      membership.rcMutexAddr cl ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
      membership.memAt cl q ms mem }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.getRemotePeerURLs)) (Val #cl)) (Val #name))
  {{ (sl : GoSlice), RET #sl; membership.rcMutexAddr cl ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
      membership.memAt cl q ms mem ∗
      ∃ (vs : List apply.MemberM) (us : List GoString), sl ↦* us ∗
        ⌜membership.memVals mem vs ∧ us.Perm (remotePeerURLsOf vs name) ∧
          ∀ (i j : Nat) (ui uj : GoString), us[i]? = some ui → us[j]? = some uj → i < j →
            go.GoStringLe ui uj⌝ }}

end spec

end EtcdGrove
end Perennial
