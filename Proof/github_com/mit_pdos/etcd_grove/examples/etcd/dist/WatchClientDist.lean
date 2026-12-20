/- Lean-first (no Rocq counterpart).

# What the clientv3 watch contracts across machines take of the client (`notes/etcd-dist-plan.md` §22.3)

`watchClientAt cl w eps V Γ`: `New`'s client `cl` of the endpoints `eps` (no proxy dial path), its `Watcher`
field the `*watcher` `w`, every endpoint serving a member of the cluster view `Γ` (`membersAt`).
`kvClientAt`'s counterpart for the `Watcher` field (`KVClientDist.lean`); the precondition the interim watch
contracts (`Watch_dist`, `RequestProgress_dist`: `WatchDist.lean`) share. `watchClient_of_new` builds it
from `New`'s result, as `kvClient_of_new` builds `kvClientAt`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S2Interim
public import Proof.go_etcd_io.etcd.client.v3.InvClientNewResult
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net client

section watch
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **What the watch contracts across machines take of the client** (persistent; see the file header):
`New`'s client `cl` of the endpoints `eps` (no proxy dial path), its `Watcher` field the `*watcher` `w`
(the one `isNewClient` names: the field is read-only, so `w` is unique), every endpoint serving a member
of the cluster view `Γ`. The watcher is over `New`'s environment restricted to the dialed endpoints
(`V.atEps eps`, `isNewClient`); the contracts' posts read nothing of it (`notes/etcd-dist-plan.md` §25). -/
def watchClientAt [π : NetProtoGS] (cl w : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) :
    IProp GF :=
  iprop(isNewClient cl eps V ∗ clientNoProxy cl ∗
    clientF cl go!"Watcher" ↦□ GoInterface.ok (watcherIfaceOf w) ∗
    membersAt (Gg := hG.goose_globalGS) eps Γ)

instance watchClientAt_persistent [π : NetProtoGS] (cl w : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) : Persistent (watchClientAt cl w eps V Γ) := by
  unfold watchClientAt; infer_instance

/-- **`New`'s client of endpoints serving the view, with no proxy dial path, is a watch client of it**:
`isNewClient` names its `Watcher` field's `*watcher`. -/
theorem watchClient_of_new [π : NetProtoGS] (cl : Loc) (eps : List GoString) (V : WEnv GF)
    (Γ : DistView) :
    isNewClient cl eps V ∗ clientNoProxy cl ∗ membersAt (Gg := hG.goose_globalGS) eps Γ ⊢
      ∃ w : Loc, watchClientAt cl w eps V Γ := by
  iintro ⟨#Hcl, #Hnp, #Hms⟩
  ihave #Hcl' := Hcl
  iunfold isNewClient at Hcl'
  icases Hcl' with ⟨-, -, -, ⟨%w, %conn, %wc, %lg, %ics, #Hwf, -⟩, -⟩
  iexists w
  iunfold watchClientAt
  iframe #

/-- **The table facts of a client of `Watch_dist`** (#98 WatchOn W3, 2026-12-19): no binding and no server fact read,
a create's bound `0` (the auth-off entry's `watchUpV`; at an auth-on member, `authPubLbM_zero`). -/
def tblZero : WTbl GF := ⟨fun _ _ => iprop(True), fun _ _ => iprop(True), fun b => iprop(⌜b = 0⌝)⟩

/-- **The watcher environment of a client of the service table** (#92 watchdist S3, R1): the endpoints `eps` as
its members, each known only through its table entry (`tbl`), at the view's KV names; member `0`'s (every member's)
server a stand-in whose auth tag is `t` (`rowSrc`: `Watch_dist`'s caller allocates `auth.modeTag t .off`, so that the
row holds of any caller, G3 (i)); the prefix not empty. `V0` gives the fields no fact reads (`ics`, `conn`, `wc`, `lg`
are `New`'s, `isNewClient`; `WM`, `WL`, `W`, `memW` are read only of an in-process member); (#98 WatchOn W3) the table
facts trivial, a create's bound `0` (`tblZero`; an auth-on client's row sets its own, `{ tableWEnv .. with T := .. }`). -/
def tableWEnv (Γ : DistView) (eps : List GoString) (t : GName) (V0 : WEnv GF) : WEnv GF :=
  { V0 with
    R := { V0.R with tag := t }
    addr := eps.headD []
    pfx := [W8 0]
    mem := fun i => (eps.getD i [], { V0.R with tag := t })
    nm := eps.length
    kv := Γ.kv
    tbl := true
    T := tblZero }

/-- The table environment's members are the endpoints. -/
theorem tableWEnv_addrs (Γ : DistView) (eps : List GoString) (t : GName) (V0 : WEnv GF) :
    (tableWEnv (GF := GF) Γ eps t V0).addrs = eps := by
  unfold WEnv.addrs tableWEnv
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

end watch

end etcd_dist
end EtcdGrove
end Perennial

end
