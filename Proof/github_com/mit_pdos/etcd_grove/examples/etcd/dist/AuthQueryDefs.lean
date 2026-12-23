/-
**The `Auth_<Q>_dist` specs' vocabulary, for the five auth queries** (#102 item 5, 2026-12-22): the response an
`*authClient`'s query returns (`authReplyAt`) and what it says of the cluster's auth state (`authAnsweredD`).
Definitions only. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthViewDist
public import Proof.go_etcd_io.etcd.server.v3.auth.AuthQuery

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authd

open Iris Iris.BI Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A permission of a `RoleGet`'s response**, read-only: its type, key and range end. -/
def permReplyAt (p : Loc) (w : auth.PermW) : IProp GF :=
  iprop(∃ k e : GoSlice,
    structFieldRef authpb.Permission go!"PermType" p ↦□ w.ty ∗
    structFieldRef authpb.Permission go!"Key" p ↦□ k ∗ k ↦*□ w.key ∗
    structFieldRef authpb.Permission go!"RangeEnd" p ↦□ e ∗ e ↦*□ w.rangeEnd)

/-- **The response `resp` of the query `q` holds the answer `a`** (read-only, as every decoded
response's fields). Nothing of its `Header` (the member and the KV revision, which every etcd response carries). -/
def authReplyAt (resp : Loc) : (q : auth.AuthQuery) → q.Ans → IProp GF
  | .userGet _, roles => iprop(∃ sl : GoSlice,
      structFieldRef etcdserverpb.AuthUserGetResponse go!"Roles" resp ↦□ sl ∗ sl ↦*□ roles)
  | .userList, names => iprop(∃ sl : GoSlice,
      structFieldRef etcdserverpb.AuthUserListResponse go!"Users" resp ↦□ sl ∗ sl ↦*□ names)
  | .roleGet _, ps => iprop(∃ (sl : GoSlice) (pl : List Loc),
      structFieldRef etcdserverpb.AuthRoleGetResponse go!"Perm" resp ↦□ sl ∗ sl ↦*□ pl ∗
      ⌜pl.length = ps.length⌝ ∗ [∗list] x ∈ pl.zip ps, permReplyAt x.1 x.2)
  | .roleList, names => iprop(∃ sl : GoSlice,
      structFieldRef etcdserverpb.AuthRoleListResponse go!"Roles" resp ↦□ sl ∗ sl ↦*□ names)
  | .authStatus, a => iprop(
      structFieldRef etcdserverpb.AuthStatusResponse go!"Enabled" resp ↦□ a.1 ∗
      structFieldRef etcdserverpb.AuthStatusResponse go!"AuthRevision" resp ↦□ a.2)

/-- **What a query's answer `a` tells a caller with the lower bound `L₀`** (persistent): member `mid` of the endpoints
served it; at a requested prefix `L` extending the caller's `L₀`, `a` is the answer of the auth state `L` reaches, to a
user the caller's principal `P` may be bound to (`authQueryAns`, `userOk`). So it is linearizable: no older than what the
caller knew at the call (`L₀`), no newer than the log at the return (`L` is a prefix of it, a lower bound for the next
call). No member's own state is named: a member that lags answers when it has applied the query's entry. -/
def authAnsweredD [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (P : Option GoString) (q : auth.AuthQuery) (a : q.Ans) (L₀ : List EntryModel) : IProp GF :=
  iprop(∃ (mid : w64) (user : GoString) (L : List EntryModel),
    servedBy eps Γ mid ∗ srvReqLogLb γR L ∗
    ⌜L₀ <+: L ∧ userOk P user ∧ auth.authQueryAns (kvAuth Γ.kv L) user q a⌝)

instance permReplyAt_persistent (p : Loc) (w : auth.PermW) : Persistent (permReplyAt (GF := GF) p w) := by
  unfold permReplyAt; infer_instance

instance authReplyAt_persistent (resp : Loc) (q : auth.AuthQuery) (a : q.Ans) :
    Persistent (authReplyAt (GF := GF) resp q a) := by
  cases q <;> unfold authReplyAt <;> infer_instance

instance authAnsweredD_persistent [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (P : Option GoString) (q : auth.AuthQuery) (a : q.Ans) (L₀ : List EntryModel) :
    Persistent (authAnsweredD (GF := GF) eps Γ γR P q a L₀) := by
  unfold authAnsweredD servedBy; infer_instance

open Iris.ProofMode in
/-- **What a caller reads off an answer**: a requested prefix above its `L₀` at whose auth state it is the answer. -/
theorem authAnsweredD_elim [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (P : Option GoString) (q : auth.AuthQuery) (a : q.Ans) (L₀ : List EntryModel) :
    authAnsweredD (GF := GF) eps Γ γR P q a L₀ ⊢ ∃ (user : GoString) (L : List EntryModel), srvReqLogLb γR L ∗
      ⌜L₀ <+: L ∧ userOk P user ∧ auth.authQueryAns (kvAuth Γ.kv L) user q a⌝ := by
  unfold authAnsweredD
  iintro ⟨%mid, %user, %L, -, HL, %h⟩
  iexists user, L
  iframe HL
  ipureintro; exact h

end defs

end authd
end etcd_dist
end EtcdGrove
end Perennial
