/-
**A decoded reply of an auth query is the client's view of its answer** (#102 item 5, 2026-12-22): what
`authClient.<M>.spec` returns of a reply (`InvAuthQuery.lean`'s `recv`, at the wire content `c`) gives `authReplyAt` at
the answer `c` carries, the form of the `Auth_<M>_dist` specs. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthQueryDefs
public import Proof.go_etcd_io.etcd.client.v3.InvAuthQuery

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authd

open Iris Iris.BI Iris.ProofMode Net client EtcdPb go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- A permission's wire content, as the auth model's. -/
@[reducible] def permWOf (k : PermC) : auth.PermW := ⟨k.permType, k.key, k.rangeEnd⟩

theorem authReplyAt_userGet (resp : Loc) (name : GoString) (c : AuthUserGetRespC) :
    (pbAuthUserGetResponse (GF := GF)).recv resp c ⊢ authReplyAt resp (.userGet name) c.roles := by
  show authUserGetRespRd resp c ⊢ _
  unfold authUserGetRespRd authReplyAt
  iintro ⟨-, H⟩; iexact H

theorem authReplyAt_userList (resp : Loc) (c : AuthUserListRespC) :
    (pbAuthUserListResponse (GF := GF)).recv resp c ⊢ authReplyAt resp .userList c.users := by
  show authUserListRespRd resp c ⊢ _
  unfold authUserListRespRd authReplyAt
  iintro ⟨-, H⟩; iexact H

theorem authReplyAt_roleList (resp : Loc) (c : AuthRoleListRespC) :
    (pbAuthRoleListResponse (GF := GF)).recv resp c ⊢ authReplyAt resp .roleList c.roles := by
  show authRoleListRespRd resp c ⊢ _
  unfold authRoleListRespRd authReplyAt
  iintro ⟨-, H⟩; iexact H

theorem authReplyAt_authStatus (resp : Loc) (c : AuthStatusRespC) :
    (pbAuthStatusResponse (GF := GF)).recv resp c ⊢ authReplyAt resp .authStatus (c.enabled, c.authRevision) := by
  show authStatusRespRd resp c ⊢ _
  unfold authStatusRespRd authReplyAt
  iintro ⟨-, H⟩; iexact H

theorem permsReply_zip : ∀ (ks : List PermC) (ps : List Loc),
    ([∗list] k;x ∈ ks;ps, authRolePermRd (GF := GF) x k) ⊢
      [∗list] x ∈ ps.zip (ks.map permWOf), permReplyAt (GF := GF) x.1 x.2
  | [], ps => by
    cases ps with
    | nil => iintro -; simp only [List.map_nil, List.zip_nil_left]; iapply BigSepL.bigSepL_nil.2; itrivial
    | cons p ps => iintro H; ihave %h := BigSepL2.bigSepL2_length $$ H; cases h
  | k :: ks, ps => by
    cases ps with
    | nil => iintro H; ihave %h := BigSepL2.bigSepL2_length $$ H; cases h
    | cons p ps =>
      simp only [List.map_cons, List.zip_cons_cons]
      refine BigSepL2.bigSepL2_cons.1.trans (.trans ?_ BigSepL.bigSepL_cons.2)
      exact sep_mono .rfl (permsReply_zip ks ps)

theorem authReplyAt_roleGet (resp : Loc) (role : GoString) (c : AuthRoleGetRespC) :
    (pbAuthRoleGetResponse (GF := GF)).recv resp c ⊢ authReplyAt resp (.roleGet role) (c.perm.map permWOf) := by
  show authRoleGetRespRd resp c ⊢ _
  unfold authRoleGetRespRd authReplyAt
  iintro ⟨-, %sl, %ps, HF, Hsl, Hps⟩
  iexists sl, ps
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hps
  iframe HF Hsl
  isplitr
  · ipureintro; rw [List.length_map]; exact Hl.symm
  iapply permsReply_zip; iexact Hps

end defs

end authd
end etcd_dist
end EtcdGrove
end Perennial
