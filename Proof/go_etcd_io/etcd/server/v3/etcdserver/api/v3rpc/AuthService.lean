/-
**etcd's specs of the Auth service's admin methods** (the auth plan's E3za, 2026-10-27): the specs
the server registers for `UserAdd`, `UserGrantRole`, `RoleAdd`, `RoleGrantPermission` and
`AuthEnable` (`GrpcSpec`s over the client's wire models, `client/v3/InvAuthConn.lean`), what a run
holds (`authSlot`), and what the server's answers give of them. Lean-first (no Rocq counterpart);
the design is in `notes/decisions.md`, "E3za of the auth plan".

**A reply** (`adminReplied s E ρ tok rq Q`, persistent): the request `rq` the client asked for (at
some header, its wire form `rq'`) was applied at the committed prefix `L` before its entry, its
admin step succeeding there (`adminDoneM`), the auth state after it published (`pubAfterM`), its
step determinate there and, if its entry is recorded in the auth history, the result `Q` of the
client's update (`adminQh`), the header bound to the call's token `tok` (`hdrBoundT`): what
`raftRequest.spec` with auth on answers on success (`adminOutOn`), less the response's memory and the
store's certificates. For `UserAdd`, some model of the request with the name asked for, the
password choice `false` (the client sends no options) and a password that cannot fail
(`userAddReplied`).

**The specs** (metadata-indexed: the auth-mode merge's 5b, 2026-10-29) ask the client for its
update of the auth history (`histAu`, at the header bound to the attempt's token; for `UserAdd`,
at every model of the request), the names' bound the server's admission needs (`maxKeySize`), and
the caller's postcondition from the reply. The server holds the rest: per run
its slot (`authSlot`: a reader slot of `s.leadTimeMu` and the apply environment's `E.RD`, both
back on every answer), the id budget and the index certificate (minted, `idxCert_nil`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthConn
public import Proof.go_etcd_io.etcd.client.v3.InvAuthAdmin
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__UserChangePassword
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AdminOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvAuthServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKVOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.PropNoRefusal

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **What a run of an Auth admin method holds** (see the file header). -/
def authSlot (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(srvLeadTimeReader s ∗ E.RD)

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **What a successful admin call of `rq` tells the client** (persistent; see the file
header). -/
def adminReplied (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (rq' : apply.IRRModel) (L : List EntryModel),
    ⌜rq' = apply.withHeader rq hm ∧ adminDoneM true ρ.kv rq' L⌝ ∗
    srvRLogLb ρ.raft L ∗ pubAfterM true E ρ rq' L ∗ adminQhL ρ.raft.raft.log ρ.kv rq Q L₀ hm L ∗
    hdrBoundT T E.authMode tok hm)

instance adminReplied_persistent (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (tok : Option GoString) (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    Persistent (adminReplied T E ρ tok rq Q L₀) := by
  unfold adminReplied adminQhL adminQh adminPropRes; infer_instance

/-- **What a successful `UserAdd` of `name` tells the client** (persistent; see the file
header). -/
def userAddReplied (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (name : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) : IProp GF :=
  iprop(∃ um : apply.UserAddModel, ⌜um.name = name ∧ um.noPassword = false ∧ um.pwSure⌝ ∗
    adminReplied T E ρ tok (irrUserAdd um) Q L₀)

instance userAddReplied_persistent (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames)
    (tok : Option GoString) (name : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    Persistent (userAddReplied T E ρ tok name Q L₀) := by
  unfold userAddReplied; infer_instance

/-- **A client's update of the auth history by `rq`, at the token `tok`** (5b; ordinary since #101 item 6,
2026-12-21: `histAu1`, fired at most once, where until then the persistent `histAu`; a persistent one gives it,
`authHistAuT_intro`): `histAu1` at a binding `G` the header's binding to `tok` (`hdrBoundT`) converts to (`grantConv`, #92
7730059901: an auth-on bridge's view binding; `G := hdrBoundT …`, `authHistAuT_intro`, is today's form). -/
def authHistAuT (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) : IProp GF :=
  iprop(∃ G : apply.HeaderModel → IProp GF, grantConv (hdrBoundT T E.authMode tok) G ∗ histAu1 ρ.raft ρ.kv G rq Q)

/-- **`authHistAuT` for any of the requests `rq m` a handler may propose** (`C`; `UserAdd`'s and
`UserChangePassword`'s, whose model has the hash the handler computes; #101 item 6, 2026-12-22): the header's binding
`G` is chosen once for all of them, so that the unspent update can be given back (`adminHistAuF_restore`). -/
def authHistAuTF {M : Type} (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (C : M → Prop) (rq : M → apply.IRRModel) (Q : List auth.AuthState → IProp GF) : IProp GF :=
  iprop(∃ G : apply.HeaderModel → IProp GF, grantConv (hdrBoundT T E.authMode tok) G ∗
    ∀ m : M, ⌜C m⌝ → histAu1 ρ.raft ρ.kv G (rq m) Q)

/-- **A client's resource `U` is its update of the auth history by `rq`, at the token `tok`** (persistent; #101 item
6, 2026-12-22): `U` gives `histAu1`, fired at most once, at a binding `G` the header's binding to `tok` (`hdrBoundT`)
converts to. The update stays the caller's own `U`, so that it is given back as such after a refusal
(`adminErrBack`). `G` is outside the wand: the server converts the header's binding (`grantConv`) before the commit
and takes the update out of `U` at it, so a `G` known only once `U` is given up could not be converted in time. -/
def authHistAuR (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (U : IProp GF) : IProp GF :=
  iprop(∃ G : apply.HeaderModel → IProp GF, grantConv (hdrBoundT T E.authMode tok) G ∗
    □ (U -∗ histAu1 ρ.raft ρ.kv G rq Q))

/-- **`authHistAuR` for any of the requests `rq m` a handler may propose** (`C`; `UserAdd`'s and
`UserChangePassword`'s, whose model has the hash the handler computes). `G` is outside the wand, as `authHistAuR`'s,
and chosen once for all of them: the unspent `U` does not depend on the request proposed. -/
def authHistAuRF {M : Type} (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (C : M → Prop) (rq : M → apply.IRRModel) (Q : List auth.AuthState → IProp GF) (U : IProp GF) : IProp GF :=
  iprop(∃ G : apply.HeaderModel → IProp GF, grantConv (hdrBoundT T E.authMode tok) G ∗
    □ (U -∗ ∀ m : M, ⌜C m⌝ → histAu1 ρ.raft ρ.kv G (rq m) Q))

instance authHistAuR_persistent (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (U : IProp GF) :
    Persistent (authHistAuR T E ρ tok rq Q U) := by
  unfold authHistAuR; infer_instance

instance authHistAuRF_persistent {M : Type} (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (tok : Option GoString) (C : M → Prop) (rq : M → apply.IRRModel) (Q : List auth.AuthState → IProp GF)
    (U : IProp GF) : Persistent (authHistAuRF T E ρ tok C rq Q U) := by
  unfold authHistAuRF; infer_instance

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]


end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of `Auth.UserAdd`** (see the file header). As `etcdRoleAddSpecW`: the caller's update as its
own `U`, giving it for every request the handler may propose, back unspent after a refusal (`adminErrBack`; #101 item 6, 2026-12-22). -/
def etcdUserAddSpecW (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcMd → UserAddW → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (m : UserAddW) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      ⌜m.name.length ≤ backend.maxKeySize⌝ ∗ srvReqLogLb ρ.raft L₀ ∗
      U ∗ authHistAuRF T E ρ (auth.mdTokenOf md)
        (fun um : apply.UserAddModel => um.name = m.name ∧ um.noPassword = false ∧ um.pwSure) irrUserAdd Q U ∗
      ((userAddReplied T E ρ (auth.mdTokenOf md) m.name Q L₀ -∗ Φ ()) ∧ adminErrBack U Ψe))

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]


/-- **`etcdUserAddSpecW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec
is `etcdUserAddSpecW`, over the models alone, what a service table holds; this is its form at the
message types). -/
def etcdUserAddSpec (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcSpecMd (GF := GF) pbAuthUserAddRequest pbAuthUserAddResponse :=
  etcdUserAddSpecW T E ρ

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of `Auth.UserGrantRole`** (see the file header). As `etcdRoleAddSpecW`: the caller's update as its
own `U`, back unspent after a refusal (`adminErrBack`; #101 item 6, 2026-12-22). -/
def etcdUserGrantRoleSpecW (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcMd → GoString × GoString → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (ur : GoString × GoString) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      ⌜ur.1.length ≤ backend.maxKeySize⌝ ∗ srvReqLogLb ρ.raft L₀ ∗
      U ∗ authHistAuR T E ρ (auth.mdTokenOf md) (irrUserGrantRole ur.1 ur.2) Q U ∗
      ((adminReplied T E ρ (auth.mdTokenOf md) (irrUserGrantRole ur.1 ur.2) Q L₀ -∗ Φ ()) ∧
        adminErrBack U Ψe))

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]


/-- **`etcdUserGrantRoleSpecW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the
spec is `etcdUserGrantRoleSpecW`, over the models alone, what a service table holds; this is its
form at the message types). -/
def etcdUserGrantRoleSpec (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcSpecMd (GF := GF) pbAuthUserGrantRoleRequest pbAuthUserGrantRoleResponse :=
  etcdUserGrantRoleSpecW T E ρ

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of `Auth.RoleAdd`** (see the file header). The caller gives its fire-once update as a resource `U`
of its own (`authHistAuR`) and gets one of two outcomes (`∧`): the reply, or an error, with `U` back unspent if the
error's description is a refusal (`adminErrBack`; #101 item 6, 2026-12-22). -/
def etcdRoleAddSpecW (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcMd → GoString → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (name : GoString) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      ⌜name.length ≤ backend.maxKeySize⌝ ∗ srvReqLogLb ρ.raft L₀ ∗
      U ∗ authHistAuR T E ρ (auth.mdTokenOf md) (irrRoleAdd name) Q U ∗
      ((adminReplied T E ρ (auth.mdTokenOf md) (irrRoleAdd name) Q L₀ -∗ Φ ()) ∧ adminErrBack U Ψe))

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]


/-- **`etcdRoleAddSpecW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the spec
is `etcdRoleAddSpecW`, over the models alone, what a service table holds; this is its form at the
message types). -/
def etcdRoleAddSpec (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcSpecMd (GF := GF) pbAuthRoleAddRequest pbAuthRoleAddResponse :=
  etcdRoleAddSpecW T E ρ

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of `Auth.RoleGrantPermission`** (see the file header). As `etcdRoleAddSpecW`: the caller's update as its
own `U`, back unspent after a refusal (`adminErrBack`; #101 item 6, 2026-12-22). -/
def etcdRoleGrantPermissionSpecW (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcMd → GoString × auth.PermW → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (nw : GoString × auth.PermW) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      ⌜nw.1.length ≤ backend.maxKeySize⌝ ∗ srvReqLogLb ρ.raft L₀ ∗
      U ∗ authHistAuR T E ρ (auth.mdTokenOf md) (irrRoleGrantPermission nw.1 (some nw.2)) Q U ∗
      ((adminReplied T E ρ (auth.mdTokenOf md) (irrRoleGrantPermission nw.1 (some nw.2)) Q L₀ -∗ Φ ()) ∧
        adminErrBack U Ψe))

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]


/-- **`etcdRoleGrantPermissionSpecW` at the messages' models** (S2, heap-free vocabulary,
2026-11-23: the spec is `etcdRoleGrantPermissionSpecW`, over the models alone, what a service table
holds; this is its form at the message types). -/
def etcdRoleGrantPermissionSpec (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcSpecMd (GF := GF) pbAuthRoleGrantPermissionRequest pbAuthRoleGrantPermissionResponse :=
  etcdRoleGrantPermissionSpecW T E ρ

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of `Auth.AuthEnable`** (see the file header). As `etcdRoleAddSpecW`: the caller's update as its
own `U`, back unspent after a refusal (`adminErrBack`; #101 item 6, 2026-12-22). -/
def etcdAuthEnableSpecW (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcMd → Unit → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (_ : Unit) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      srvReqLogLb ρ.raft L₀ ∗
      U ∗ authHistAuR T E ρ (auth.mdTokenOf md) irrAuthEnable Q U ∗
      ((adminReplied T E ρ (auth.mdTokenOf md) irrAuthEnable Q L₀ -∗ Φ ()) ∧
        adminErrBack U Ψe))

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]


/-- **`etcdAuthEnableSpecW` at the messages' models** (S2, heap-free vocabulary, 2026-11-23: the
spec is `etcdAuthEnableSpecW`, over the models alone, what a service table holds; this is its form
at the message types). -/
def etcdAuthEnableSpec (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcSpecMd (GF := GF) pbAuthEnableRequest pbAuthEnableResponse :=
  etcdAuthEnableSpecW T E ρ

end defs

/-! ## #101 item 6: the six further admin methods (the `authAdmin` workload)

As `RoleAdd`'s, at the descriptor-backed models (`client/v3/InvAuthAdmin.lean`): the request's model its wire
content, the reply's its content, of which the caller is told nothing (any `c`). `UserChangePassword` is
`UserAdd`'s shape: the update for every request the handler may propose (`changePwProposed`), the reply for one. -/

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of `Auth.AuthDisable`** (#101 item 6; as `etcdRoleAddSpecW`, at the request's wire content `m`): the
caller's update of the auth history by the request, as its own `U`; on success, any reply content `c`, told the reply
(`adminReplied`); on an error, `U` back unspent if the description is a refusal (`adminErrBack`). -/
def etcdAuthDisableSpecW (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcMd → EtcdPb.AuthDisableReqC → (EtcdPb.AuthDisableRespC → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (_m : EtcdPb.AuthDisableReqC) (Φ : EtcdPb.AuthDisableRespC → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      srvReqLogLb ρ.raft L₀ ∗
      U ∗ authHistAuR T E ρ (auth.mdTokenOf md) irrAuthDisable Q U ∗
      ((∀ c : EtcdPb.AuthDisableRespC, adminReplied T E ρ (auth.mdTokenOf md) irrAuthDisable Q L₀ -∗ Φ c) ∧
        adminErrBack U Ψe))

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`etcdAuthDisableSpecW` at the messages' models** (#101 item 6). -/
def etcdAuthDisableSpec (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcSpecMd (GF := GF) pbAuthDisableRequest pbAuthDisableResponse :=
  etcdAuthDisableSpecW T E ρ

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of `Auth.UserDelete`** (#101 item 6; as `etcdRoleAddSpecW`, at the request's wire content `m`): the
caller's update of the auth history by the request, as its own `U`; on success, any reply content `c`, told the reply
(`adminReplied`); on an error, `U` back unspent if the description is a refusal (`adminErrBack`). -/
def etcdUserDeleteSpecW (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcMd → EtcdPb.AuthUserDeleteReqC → (EtcdPb.AuthUserDeleteRespC → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (m : EtcdPb.AuthUserDeleteReqC) (Φ : EtcdPb.AuthUserDeleteRespC → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      srvReqLogLb ρ.raft L₀ ∗
      U ∗ authHistAuR T E ρ (auth.mdTokenOf md) (irrUserDelete m.name) Q U ∗
      ((∀ c : EtcdPb.AuthUserDeleteRespC, adminReplied T E ρ (auth.mdTokenOf md) (irrUserDelete m.name) Q L₀ -∗ Φ c) ∧
        adminErrBack U Ψe))

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`etcdUserDeleteSpecW` at the messages' models** (#101 item 6). -/
def etcdUserDeleteSpec (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcSpecMd (GF := GF) pbAuthUserDeleteRequest pbAuthUserDeleteResponse :=
  etcdUserDeleteSpecW T E ρ

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of `Auth.UserRevokeRole`** (#101 item 6; as `etcdRoleAddSpecW`, at the request's wire content `m`): the
caller's update of the auth history by the request, as its own `U`; on success, any reply content `c`, told the reply
(`adminReplied`); on an error, `U` back unspent if the description is a refusal (`adminErrBack`). -/
def etcdUserRevokeRoleSpecW (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcMd → EtcdPb.AuthUserRevokeRoleReqC → (EtcdPb.AuthUserRevokeRoleRespC → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (m : EtcdPb.AuthUserRevokeRoleReqC) (Φ : EtcdPb.AuthUserRevokeRoleRespC → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      srvReqLogLb ρ.raft L₀ ∗
      U ∗ authHistAuR T E ρ (auth.mdTokenOf md) (irrUserRevokeRole m.name m.role) Q U ∗
      ((∀ c : EtcdPb.AuthUserRevokeRoleRespC, adminReplied T E ρ (auth.mdTokenOf md) (irrUserRevokeRole m.name m.role) Q L₀ -∗ Φ c) ∧
        adminErrBack U Ψe))

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`etcdUserRevokeRoleSpecW` at the messages' models** (#101 item 6). -/
def etcdUserRevokeRoleSpec (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcSpecMd (GF := GF) pbAuthUserRevokeRoleRequest pbAuthUserRevokeRoleResponse :=
  etcdUserRevokeRoleSpecW T E ρ

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of `Auth.RoleRevokePermission`** (#101 item 6; as `etcdRoleAddSpecW`, at the request's wire content `m`): the
caller's update of the auth history by the request, as its own `U`; on success, any reply content `c`, told the reply
(`adminReplied`); on an error, `U` back unspent if the description is a refusal (`adminErrBack`). -/
def etcdRoleRevokePermissionSpecW (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcMd → EtcdPb.AuthRoleRevokePermissionReqC → (EtcdPb.AuthRoleRevokePermissionRespC → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (m : EtcdPb.AuthRoleRevokePermissionReqC) (Φ : EtcdPb.AuthRoleRevokePermissionRespC → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      srvReqLogLb ρ.raft L₀ ∗
      U ∗ authHistAuR T E ρ (auth.mdTokenOf md) (irrRoleRevokePermission m.role m.key m.rangeEnd) Q U ∗
      ((∀ c : EtcdPb.AuthRoleRevokePermissionRespC, adminReplied T E ρ (auth.mdTokenOf md) (irrRoleRevokePermission m.role m.key m.rangeEnd) Q L₀ -∗ Φ c) ∧
        adminErrBack U Ψe))

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`etcdRoleRevokePermissionSpecW` at the messages' models** (#101 item 6). -/
def etcdRoleRevokePermissionSpec (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcSpecMd (GF := GF) pbAuthRoleRevokePermissionRequest pbAuthRoleRevokePermissionResponse :=
  etcdRoleRevokePermissionSpecW T E ρ

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **etcd's spec of `Auth.RoleDelete`** (#101 item 6; as `etcdRoleAddSpecW`, at the request's wire content `m`): the
caller's update of the auth history by the request, as its own `U`; on success, any reply content `c`, told the reply
(`adminReplied`); on an error, `U` back unspent if the description is a refusal (`adminErrBack`). -/
def etcdRoleDeleteSpecW (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcMd → EtcdPb.AuthRoleDeleteReqC → (EtcdPb.AuthRoleDeleteRespC → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (m : EtcdPb.AuthRoleDeleteReqC) (Φ : EtcdPb.AuthRoleDeleteRespC → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      srvReqLogLb ρ.raft L₀ ∗
      U ∗ authHistAuR T E ρ (auth.mdTokenOf md) (irrRoleDelete m.role) Q U ∗
      ((∀ c : EtcdPb.AuthRoleDeleteRespC, adminReplied T E ρ (auth.mdTokenOf md) (irrRoleDelete m.role) Q L₀ -∗ Φ c) ∧
        adminErrBack U Ψe))

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`etcdRoleDeleteSpecW` at the messages' models** (#101 item 6). -/
def etcdRoleDeleteSpec (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcSpecMd (GF := GF) pbAuthRoleDeleteRequest pbAuthRoleDeleteResponse :=
  etcdRoleDeleteSpecW T E ρ

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **What a successful `UserChangePassword` of the wire request `m` tells the client** (persistent; #101 item 6, as
`userAddReplied`): the reply for some request the handler may have proposed (`changePwProposed`). -/
def changePwReplied (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (m : EtcdPb.AuthUserChangePasswordReqC) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    IProp GF :=
  iprop(∃ cm : apply.ChangePasswordModel, ⌜changePwProposed m.name m.password m.hashedPassword cm⌝ ∗
    adminReplied T E ρ tok (irrUserChangePassword cm) Q L₀)

/-- **etcd's spec of `Auth.UserChangePassword`** (#101 item 6; as `etcdUserAddSpecW`): the caller's update of
the auth history, as its own `U`, for every request the handler may propose from `m` (`changePwProposed`); on success,
any reply content `c`, told the reply (`changePwReplied`); on an error, `U` back unspent if the description is a
refusal (`adminErrBack`). -/
def etcdUserChangePasswordSpecW (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcMd → EtcdPb.AuthUserChangePasswordReqC → (EtcdPb.AuthUserChangePasswordRespC → IProp GF) →
      (GoString → IProp GF) → IProp GF :=
  fun md (m : EtcdPb.AuthUserChangePasswordReqC) (Φ : EtcdPb.AuthUserChangePasswordRespC → IProp GF)
      (Ψe : GoString → IProp GF) =>
    iprop(∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF),
      srvReqLogLb ρ.raft L₀ ∗
      U ∗ authHistAuRF T E ρ (auth.mdTokenOf md) (changePwProposed m.name m.password m.hashedPassword)
        irrUserChangePassword Q U ∗
      ((∀ c : EtcdPb.AuthUserChangePasswordRespC, changePwReplied T E ρ (auth.mdTokenOf md) m Q L₀ -∗ Φ c) ∧
        adminErrBack U Ψe))

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`etcdUserChangePasswordSpecW` at the messages' models** (#101 item 6). -/
def etcdUserChangePasswordSpec (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcSpecMd (GF := GF) pbAuthUserChangePasswordRequest pbAuthUserChangePasswordResponse :=
  etcdUserChangePasswordSpecW T E ρ

end defs


section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The server's update from the client's** at the call's token: the bound the server
stamps a header under (`hdrBoundM true`) is `hdrBoundT`'s (`hdrBoundM_tok`). -/
theorem adminHistAu_of_tok (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    srvReqLogLb ρ.raft L₀ ∗ authHistAuT (GF := GF) (srvTLSId s) E ρ tok rq Q ⊢
      adminHistAu s E ρ tok rq Q L₀ := by
  unfold authHistAuT adminHistAu
  iintro ⟨#HL₀, %G, #Hc, H⟩
  iframe HL₀
  iexists G
  iframe H
  iapply grantConv_pre _ _ G (fun hm => hdrBoundM_tok s E _ hm) $$ Hc

/-- `adminHistAu_of_tok` for any of the requests `rq m`. -/
theorem adminHistAuF_of_tok {M : Type} (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (C : M → Prop) (rq : M → apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    srvReqLogLb ρ.raft L₀ ∗ authHistAuTF (GF := GF) (srvTLSId s) E ρ tok C rq Q ⊢
      adminHistAuF s E ρ tok C rq Q L₀ := by
  unfold authHistAuTF adminHistAuF
  iintro ⟨#HL₀, %G, #Hc, H⟩
  isplitr
  · iexact HL₀
  iexists G
  isplitr
  · iapply grantConv_pre _ _ G (fun hm => hdrBoundM_tok s E _ hm) $$ Hc
  iexact H

/-- **Today's update is one** (`G := hdrBoundT …`; #92 7730059901). -/
theorem authHistAuT_intro (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    histAu ρ.raft ρ.kv (hdrBoundT T E.authMode tok) rq Q ⊢ authHistAuT (GF := GF) T E ρ tok rq Q := by
  unfold authHistAuT
  iintro #H
  iexists (hdrBoundT T E.authMode tok)
  isplitr
  · iapply grantConv_refl
  iapply histAu1_of_histAu $$ H

/-- **An update fired at most once is one** (`G := hdrBoundT …`; #101 item 6, 2026-12-21). -/
theorem authHistAuT_intro1 (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    histAu1 ρ.raft ρ.kv (hdrBoundT T E.authMode tok) rq Q ⊢ authHistAuT (GF := GF) T E ρ tok rq Q := by
  unfold authHistAuT
  iintro H
  iexists (hdrBoundT T E.authMode tok)
  iframe H
  iapply grantConv_refl

/-- **What the server's `raftRequest` asks of the client's update, from `authHistAuR`** (`authRaftOk_on`'s `hh`): held
as `U` with the caller's lower bound `L₀`, given back as such after an error. -/
theorem adminHistAuR_of_tok (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (U : IProp GF) :
    iprop(srvReqLogLb ρ.raft L₀ ∗ U ∗ authHistAuR (GF := GF) (srvTLSId s) E ρ tok rq Q U) ⊢
      adminHistAuR s E ρ tok rq Q L₀
        iprop(srvReqLogLb ρ.raft L₀ ∗ U ∗ authHistAuR (srvTLSId s) E ρ tok rq Q U) := by
  iintro ⟨#HL, HU, #HR⟩
  ihave HR' := HR
  iunfold authHistAuR at HR'
  icases HR' with ⟨%G, #Hc, #Hw⟩
  unfold adminHistAuR
  isplitr
  · iexact HL
  iexists G, U
  isplitr
  · iapply grantConv_pre _ _ G (fun hm => hdrBoundM_tok s E _ hm) $$ Hc
  iframe HU Hw
  iintro !> HU
  iframe HL HU HR

/-- `adminHistAuR_of_tok` at any of the requests `rq m`. -/
theorem adminHistAuRF_of_tok {M : Type} (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (C : M → Prop) (rq : M → apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (U : IProp GF) (m : M) (hm : C m) :
    iprop(srvReqLogLb ρ.raft L₀ ∗ U ∗ authHistAuRF (GF := GF) (srvTLSId s) E ρ tok C rq Q U) ⊢
      adminHistAuR s E ρ tok (rq m) Q L₀
        iprop(srvReqLogLb ρ.raft L₀ ∗ U ∗ authHistAuRF (srvTLSId s) E ρ tok C rq Q U) := by
  iintro ⟨#HL, HU, #HR⟩
  ihave HR' := HR
  iunfold authHistAuRF at HR'
  icases HR' with ⟨%G, #Hc, #Hw⟩
  unfold adminHistAuR
  isplitr
  · iexact HL
  iexists G, U
  isplitr
  · iapply grantConv_pre _ _ G (fun hm => hdrBoundM_tok s E _ hm) $$ Hc
  iframe HU
  isplitr
  · iintro !> HU
    iapply Hw $$ HU
    ipureintro; exact hm
  iintro !> HU
  iframe HL HU HR

/-- **A persistent update needs no resource** (`U := True`, `G := hdrBoundT …`). -/
theorem authHistAuR_intro (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    histAu ρ.raft ρ.kv (hdrBoundT T E.authMode tok) rq Q ⊢
      authHistAuR (GF := GF) T E ρ tok rq Q iprop(True) := by
  unfold authHistAuR
  iintro #H
  iexists (hdrBoundT T E.authMode tok)
  isplitr
  · iapply grantConv_refl
  iintro !> -
  iapply histAu1_of_histAu $$ H

/-- `authHistAuR_intro` for any of the requests `rq m`. -/
theorem authHistAuRF_intro {M : Type} (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (C : M → Prop) (rq : M → apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    □ (∀ m : M, ⌜C m⌝ → histAu ρ.raft ρ.kv (hdrBoundT T E.authMode tok) (rq m) Q) ⊢
      authHistAuRF (GF := GF) T E ρ tok C rq Q iprop(True) := by
  unfold authHistAuRF
  iintro #H
  iexists (hdrBoundT T E.authMode tok)
  isplitr
  · iapply grantConv_refl
  iintro !> - %m %hm
  iapply histAu1_of_histAu
  iapply H; ipureintro; exact hm

/-! ### An error's outcome: the run's slot, and the client's update unless no refusal (#101 item 6, 2026-12-22) -/

/-- **An error of an admin method, to its handler**: the run's resources `S` back, and either the error is no refusal
(`notDescIn refusalDescs`) or the client's resource `U` is back unspent. -/
def authErrU (S U : IProp GF) (err : GoInterface) : IProp GF :=
  iprop(S ∗ (go_etcd_io.etcd.cache.v3.notDescIn go_etcd_io.etcd.cache.v3.refusalDescs err ∨ ▷ U))

/-- **`authErrU`, or what the server answered** (`authErrSome`; the handler picks one). -/
def authErrUQ (Q : Loc → GoInterface → IProp GF) (S U : IProp GF) (err : GoInterface) : IProp GF :=
  iprop(authErrSome Q ∧ authErrU S U err)

/-- `authErrUQ` gives `authErrU` (`authWrapOutW_close`'s `hE`). -/
theorem authErrU_of_UQ (Q : Loc → GoInterface → IProp GF) (S U : IProp GF) (err : GoInterface) :
    authErrUQ Q S U err ⊢ authErrU S U err := by
  unfold authErrUQ
  iintro ⟨-, H⟩
  iexact H

/-- `authErrUQ` gives `authErrSome` (`authWrapOut_of_W`'s `h`). -/
theorem authErrSome_of_UQ (Q : Loc → GoInterface → IProp GF) (S U : IProp GF) (err : GoInterface) :
    authErrUQ Q S U err ⊢ authErrSome Q := by
  unfold authErrUQ
  iintro ⟨H, -⟩
  iexact H

/-- **A handler's error outcome from the caller's** (`adminErrBack`): at the error's description, no refusal's, or
with `U` back. -/
theorem handlerErrOut_back (S U : IProp GF) (Ψe : GoString → IProp GF) (err : GoInterface) :
    go_etcd_io.etcd.cache.v3.srvErrOk err ∗ authErrU S U err ∗ adminErrBack U Ψe ⊢ S ∗ handlerErrOut Ψe err := by
  unfold authErrU adminErrBack handlerErrOut
  iintro ⟨#Hse, ⟨HS, H⟩, Hk⟩
  iframe HS
  icases H with (#Hn | HU)
  · iunfold go_etcd_io.etcd.cache.v3.notDescIn at Hn
    icases Hn with ⟨-, %m, #Hd, %hm⟩
    iexists m
    iframe Hd
    iintro -
    iapply Hk $$ %m
    iintro %h
    exact absurd h hm
  · ihave ⟨%m, #Hd⟩ := go_etcd_io.etcd.cache.v3.srvErrOk_descIs err $$ Hse
    iexists m
    iframe Hd
    iintro -
    iapply Hk $$ %m
    iintro -
    iexact HU

/-- **A handler's two outcomes from its wrapper's** (`authWrapOutW`): the run's resources `S` back, the caller's
success outcome `K` with what the response says, `R`, or its error outcome (`adminErrBack`). For any `AuthServer`
method: `Q resp nil` gives `S` and `R`, and its error gives `authErrU`. -/
theorem authWrapOutW_close (Q : Loc → GoInterface → IProp GF) (Qe : GoInterface → IProp GF) (S U R K : IProp GF)
    (Ψe : GoString → IProp GF) (resp : Loc) (err : GoInterface)
    (hQ : Q resp GoInterface.nil ⊢ S ∗ R) (hE : ∀ e, Qe e ⊢ authErrU S U e) :
    authWrapOutW Q Qe resp err ∗ (K ∧ adminErrBack U Ψe) ⊢
      go_etcd_io.etcd.cache.v3.srvErrOk err ∗ S ∗ handlerErrOut Ψe err ∗ (⌜err = GoInterface.nil⌝ -∗ R ∗ K) := by
  iintro ⟨H, HK⟩
  iunfold authWrapOutW at H
  icases H with (⟨%He, H⟩ | ⟨%Hr, #Hse, H⟩)
  · subst He
    ihave ⟨HS, HR⟩ := hQ $$ H
    icases HK with ⟨HK, -⟩
    isplitr
    · iapply go_etcd_io.etcd.cache.v3.srvErrOk_nil
    iframe HS
    isplitr
    · iapply handlerErrOut_nil
    iintro -
    iframe HR HK
  · icases HK with ⟨-, HK⟩
    ihave H := hE err $$ H
    ihave ⟨HS, Ho⟩ := handlerErrOut_back S U Ψe err $$ [H HK]
    · iframe Hse H HK
    iframe Hse HS Ho
    iintro %He
    exact absurd He Hr.2

/-- **An admin answer that is an error** (`adminOutOn`): the client's `U` is back, or the error is a proposal's that is
not the auth store's (`propFailRestIs`); the answer itself kept (`∧`). -/
theorem adminOutOn_errU (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (F : mvcc.Log) (Qh : apply.HeaderModel → List EntryModel → IProp GF)
    (Hh U : IProp GF) (hU : Hh ⊢ U) (T : go.GoType) (l : Loc) (e0 : GoInterface) (h0 : e0 ≠ GoInterface.nil) :
    adminOutOn s E ρ tok rq F Qh Hh T l e0 ⊢
      (adminOutOn s E ρ tok rq F Qh Hh T l e0 ∧ (authSlot s E ∗ ▷ U)) ∨
        (propFailRestIs e0 ∗ (adminOutOn s E ρ tok rq F Qh Hh T l e0 ∧ authSlot s E)) := by
  iintro H
  iunfold adminOutOn at H
  icases H with ⟨Hlt, Hrd, H⟩
  icases H with (⟨%he, -⟩ | ⟨-, H⟩)
  · exact absurd he h0
  icases H with (⟨%hm, %rq', %hrq, Ha, HU⟩ | ⟨#Hp, Hm, H⟩)
  · ileft
    isplit
    · unfold adminOutOn
      iframe Hlt Hrd
      iright
      isplitr
      · ipureintro; exact h0
      ileft
      iexists hm, rq'
      iframe Ha HU
      ipureintro; exact hrq
    · unfold authSlot
      iframe Hlt Hrd
      inext
      iapply hU $$ HU
  icases H with (#Hr | HU)
  · iright
    iframe Hr
    isplit
    · unfold adminOutOn
      iframe Hlt Hrd
      iright
      isplitr
      · ipureintro; exact h0
      iright
      iframe Hp Hm
      ileft; iexact Hr
    · unfold authSlot
      iframe Hlt Hrd
  · ileft
    isplit
    · unfold adminOutOn
      iframe Hlt Hrd
      iright
      isplitr
      · ipureintro; exact h0
      iright
      iframe Hp Hm
      iright; iexact HU
    · unfold authSlot
      iframe Hlt Hrd
      inext
      iapply hU $$ HU

/-- **What an admin method's wrapper tells of an error** (`authErrGives` over `adminOutOn`): `authErrUQ`. After the
apply thread's error, or the auth store's before the proposal, the client's `U` is back; any other error of the
proposal is no refusal (`grpcErrOut_propFailRest`). -/
theorem authErrGives_admin [_root_.Perennial.context.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (tok : Option GoString) (rq : apply.IRRModel) (F : mvcc.Log)
    (Qh : apply.HeaderModel → List EntryModel → IProp GF) (Hh U : IProp GF) (hU : Hh ⊢ U) (T : go.GoType) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ∗
        isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      authErrGives (adminOutOn s E ρ tok rq F Qh Hh T)
        (authErrUQ (adminOutOn s E ρ tok rq F Qh Hh T) (authSlot s E) U) := by
  iintro ⟨#Pr, #Pa, #Pe, #Pc⟩
  unfold authErrGives
  iintro !> %e0 %h0 #Hs H
  ihave H := adminOutOn_errU s E ρ tok rq F Qh Hh U hU T null e0 h0 $$ H
  icases H with (H | ⟨#Hr, H⟩)
  · iexists (fun _ => True), False
    isplitr
    · iapply errMsgUnlisted_of_srvErrIs_of e0 _ (fun _ => trivial) $$ Hs
    isplitr
    · iintro !> %hF; exact hF.elim
    iintro %e - -
    unfold authErrUQ
    isplit
    · icases H with ⟨H, -⟩
      unfold authErrSome
      iexists e0
      iframe H
      ipureintro; exact h0
    · icases H with ⟨-, ⟨HS, HU⟩⟩
      unfold authErrU
      iframe HS
      iright; iexact HU
  · ihave ⟨-, #Hu, #Hh⟩ := nrU_propFailRestIs e0 h0 $$ Pr Pa Pe Pc Hr
    iexists (fun m => m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs ∧ m ∉ go_etcd_io.etcd.cache.v3.refusalDescs),
      (proto.marshalErrIs e0)
    iframe Hu Hh
    iintro %e %hne #G
    unfold authErrUQ
    isplit
    · icases H with ⟨H, -⟩
      unfold authErrSome
      iexists e0
      iframe H
      ipureintro; exact h0
    · icases H with ⟨-, HS⟩
      unfold authErrU
      iframe HS
      ileft
      iapply grpcErrOut_propFailRest e0 e h0 hne $$ Pr Pa Pe Pc Hr G

/-- **`authErrGives_admin` for a handler that computes its request** (`UserAdd`'s and `UserChangePassword`'s): its
answer `Ans` is an error before any proposal, with the run's resources `P` back, or the answer to some request `rq m`
it may propose (`C`). -/
theorem authErrGives_adminF [_root_.Perennial.context.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] {M : Type} (s : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (tok : Option GoString) (C : M → Prop) (rq : M → apply.IRRModel) (F : mvcc.Log)
    (Qh : M → apply.HeaderModel → List EntryModel → IProp GF) (P Hh U : IProp GF) (hP : P ⊢ authSlot s E ∗ Hh)
    (hU : Hh ⊢ U) (T : go.GoType) (Ans : Loc → GoInterface → IProp GF)
    (hA : ∀ l e, Ans l e = iprop((⌜l = null ∧ e ≠ GoInterface.nil⌝ ∗ P) ∨
      ∃ m : M, ⌜C m⌝ ∗ adminOutOn s E ρ tok (rq m) F (Qh m) Hh T l e)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ∗
        isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      authErrGives Ans (authErrUQ Ans (authSlot s E) U) := by
  iintro #HP
  unfold authErrGives
  iintro !> %e0 %h0 #Hs H
  rw [hA]
  icases H with (⟨%hl, H⟩ | ⟨%m, %hm, H⟩)
  · iexists (fun _ => True), False
    isplitr
    · iapply errMsgUnlisted_of_srvErrIs_of e0 _ (fun _ => trivial) $$ Hs
    isplitr
    · iintro !> %hF; exact hF.elim
    iintro %e - -
    unfold authErrUQ
    isplit
    · unfold authErrSome
      iexists e0
      isplitr
      · ipureintro; exact h0
      rw [hA]
      ileft
      iframe H
      ipureintro; exact hl
    · ihave ⟨HS, HU⟩ := hP $$ H
      unfold authErrU
      iframe HS
      iright
      inext
      iapply hU $$ HU
  · ihave #Hg := authErrGives_admin s E ρ tok (rq m) F (Qh m) Hh U hU T $$ HP
    iunfold authErrGives at Hg
    ihave ⟨%Pm, %L, #Hu, #Hh, Hk⟩ := Hg $$ %e0 %h0 Hs H
    iexists Pm, L
    iframe Hu Hh
    iintro %e %hne #G
    ihave H := Hk $$ %e %hne G
    iunfold authErrUQ at H
    unfold authErrUQ
    isplit
    · icases H with ⟨H, -⟩
      iunfold authErrSome at H
      icases H with ⟨%e1, %h1, H⟩
      unfold authErrSome
      iexists e1
      isplitr
      · ipureintro; exact h1
      rw [hA]
      iright
      iexists m
      iframe H
      ipureintro; exact hm
    · icases H with ⟨-, H⟩
      iexact H

/-- **An admin answer gives the run's slot back and, on success, the reply** (`adminOutOn`'s
success: `appliedOkM true`'s `adminDoneM`, the log's bound, the publication, the step's
determinacy and the history update's result, the header's bound). -/
theorem adminOutOn_reply (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (F : mvcc.Log) (U : IProp GF) (T : go.GoType) (l : Loc) (err : GoInterface) :
    adminOutOn s E ρ tok rq F (adminQhL ρ.raft.raft.log ρ.kv rq Q L₀) U T l err ⊢
      authSlot s E ∗
        (⌜err = GoInterface.nil⌝ -∗ adminReplied (srvTLSId s) E ρ tok rq Q L₀) := by
  iintro H
  iunfold adminOutOn at H
  icases H with ⟨Hlt, Hrd, H⟩
  unfold authSlot
  icases H with (⟨%He, %hm, %rq', %L, %Hw, #HL, Hap, #Hpub, #Hq, #Hhb⟩ | ⟨%He, -⟩)
  · iunfold appliedOkM at Hap
    icases Hap with ⟨%x, %x', %o, %skip, %Hp, -⟩
    iframe Hlt Hrd
    iintro -
    unfold adminReplied
    iexists hm, rq', L
    ihave #Hhb' := hdrBoundM_tok s E _ hm $$ Hhb
    iframe #
    ipureintro; exact ⟨Hw, Hp.2.2.2.2⟩
  · iframe Hlt Hrd
    iintro %He'
    exact absurd He' He

/-- **The `AuthServer`'s answer to an admin request** (`authWrapOut` over `adminOutOn`): the slot
back and, on `nil`, the reply. -/
theorem authWrapOut_admin (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (F : mvcc.Log) (U : IProp GF) (T : go.GoType) (resp : Loc) (err : GoInterface) :
    authWrapOut (adminOutOn s E ρ tok rq F (adminQhL ρ.raft.raft.log ρ.kv rq Q L₀) U T) resp err ⊢
      authSlot s E ∗
        (⌜err = GoInterface.nil⌝ -∗ adminReplied (srvTLSId s) E ρ tok rq Q L₀) := by
  iintro H
  iunfold authWrapOut at H
  icases H with (⟨%He, H⟩ | ⟨%Hr, -, %e0, %He0, H⟩)
  · subst He
    iapply (adminOutOn_reply s E ρ tok rq Q L₀ F U T resp GoInterface.nil) $$ H
  · ihave ⟨Hs, -⟩ := adminOutOn_reply s E ρ tok rq Q L₀ F U T null e0 $$ H
    iframe Hs
    iintro %He
    exact absurd He Hr.2

/-- **An admin request's answer without an error is a response, not `nil`** (`adminOutOn`'s
`appliedOkM`, `dispatchAnswer_admin_nn`). -/
theorem adminOutOn_nn (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (F : mvcc.Log)
    (Qh : apply.HeaderModel → List EntryModel → IProp GF) (U : IProp GF) (T : go.GoType) (l : Loc)
    (hT : adminRespTy (apply.dispatchKind rq) = some T) :
    adminOutOn s E ρ tok rq F Qh U T l GoInterface.nil ⊢ ⌜l ≠ null⌝ := by
  iintro H
  iunfold adminOutOn at H
  icases H with ⟨-, -, H⟩
  icases H with (⟨-, %hm, %rq', %L, %Hw, -, Hap, -⟩ | ⟨%He, -⟩)
  · iunfold appliedOkM at Hap
    icases Hap with ⟨%x, %x', %o, %skip, -, Hans, -⟩
    have hT' : adminRespTy (apply.dispatchKind rq') = some T := by rw [Hw]; exact hT
    iapply (dispatchAnswer_admin_nn rq' x.log skip null o T l hT') $$ Hans
  · exact absurd rfl He

/-- **An admin request's answer without an error**: the slot, a response that is not `nil`, and the reply
(`authWrapOutW_close`'s `hQ`). -/
theorem adminOutOn_okR (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (F : mvcc.Log) (U : IProp GF) (T : go.GoType) (l : Loc) (hT : adminRespTy (apply.dispatchKind rq) = some T) :
    adminOutOn s E ρ tok rq F (adminQhL ρ.raft.raft.log ρ.kv rq Q L₀) U T l GoInterface.nil ⊢
      authSlot s E ∗ ⌜l ≠ null⌝ ∗ adminReplied (srvTLSId s) E ρ tok rq Q L₀ := by
  iintro H
  ihave %Hn := adminOutOn_nn s E ρ tok rq F _ U T l hT $$ H
  ihave ⟨Hs, Hr⟩ := adminOutOn_reply s E ρ tok rq Q L₀ F U T l GoInterface.nil $$ H
  iframe Hs
  isplitr
  · ipureintro; exact Hn
  iapply Hr
  ipureintro; rfl

/-- **The `AuthServer`'s answer to an admin request is not `nil` without an error.** -/
theorem authWrapOut_admin_nn (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Qh : apply.HeaderModel → List EntryModel → IProp GF)
    (F : mvcc.Log) (U : IProp GF) (T : go.GoType) (resp : Loc) (err : GoInterface)
    (hT : adminRespTy (apply.dispatchKind rq) = some T) :
    authWrapOut (adminOutOn s E ρ tok rq F Qh U T) resp err ⊢
      ⌜err = GoInterface.nil → resp ≠ null⌝ := by
  iintro H
  iunfold authWrapOut at H
  icases H with (⟨%He, H⟩ | ⟨%Hr, -⟩)
  · subst He
    ihave %Hn := adminOutOn_nn s E ρ tok rq F Qh U T resp hT $$ H
    ipureintro; intro _; exact Hn
  · ipureintro; intro He; exact absurd He Hr.2

/-- **An admin request's answer without an error is its reply message, frozen** (#101 item 6: `adminOutOn`'s
`appliedOkM`, `dispatchAnswer_admin_ro`). -/
theorem adminOutOn_ro (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (F : mvcc.Log)
    (Qh : apply.HeaderModel → List EntryModel → IProp GF) (U : IProp GF) (T : go.GoType) (I : PbTypeC GF) (l : Loc)
    (hT : adminRespTy (apply.dispatchKind rq) = some T)
    (hI : adminRespC (GF := GF) (apply.dispatchKind rq) = some I) :
    adminOutOn s E ρ tok rq F Qh U T l GoInterface.nil ⊢ ∃ c : I.data.C, I.data.roC l c := by
  iintro H
  iunfold adminOutOn at H
  icases H with ⟨-, -, H⟩
  icases H with (⟨-, %hm, %rq', %L, %Hw, -, Hap, -⟩ | ⟨%He, -⟩)
  · iunfold appliedOkM at Hap
    icases Hap with ⟨%x, %x', %o, %skip, -, Hans, -⟩
    have hT' : adminRespTy (apply.dispatchKind rq') = some T := by rw [Hw]; exact hT
    have hI' : adminRespC (GF := GF) (apply.dispatchKind rq') = some I := by rw [Hw]; exact hI
    iapply (dispatchAnswer_admin_ro rq' x.log skip null o T I l hT' hI') $$ Hans
  · exact absurd rfl He

/-- `adminOutOn_okR` for an admin request whose reply message is known, frozen (`adminOutOn_ro`). -/
theorem adminOutOn_okRo (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel)
    (F : mvcc.Log) (U : IProp GF) (T : go.GoType) (I : PbTypeC GF) (C : Type) (roC : Loc → C → IProp GF)
    [∀ l c, Persistent (roC l c)] (l : Loc) (hT : adminRespTy (apply.dispatchKind rq) = some T)
    (hI : adminRespC (GF := GF) (apply.dispatchKind rq) = some I)
    (hro : ∀ l, iprop(∃ c : I.data.C, I.data.roC l c) ⊢ iprop(∃ c : C, roC l c)) :
    adminOutOn s E ρ tok rq F (adminQhL ρ.raft.raft.log ρ.kv rq Q L₀) U T l GoInterface.nil ⊢
      authSlot s E ∗ (∃ c : C, roC l c) ∗ adminReplied (srvTLSId s) E ρ tok rq Q L₀ := by
  iintro H
  ihave ⟨H, #Hro⟩ := BI.persistent_entails_left
    ((adminOutOn_ro s E ρ tok rq F _ U T I l hT hI).trans (hro l)) $$ H
  ihave ⟨Hs, Hr⟩ := adminOutOn_reply s E ρ tok rq Q L₀ F U T l GoInterface.nil $$ H
  iframe Hs Hro
  iapply Hr
  ipureintro; rfl

/-- **The `AuthServer`'s answer to such an admin request is, without an error, its reply message, frozen**
(#101 item 6; the answer kept). -/
theorem authWrapOut_admin_ro (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Qh : apply.HeaderModel → List EntryModel → IProp GF)
    (F : mvcc.Log) (U : IProp GF) (T : go.GoType) (I : PbTypeC GF) (C : Type) (roC : Loc → C → IProp GF)
    [∀ l c, Persistent (roC l c)] (resp : Loc) (err : GoInterface)
    (hT : adminRespTy (apply.dispatchKind rq) = some T)
    (hI : adminRespC (GF := GF) (apply.dispatchKind rq) = some I)
    (hro : ∀ l, iprop(∃ c : I.data.C, I.data.roC l c) ⊢ iprop(∃ c : C, roC l c)) :
    authWrapOut (adminOutOn s E ρ tok rq F Qh U T) resp err ⊢
      authWrapOut (adminOutOn s E ρ tok rq F Qh U T) resp err ∗
        iprop(∀ _ : err = GoInterface.nil, ∃ c : C, roC resp c) := by
  apply BI.persistent_entails_left
  iintro H
  iunfold authWrapOut at H
  icases H with (⟨%He, H⟩ | ⟨%Hr, -⟩)
  · subst He
    ihave #Hro := adminOutOn_ro s E ρ tok rq F Qh U T I resp hT hI $$ H
    ihave #Hro' := hro resp $$ Hro
    iintro %_
    iexact Hro'
  · iintro %He
    exact absurd He Hr.2

section monoT
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-! ### O2: monotonicity in the TLS fact (2026-11-23) -/

open Iris.ProofMode in
theorem adminReplied_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    iprop(□ (T1 -∗ T2)) ∗ adminReplied T1 E ρ tok rq Q L₀ ⊢ adminReplied T2 E ρ tok rq Q L₀ := by
  unfold adminReplied
  iintro ⟨#HT, %hm, %rq', %L, %h, Hl, Hp, Hq, Hb⟩
  iexists hm, rq', L
  isplitr
  · ipureintro; exact h
  iframe Hl Hp Hq
  iapply hdrBoundT_mono T1 T2
  iframe HT Hb

open Iris.ProofMode in
theorem userAddReplied_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (name : GoString) (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) :
    iprop(□ (T1 -∗ T2)) ∗ userAddReplied T1 E ρ tok name Q L₀ ⊢ userAddReplied T2 E ρ tok name Q L₀ := by
  unfold userAddReplied
  iintro ⟨#HT, %um, %h, H⟩
  iexists um
  isplitr
  · ipureintro; exact h
  iapply adminReplied_mono T1 T2
  iframe HT H

open Iris.ProofMode in
/-- A caller's update told the header bound at `T2` is one told it at `T1`. -/
theorem authHistAuT_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ authHistAuT T2 E ρ tok rq Q ⊢ authHistAuT T1 E ρ tok rq Q := by
  unfold authHistAuT
  iintro ⟨#HT, %G, #Hc, H⟩
  iexists G
  iframe H
  iapply grantConv_pre_with _ (hdrBoundT T2 E.authMode tok) G iprop(□ (T1 -∗ T2))
    (fun hm => hdrBoundT_mono T1 T2 E.authMode tok hm)
  iframe HT Hc

open Iris.ProofMode in
/-- `authHistAuT_mono` for any of the requests `rq m`. -/
theorem authHistAuTF_mono {M : Type} (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (C : M → Prop) (rq : M → apply.IRRModel) (Q : List auth.AuthState → IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ authHistAuTF T2 E ρ tok C rq Q ⊢ authHistAuTF T1 E ρ tok C rq Q := by
  unfold authHistAuTF
  iintro ⟨#HT, %G, #Hc, H⟩
  iexists G
  isplitr
  · iapply grantConv_pre_with _ (hdrBoundT T2 E.authMode tok) G iprop(□ (T1 -∗ T2))
      (fun hm => hdrBoundT_mono T1 T2 E.authMode tok hm)
    iframe HT Hc
  iexact H

open Iris.ProofMode in
/-- `authHistAuT_mono` for `authHistAuR`. -/
theorem authHistAuR_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (rq : apply.IRRModel) (Q : List auth.AuthState → IProp GF) (U : IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ authHistAuR T2 E ρ tok rq Q U ⊢ authHistAuR T1 E ρ tok rq Q U := by
  unfold authHistAuR
  iintro ⟨#HT, %G, #Hc, #H⟩
  iexists G
  iframe H
  iapply grantConv_pre_with _ (hdrBoundT T2 E.authMode tok) G iprop(□ (T1 -∗ T2))
    (fun hm => hdrBoundT_mono T1 T2 E.authMode tok hm)
  iframe HT Hc

open Iris.ProofMode in
/-- `authHistAuR_mono` for any of the requests `rq m`. -/
theorem authHistAuRF_mono {M : Type} (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString)
    (C : M → Prop) (rq : M → apply.IRRModel) (Q : List auth.AuthState → IProp GF) (U : IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ authHistAuRF T2 E ρ tok C rq Q U ⊢ authHistAuRF T1 E ρ tok C rq Q U := by
  unfold authHistAuRF
  iintro ⟨#HT, %G, #Hc, #H⟩
  iexists G
  iframe H
  iapply grantConv_pre_with _ (hdrBoundT T2 E.authMode tok) G iprop(□ (T1 -∗ T2))
    (fun hm => hdrBoundT_mono T1 T2 E.authMode tok hm)
  iframe HT Hc

open Iris.ProofMode in
/-- (O2) **`Auth.UserAdd`'s spec is antitone in the TLS fact**: a registration at `T1` serves a
caller at `T2` when `T1` gives `T2` (`isGrpcRpcMd_mono`). -/
theorem etcdUserAddSpecW_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (md : GrpcMd)
    (m : UserAddW) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ etcdUserAddSpecW T2 E ρ md m Φ Ψe ⊢ etcdUserAddSpecW T1 E ρ md m Φ Ψe := by
  unfold etcdUserAddSpecW
  iintro ⟨#HT, %Q, %L₀, %U, %hl, #HL₀, HU, #Ha, Hk⟩
  iexists Q, L₀, U
  isplitr
  · ipureintro; exact hl
  iframe HL₀ HU
  isplitr
  · iapply authHistAuRF_mono T1 T2
    iframe HT Ha
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro Hr
    iapply Hk
    iapply userAddReplied_mono T1 T2
    iframe HT Hr
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

open Iris.ProofMode in
theorem etcdUserGrantRoleSpecW_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (md : GrpcMd)
    (ur : GoString × GoString) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ etcdUserGrantRoleSpecW T2 E ρ md ur Φ Ψe ⊢
      etcdUserGrantRoleSpecW T1 E ρ md ur Φ Ψe := by
  unfold etcdUserGrantRoleSpecW
  iintro ⟨#HT, %Q, %L₀, %U, %hl, #HL₀, HU, #Ha, Hk⟩
  iexists Q, L₀, U
  isplitr
  · ipureintro; exact hl
  iframe HL₀ HU
  isplitr
  · iapply authHistAuR_mono T1 T2
    iframe HT Ha
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro Hr
    iapply Hk
    iapply adminReplied_mono T1 T2
    iframe HT Hr
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

open Iris.ProofMode in
theorem etcdRoleAddSpecW_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (md : GrpcMd)
    (name : GoString) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ etcdRoleAddSpecW T2 E ρ md name Φ Ψe ⊢ etcdRoleAddSpecW T1 E ρ md name Φ Ψe := by
  unfold etcdRoleAddSpecW
  iintro ⟨#HT, %Q, %L₀, %U, %hl, #HL₀, HU, #Ha, Hk⟩
  iexists Q, L₀, U
  isplitr
  · ipureintro; exact hl
  iframe HL₀ HU
  isplitr
  · iapply authHistAuR_mono T1 T2
    iframe HT Ha
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro Hr
    iapply Hk
    iapply adminReplied_mono T1 T2
    iframe HT Hr
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

open Iris.ProofMode in
theorem etcdRoleGrantPermissionSpecW_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (md : GrpcMd) (nw : GoString × auth.PermW) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ etcdRoleGrantPermissionSpecW T2 E ρ md nw Φ Ψe ⊢
      etcdRoleGrantPermissionSpecW T1 E ρ md nw Φ Ψe := by
  unfold etcdRoleGrantPermissionSpecW
  iintro ⟨#HT, %Q, %L₀, %U, %hl, #HL₀, HU, #Ha, Hk⟩
  iexists Q, L₀, U
  isplitr
  · ipureintro; exact hl
  iframe HL₀ HU
  isplitr
  · iapply authHistAuR_mono T1 T2
    iframe HT Ha
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro Hr
    iapply Hk
    iapply adminReplied_mono T1 T2
    iframe HT Hr
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

open Iris.ProofMode in
theorem etcdAuthEnableSpecW_mono (T1 T2 : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (md : GrpcMd)
    (u : Unit) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) :
    iprop(□ (T1 -∗ T2)) ∗ etcdAuthEnableSpecW T2 E ρ md u Φ Ψe ⊢ etcdAuthEnableSpecW T1 E ρ md u Φ Ψe := by
  unfold etcdAuthEnableSpecW
  iintro ⟨#HT, %Q, %L₀, %U, #HL₀, HU, #Ha, Hk⟩
  iexists Q, L₀, U
  iframe HL₀ HU
  isplitr
  · iapply authHistAuR_mono T1 T2
    iframe HT Ha
  isplit
  · icases Hk with ⟨Hk, -⟩
    iintro Hr
    iapply Hk
    iapply adminReplied_mono T1 T2
    iframe HT Hr
  · icases Hk with ⟨-, Hk⟩
    iexact Hk

end monoT

end lemmas

end v3rpc
end EtcdGrove
end Perennial
