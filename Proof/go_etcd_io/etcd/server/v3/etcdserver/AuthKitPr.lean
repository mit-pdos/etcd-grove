/- Lean-first (no Rocq counterpart).

**The auth store's construction at the batch lock's `Pr`** (I-L; G1, D67 lead 19, 2026-12-13): `authStoreKitP`, the
kit `authStoreKit` with its `NewAuthStore` triple at any `Pr` of the lock (`isBackend … Pr`) whose updates by a write
in the boot window hold (`authKitWin Pr`), and `authSrvTPAtP`, `authSrvTPAt` giving that kit. `NewAuthStore`'s writes
(`CreateAuthBuckets`' session, then `commitRevision`'s) are in the boot window at a first start: the `auth` bucket has
no revision key before `commitRevision` (`srvPr_rbUpdS_bootWin`, which gives `authKitWin` at the server's `Pr`,
`srvPr_authKitWin`). The kit's post (the apply contracts) is `authStoreKit`'s, unchanged.

**Open:** `authSrvTPAtP true` is a named premise (`BornOpsOpen.kitP`, W02): its proof needs the realization
`authReal.real_srv`/`authSchemaSrv` threaded at `Pr` with `authKitWin`'s updates spent at each session's `Unlock`
(the writer side, codex-1's; ledger 2026-12-13, D67 lead 19).

Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSrv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrFinalize

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. **The boot window's updates of the lock's `Pr`**: a write of a part `S` covering the `auth` bucket, from a
pre-image whose `auth` bucket has no revision key, to a post-image whose selected rest buckets are allowed in the boot
window (`bootBkOk`), keeps `Pr` (`srvPr_rbUpdS_bootWin`'s statement, at any `Pr`). -/
def authKitWin (Pr : GMap GoString backend.BktData → IProp GF) : IProp GF :=
  iprop(□ ∀ (S : GoString → Prop) (r r' : GMap GoString backend.BktData), ⌜S go!"auth"⌝ -∗
    ⌜((r.lookup go!"auth").getD ∅).lookup schema.authRevisionKey = none⌝ -∗
    ⌜∀ n ∈ restBuckets, S n → bootBkOk n (r'.lookup n)⌝ -∗ backend.rbUpdS Pr S r r')

instance authKitWin_persistent (Pr : GMap GoString backend.BktData → IProp GF) :
    Persistent (authKitWin (GF := GF) Pr) := by
  unfold authKitWin; infer_instance

/-- I-L. `authKitWin` at the server's `Pr` (`srvPr_rbUpdS_bootWin`). -/
theorem srvPr_authKitWin (γr : ReadNames) (k0 : Nat) (γls : GName) :
    ⊢ authKitWin (GF := GF) (srvPr γr k0 γls) := by
  iunfold authKitWin
  iintro !> %S %r %r' %hS %hauth %hwin
  iapply srvPr_rbUpdS_bootWin γr k0 γls S r r' hS hauth hwin

/-- I-L. **The auth store's construction in the mode `M`, at the lock's `Pr`**: `authStoreKit`'s, with the
`NewAuthStore` triple at any `Pr` whose boot-window updates hold (`authKitWin Pr`). -/
def authStoreKitP (M : auth.AuthMode) (tp : GoInterface) : IProp GF :=
  iprop(∃ K : IProp GF, K ∗ □ ∀ (lg : Loc) (ab : GoInterface) (abl : Loc)
      (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp) (r : GMap GoString backend.BktData) (cost : w64)
      (Pr : GMap GoString backend.BktData → IProp GF),
    {{ K ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ zapLoggerOk lg ∗
        -- (auth-schema-srv A7) what the realization of `authSchemaSrv` takes (`authReal.real_srv`): the
        -- backend's and schema's package initialization and the receipt bound
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        ⌜receiptBound GF ≤ 2 ^ 48⌝ ∗
        ⌜tp ≠ GoInterface.nil⌝ ∗ ⌜ab = authBkIface abl⌝ ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.schema.authBackend go!"be" abl ↦□
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
            #d.be : GoInterface) ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.schema.authBackend go!"lg" abl ↦□ lg ∗
        backend.isBackend d.γB d.P W Pk d.be Pr ∗ authKitWin Pr ∗ backend.bOpen d.γB qo ∗
        backend.plHook d.γB func.nil ∗ ownToks d.γB.wb 2 ∗ backend.rbOwnIn d.γB authBkts r ∗
        authKitIn M d ∗
        -- (restart S5, 2026-11-14) the auth bucket a first start finds (empty), or, with auth off, the
        -- one a restart finds (`authBoot`, what a first start leaves: `NewAuthStore`'s axiom since HS1)
        ⌜(((r.lookup go!"auth").getD ∅ = ∅ ∨ (M = auth.AuthMode.off ∧ (r.lookup go!"auth").getD ∅ = authBoot)) ∧
          (r.lookup go!"authUsers").getD ∅ = ∅ ∧ (r.lookup go!"authRoles").getD ∅ = ∅) ∨
          (M.isOn = true ∧ authBucketsAt srvAuthSt0 r)⌝ ∗
        -- (2026-11-02, the backend-auth-split stage) the auth buckets in the backend's table, as
        -- `NewAuthStore`'s axiom now takes them
        ⌜d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧ d.P.has mvcc.authRolesBI⌝ }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.auth.NewAuthStore)) (Val #lg))
        (Val #ab)) (Val #tp)) (Val #cost))
    {{ (st : GoInterface), RET #st; backend.bOpen d.γB qo ∗ backend.plHook d.γB func.nil ∗
        authKitOut M d r ∗
        ∃ (RD : IProp GF) (stl : Loc), ⌜st = auth.authIface stl⌝ ∗ authBeOn stl d.be ∗
        authRdSupply RD ∗
        -- (auth-schema-fix S1 option A) the request side once the token provider is ready (`start`
        -- fires `auth.tpReady`)
        □ (auth.tpReady M -∗ isReqAuth st RD) ∗
        authApplyOkM M stl RD ∗ authStoreLatestM M st RD stl ∗ authStoreLbM M st RD ∗
        authPublishM M stl ∗
        -- (E3zb) with auth on, the request side bound to the request context's token
        □ (⌜M.isOn = true⌝ → auth.tpReady M -∗ isReqAuthBound st RD M) ∗
        authApplyResPre M stl (auth.bump auth.bootState) d RD ∗ authCapM M stl ∗
        -- (R-D1, 2026-11-04) the store abandoned on `NewServer`'s error path
        authAbandonM M stl d RD ∗
        -- (D22 J1a, 2026-10-26) in the mode `off`, the store's `Recover` on a new backend
        -- (`NewAuthStore`'s axiom's `authRecoverOk`)
        □ (⌜M = auth.AuthMode.off⌝ → authRecoverOk stl) ∗
        -- (R2b-3d stage 5b, 2026-11-05) in the mode `off`, the store's `Close` (`NewAuthStore`'s
        -- axiom's `authCloseOk`), for `Cleanup`
        □ (⌜M = auth.AuthMode.off⌝ → authCloseOk stl) ∗
        -- (the auth-on snapshot plan's decision 8) in the mode `on`, its snapshot clause
        authSnapKitM M stl RD ∗
        -- (authkv's Main, 2026-10-30) with auth on, the store's cost field, read-only
        -- (`BcryptCost()`'s; `newAuthStore_on`'s); (C1's A4, 2026-10-31) and its `Authenticate`
        -- side (`authnStoreOk`, of its invariant: `authnStoreOk_of_authInv`)
        □ (⌜M.isOn = true⌝ →
          (∃ c : w64, structFieldRef go_etcd_io.etcd.server.v3.auth.authStore go!"bcryptCost" stl ↦□ c) ∗
          authnStoreOk M st RD) }})

/-- I-L. **`NewTokenProvider` at the server, giving the kit at the lock's `Pr`**: `authSrvTPAt`'s, with
`authStoreKitP` in place of `authStoreKit`. -/
abbrev authSrvTPAtP (on : Bool) : Prop :=
  ∀ (lg : Loc) (opts : GoString) (iw : GoFunc) (ttl : time.Duration) (γy : GName) (γa : auth.AuthNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ zapLoggerOk lg ∗
      ⌜on = true → opts = go!"simple" ∧ 0 < sint.Z ttl⌝ ∗
      □ (⌜on = true⌝ → ∀ idx : w64,
        {{ auth.tpShot γy }} (App (Val #iw) (Val #idx)) {{ (ch : Loc), RET #ch; auth.anyRecv ch }}) ∗
      ⌜on = true → γa.rdy = γy⌝ ∗ (⌜on = true⌝ -∗ authNamesFreshTP γa) }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.auth.NewTokenProvider)) (Val #lg))
      (Val #opts)) (Val #iw)) (Val #ttl))
  {{ (tp err : GoInterface), RET (PairV #tp #err);
      ⌜err = GoInterface.nil → tp ≠ GoInterface.nil⌝ ∗
      (⌜err = GoInterface.nil⌝ -∗ |==> ∃ M : auth.AuthMode,
        ⌜M.isOn = on ∧ (on = true → M = .on γa) ∧
          (∀ γa' : auth.AuthNames, M = .on γa' → γa'.rdy = γy) ∧ (on = false → M = .off)⌝ ∗
          authStoreKitP M tp) }}

end defs

end EtcdGrove
end Perennial
