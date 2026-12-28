/-
**The server's auth store in either auth mode** (the auth plan's E2i, 2026-10-26;
`notes/decisions.md`, "E2i of the auth plan"). Lean-first (no Rocq counterpart).

`NewServer` calls `auth.NewTokenProvider` and, after `mvcc.New` (whose watchable store's owner tag
names the auth mode, `auth.modeTag`), `auth.NewAuthStore`. Its proof (`NewServer.wp_proofM`) takes
the two through one contract, `authSrvTP on`, generic in whether auth is on: the token provider's
call gives, with no error, a mode `M` (`M.isOn = on`) and the auth store's construction in that
mode (`authStoreKit M tp`): `NewAuthStore`'s axiom's triple with the apply contract in the mode
`M` (`authApplyOkM`), at a resource `K` the kit holds.

* **auth off**: `authSrvTP_off` (from `NewTokenProvider`'s proof and `NewAuthStore`'s mode-`off`
  axiom) and `authStoreKit_off` were deleted with that axiom, 2026-12-10: nothing used them.
* **auth on** (`authSrvTPAt_on`, at the caller's names since #50 F7 S2): the simple provider (`"simple"`, a positive TTL); the auth names
  allocated over the boot state with the provider's token names (`auth.authBoot_alloc`), the store
  from its proof in the mode `on γa` (`auth.newAuthStore_on`), its request side and apply contract
  of its invariant (`authSrvContracts_on`). D22's part, `authSchemaSrv` (`AuthSnapKit.lean`; a named
  premise until auth-schema-srv A7, now proved by its realization, `authReal.real_srv`): given the batch lock's half of the history at the boot state, schema's auth
  backend over the server's backend meets the store's backend contracts (`authBackendOk`,
  `authWBackendOkR`, `CreateAuthBuckets`), taking the backend resources `NewAuthStore`'s axiom
  takes and giving back what it gives back (as `auth.authSchemaBoot`, E2e, at the server's
  backend). The simple provider's contract takes its index waiter's (auth-schema-fix S1 option A,
  decided by etcd-grove-81, 2026-11-12: until then the false hypothesis `auth.ValidSpec`): the caller
  passes a waiter returning a channel `auth.anyRecv` once the auth names' readiness cell is shot
  (`auth.tpShot γy`, `γa.rdy = γy`), which `NewServer` proves of its closure over `s.applyWait`
  (`srvTpInv`) and `start` fires; the request side holds once ready (`auth.tpReady`).
-/
module

public import Spec.errors.ErrOf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSnapKit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRealSrv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthApplyOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthApplyRes
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StoreLatest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvAuthBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthReqDerive
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServe
public import Proof.go_etcd_io.etcd.server.v3.auth.Boot
public import Proof.go_etcd_io.etcd.server.v3.auth.BootRestart
public import Proof.go_etcd_io.etcd.server.v3.auth.TokenKeeperRun
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot
public import Spec.go_uber_org.zap.Defs
public import Proof.go_etcd_io.etcd.server.v3.auth.TokenOff
public import Spec.go_etcd_io.etcd.server.v3.auth.NewTokenProvider
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__Close

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

-- `authOpenQ`, `authBkts`, `ablOn`, `authWAtHook`, `authRdSlots`, `authRdSupply`, `authSchemaSnap`,
-- `authSchemaSrv`: `AuthSnapKit.lean`'s (below `SnapRO`, which carries the snapshot clause; `authSchemaSrv`
-- since A7 of auth-schema-srv, so that its realization, `AuthRealSrv.lean`, which `authStoreKit_on` uses, need
-- not import this file).

/-- **What the store's construction takes beside the backend, in the mode `M`** (the auth-on
snapshot plan's Prove step, 2026-11-03; `authSchemaSrv`'s): in `on γa`, the realization's open share
`authOpenQ` and the store's share of the backend's reader slots (`authRdSlots`); in every mode two
write-back tokens beyond the kit's two (auth-schema-fix F1 in `on γa`; #89 step 1d.1, 2026-12-05, in
the others: `NewAuthStore`'s axiom takes four, until then two, the extra ones dropped). -/
def authKitIn (M : auth.AuthMode) (d : mvcc.KBReal) : IProp GF :=
  match M with
  | .on _ => iprop(backend.bOpen d.γB authOpenQ ∗ authRdSlots d ∗ backend.wbTok d.γB ∗
      backend.wbTok d.γB)
  | _ => iprop(backend.wbTok d.γB ∗ backend.wbTok d.γB)

/-- **What the store's construction gives back of the auth buckets, in the mode `M`** (the Prove
step): in `on γa` nothing (their write authority stays with the realization, `authSchemaSrv`); in
the other modes the client's idle part of them after `NewAuthStore` (its axiom's). -/
def authKitOut (M : auth.AuthMode) (d : mvcc.KBReal) (r : GMap GoString backend.BktData) :
    IProp GF :=
  match M with
  | .on _ => iprop(True)
  | _ => backend.rbOwnIn d.γB authBkts (authBucketsAfter r)

/-- An enabled store owns the cap at the history it starts with and the
invariant tying that history to the store. Recovery supplies the restored
history. The default is the fresh boot followed by its revision bump. -/
def authCapM (M : auth.AuthMode) (stl : Loc)
    (hs : List auth.AuthState := [auth.bootState, auth.bump auth.bootState]) : IProp GF :=
  match M with
  | .on γa => iprop(auth.capAuth γa hs ∗ ∃ R : IProp GF, auth.authInv stl R (.on γa))
  | _ => iprop(True)

-- `authSnapKitM`: `AuthSnapKit.lean`'s.

/-- **The realization's share of the backend's open token, in the mode `M`** (R-D1, 2026-11-04):
`authOpenQ` in `on γa` (what `authKitIn` gave the store's construction), nothing otherwise. -/
def authOpenM (M : auth.AuthMode) (d : mvcc.KBReal) : IProp GF :=
  match M with
  | .on _ => backend.bOpen d.γB authOpenQ
  | _ => iprop(True)

/-- **`NewServer`'s abandoned auth store** (R-D1, 2026-11-04; `notes/decisions.md`, "R-D1: the
one-shot Close"): `NewServer`'s error after `NewAuthStore` (the transport's start) drops the store;
with every reader's resource (`authRdSupply RD`) and the apply thread's resources
(`authApplyResPre`, at any state), the realization's share of the backend's open token back
(`authOpenM`), for the backend's `Close`. In `on γa` (R-D2, 2026-11-04; `notes/decisions.md`, "R-D2:
the auth store's currency in an invariant") of the store's currency in its invariant
(`auth.authRd_abandon`: every reader's ticket, so no reader in), the backend retired and released;
trivially otherwise. -/
def authAbandonM (M : auth.AuthMode) (stl : Loc) (d : mvcc.KBReal) (RD : IProp GF) : IProp GF :=
  iprop(□ ∀ st : auth.AuthState, authRdSupply RD -∗ authApplyResPre M stl st d RD ={⊤}=∗
    authOpenM M d)

instance authAbandonM_persistent (M : auth.AuthMode) (stl : Loc) (d : mvcc.KBReal) (RD : IProp GF) :
    Persistent (authAbandonM (GF := GF) M stl d RD) := by
  unfold authAbandonM; infer_instance

/-- **The apply thread's share and the realization's make the constructors' half** (R-D1): with
`authKitIn_take`'s `srvOpenQ M`, `authOpenM M d` is the half `authKitIn_take` split. -/
theorem authOpenM_join (M : auth.AuthMode) (d : mvcc.KBReal) :
    backend.bOpen (GF := GF) d.γB (srvOpenQ M) ∗ authOpenM M d ⊢ backend.bOpen d.γB (1 : Qp).half := by
  cases M with
  | on γa =>
    simp only [authOpenM, srvOpenQ, authOpenQ]
    iintro ⟨Ho1, Ho2⟩
    ihave Ho := (backend.bOpen_add (GF := GF) d.γB (1 : Qp).half.half (1 : Qp).half.half).2
      $$ [Ho1 Ho2]
    · iframe Ho1 Ho2
    rw [Qp.half_add_half]
    iexact Ho
  | _ =>
    simp only [authOpenM, srvOpenQ]
    iintro ⟨Ho, -⟩
    iexact Ho

/-- **The auth store's construction in the mode `M`** with the token provider `tp` (see the file
header): `NewAuthStore`'s axiom's triple, the apply contract in the mode `M`, at a resource `K`
the kit holds (`True` in the mode `off`; the boot authorities `authBootFresh` and the provider's admin
resource in the mode `on`). The auth bucket is empty (a first start) or, in the mode `off`, at `authBoot`
(a restart, restart S5), or, in the mode `on`, the auth buckets hold the start's state (a restart's image,
`imageRestAt`'s `authBucketsAt srvAuthSt0`: no-mode N3 m5a, item 2; `authStoreKit_on` moves the boot
authorities on to the history `[bootState, bump bootState]`, `auth.authBoot_givenR`). -/
def authStoreKit (M : auth.AuthMode) (tp : GoInterface) : IProp GF :=
  iprop(∃ K : IProp GF, K ∗ □ ∀ (lg : Loc) (ab : GoInterface) (abl : Loc)
      (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp) (r : GMap GoString backend.BktData) (cost : w64),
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
        backend.isBackend d.γB d.P W Pk d.be ∗ backend.bOpen d.γB qo ∗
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

/-- **`NewTokenProvider` at the server, with auth on or off** (see the file header): with auth on
(`on = true`) its options `"simple"`, its TTL positive and the index waiter `iw` returning, once the
readiness cell `γy` is shot (`auth.tpShot γy`: the server has started; auth-schema-fix S1 option A,
decided by etcd-grove-81, 2026-11-12), a channel a receive completes on (`auth.anyRecv`); with no
error, a mode `M` with `M.isOn = on` (with auth on, `.on γa` for some auth names: the auth plan's
E3zb, 2026-10-28; their readiness cell `γy`) and the auth store's construction in it. -/
abbrev authSrvTP (on : Bool) : Prop :=
  ∀ (lg : Loc) (opts : GoString) (iw : GoFunc) (ttl : time.Duration) (γy : GName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ zapLoggerOk lg ∗
      ⌜on = true → opts = go!"simple" ∧ 0 < sint.Z ttl⌝ ∗
      □ (⌜on = true⌝ → ∀ idx : w64,
        {{ auth.tpShot γy }} (App (Val #iw) (Val #idx)) {{ (ch : Loc), RET #ch; auth.anyRecv ch }}) }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.auth.NewTokenProvider)) (Val #lg))
      (Val #opts)) (Val #iw)) (Val #ttl))
  {{ (tp err : GoInterface), RET (PairV #tp #err);
      ⌜err = GoInterface.nil → tp ≠ GoInterface.nil⌝ ∗
      (⌜err = GoInterface.nil⌝ -∗ |==> ∃ M : auth.AuthMode,
        ⌜M.isOn = on ∧ (on = true → ∃ γa, M = .on γa) ∧
          (∀ γa : auth.AuthNames, M = .on γa → γa.rdy = γy) ∧ (on = false → M = .off)⌝ ∗
          authStoreKit M tp) }}


/-- **The auth names' fresh authorities the token provider and the auth store take** (#50 F7 S2, P-A1): the
issued tokens' authority (`newTokenProviderSimple`'s, until then allocated there), the issue rights' empty
authority (the kit's, `authStoreKit_on`'s) and the boot authorities (`auth.authBootFresh`, until then allocated
by `auth.authBoot_alloc`). The readiness cell `γa.rdy` is the server's (`srvAuthNamesFresh`). -/
def authNamesFreshTP (γa : auth.AuthNames) : IProp GF :=
  iprop(auth.tokAuth γa.tok γa.fresh ∅ ∗ ghostMapAuth γa.tok 1 (∅ : GMap GoString GoString) ∗
    auth.authBootFresh γa)

/-- **A member's fresh auth names, as `NewServer` takes them** (#50 F7 S2, P-A1): `authNamesFreshTP γa` and the
readiness cell's whole authority at `0` (until then `srvTpInv_alloc`'s). The same resources as the distributed
`authNamesFreshD γa` (`NewServer_dist`'s; `etcd_dist.authNamesFreshD_iff_srv`). -/
def srvAuthNamesFresh (γa : auth.AuthNames) : IProp GF :=
  iprop(authNamesFreshTP γa ∗ monoNatAuthOwn γa.rdy 1 0)

/-- **`authSrvTP` at the caller's auth names** (#50 F7 S2, P-A1, as F2's P-L1 for the lessor): with auth on,
the names `γa` (their readiness cell `γy`) and their fresh authorities `authNamesFreshTP γa` come from the
caller, and the mode is `.on γa`. -/
abbrev authSrvTPAt (on : Bool) : Prop :=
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
          authStoreKit M tp) }}

/-- **The server's auth store's cost field** (persistent; authkv's Main, 2026-10-30): the server's
`authStore` field is a `*authStore` whose `bcryptCost` field is read-only, what `BcryptCost()`
returns (`bcryptCostOk`, the Auth service's `UserAdd`). `NewServer.specM true`'s. -/
def srvBcryptField (s : Loc) : IProp GF :=
  iprop(∃ (stl : Loc) (c : w64), structFieldRef go_etcd_io.etcd.server.v3.etcdserver.EtcdServer go!"authStore" s ↦□ auth.authIface stl ∗
    structFieldRef go_etcd_io.etcd.server.v3.auth.authStore go!"bcryptCost" stl ↦□ c)

instance srvBcryptField_persistent (s : Loc) : Persistent (srvBcryptField (GF := GF) s) := by
  unfold srvBcryptField; infer_instance

/-- **The server's auth store with auth on** (persistent; C1's A4, 2026-10-31): `srvBcryptField`'s
cost field, and the store's `Authenticate` side at the server's reader resource `RD`
(`authnStoreOk`: `CheckPassword`, `GenTokenPrefix`, `Revision`, what `EtcdServer.Authenticate`
calls). `NewServer.specM true`'s. -/
def srvAuthStoreOn (s : Loc) (M : auth.AuthMode) (RD : IProp GF) : IProp GF :=
  iprop(∃ (stl : Loc) (c : w64),
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.EtcdServer go!"authStore" s ↦□ auth.authIface stl ∗
    structFieldRef go_etcd_io.etcd.server.v3.auth.authStore go!"bcryptCost" stl ↦□ c ∗
    authnStoreOk M (auth.authIface stl) RD)

instance srvAuthStoreOn_persistent (s : Loc) (M : auth.AuthMode) (RD : IProp GF) :
    Persistent (srvAuthStoreOn (GF := GF) s M RD) := by
  unfold srvAuthStoreOn; infer_instance

theorem srvBcryptField_of_authStoreOn (s : Loc) (M : auth.AuthMode) (RD : IProp GF) :
    srvAuthStoreOn (GF := GF) s M RD ⊢ srvBcryptField s := by
  iintro H
  iunfold srvAuthStoreOn at H
  icases H with ⟨%stl, %c, #Hf, #Hc, -⟩
  iunfold srvBcryptField
  iexists stl, c
  iframe Hf Hc

/-- I-L (D67 lead 22). **The first commit's write keeps `Pr`**: from `Pr` at any view whose `auth` bucket holds a state
of revision `0`, `Pr` after writing the revision `1` (`commitRevision` at a first start). -/
def saveRight (Pr : GMap GoString backend.BktData → IProp GF) : IProp GF :=
  iprop(□ ∀ (st : auth.AuthState) (x : w64), ⌜st.revision = 0⌝ -∗ ⌜uint.nat x = 1⌝ -∗
    authReal.RbA_Pr Pr st (.saveRev x))

instance saveRight_persistent (Pr : GMap GoString backend.BktData → IProp GF) :
    Persistent (saveRight (GF := GF) Pr) := by
  unfold saveRight; infer_instance

/-- I-L (D67 lead 22; until then lead 19's session-shaped `rbUpdS` form, which the realization's per-write rights do
not fit). **The lock's `Pr` through `NewAuthStore`'s writes**: `CreateAuthBuckets`' session (`crRight`) and the first
commit's write (`saveRight`). -/
def authKitWin (Pr : GMap GoString backend.BktData → IProp GF) : IProp GF :=
  iprop(authReal.crRight Pr ∗ saveRight Pr)

instance authKitWin_persistent (Pr : GMap GoString backend.BktData → IProp GF) :
    Persistent (authKitWin (GF := GF) Pr) := by
  unfold authKitWin; infer_instance

/-- I-L (D67 lead 22). **The boot contract's per-write right at `Pr`** (`authSchemaSrvP`'s `RbA`): the first commit's
write only, with `saveRight Pr`. -/
def kitRb (Pr : GMap GoString backend.BktData → IProp GF) (st : auth.AuthState) (w : auth.AuthWr) : IProp GF :=
  iprop(⌜∃ x : w64, w = .saveRev x ∧ st.revision = 0 ∧ uint.nat x = 1⌝ ∗ saveRight Pr)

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

/-- **The auth store's construction at a restart's recovered history** (#92 auth-on recovery, 2026-12-14):
`authStoreKitP`'s, the triple also over the history `hs0` the store starts at and its latest state `st0`: a
first start's (`[bootState, bump bootState]`, what the first commit leaves) or a restart's over buckets at `st0`
recording `hs0` (`auth.authRestartHist`; `authStoreKitP`'s restart case is `hs0 = [bootState, bump bootState]`,
`authStoreKitP_of_H`); the apply thread's resource at `st0` (its fuel at `hs0`) and the cap at `hs0`. -/
def authStoreKitH (M : auth.AuthMode) (tp : GoInterface) : IProp GF :=
  iprop(∃ K : IProp GF, K ∗ □ ∀ (lg : Loc) (ab : GoInterface) (abl : Loc)
      (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp) (r : GMap GoString backend.BktData) (cost : w64)
      (Pr : GMap GoString backend.BktData → IProp GF)
      (hs0 : List auth.AuthState) (st0 : auth.AuthState),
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
        -- (#92 auth-on recovery) at a first start the history the first commit leaves; at a restart the
        -- recovered history `hs0`, the buckets at its latest state `st0`
        ⌜(((r.lookup go!"auth").getD ∅ = ∅ ∨ (M = auth.AuthMode.off ∧ (r.lookup go!"auth").getD ∅ = authBoot)) ∧
          (r.lookup go!"authUsers").getD ∅ = ∅ ∧ (r.lookup go!"authRoles").getD ∅ = ∅ ∧
          hs0 = [auth.bootState, auth.bump auth.bootState] ∧ st0 = auth.bump auth.bootState) ∨
          (M.isOn = true ∧ authBucketsAt st0 r ∧ auth.authRestartHist hs0 st0)⌝ ∗
        -- (2026-11-02, the backend-auth-split stage) the auth buckets in the backend's table, as
        -- `NewAuthStore`'s axiom now takes them
        ⌜d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧ d.P.has mvcc.authRolesBI⌝ }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.auth.NewAuthStore)) (Val #lg))
        (Val #ab)) (Val #tp)) (Val #cost))
    {{ (st : GoInterface), RET #st;
        (∃ (stp : Loc) (R : IProp GF), ⌜st = auth.authIface stp⌝ ∗
          auth.aF go!"tokenProvider" stp ↦□ tp ∗ auth.authInv stp R M) ∗
        backend.bOpen d.γB qo ∗ backend.plHook d.γB func.nil ∗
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
        authApplyResPre M stl st0 d RD ∗ authCapM M stl hs0 ∗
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

/-- **`NewTokenProvider` at the server, giving the kit at a restart's history** (#92): `authSrvTPAtP`'s, with
`authStoreKitH` in place of `authStoreKitP`. -/
abbrev authSrvTPAtH (on : Bool) : Prop :=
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
          (∃ p : Loc, ⌜p ≠ null ∧ tp = interface.mkOk
            (go.GoType.PointerType go_etcd_io.etcd.server.v3.auth.tokenSimple.ty) #p⌝ ∗
            auth.simpleOk p γa.tok γa.fresh) ∗ authStoreKitH M tp) }}

/-- `spec` with `errOrNil Er err` beside its post: at `errNe` it is `authSrvTPAtH` (p2-su-err). -/
abbrev authSrvTPAtHErr (Er : GoInterface → IProp GF) (on : Bool) : Prop :=
  ∀ (lg : Loc) (opts : GoString) (iw : GoFunc) (ttl : time.Duration) (γy : GName) (γa : auth.AuthNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ zapLoggerOk lg ∗
      ⌜on = true → opts = go!"simple" ∧ 0 < sint.Z ttl⌝ ∗
      □ (⌜on = true⌝ → ∀ idx : w64,
        {{ auth.tpShot γy }} (App (Val #iw) (Val #idx)) {{ (ch : Loc), RET #ch; auth.anyRecv ch }}) ∗
      ⌜on = true → γa.rdy = γy⌝ ∗ (⌜on = true⌝ -∗ authNamesFreshTP γa) }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.auth.NewTokenProvider)) (Val #lg))
      (Val #opts)) (Val #iw)) (Val #ttl))
  {{ (tp err : GoInterface), RET (PairV #tp #err);
      ⌜err = GoInterface.nil → tp ≠ GoInterface.nil⌝ ∗ errOrNil Er err ∗
      (⌜err = GoInterface.nil⌝ -∗ |==> ∃ M : auth.AuthMode,
        ⌜M.isOn = on ∧ (on = true → M = .on γa) ∧
          (∀ γa' : auth.AuthNames, M = .on γa' → γa'.rdy = γy) ∧ (on = false → M = .off)⌝ ∗
          (∃ p : Loc, ⌜p ≠ null ∧ tp = interface.mkOk
            (go.GoType.PointerType go_etcd_io.etcd.server.v3.auth.tokenSimple.ty) #p⌝ ∗
            auth.simpleOk p γa.tok γa.fresh) ∗ authStoreKitH M tp) }}

/-- Built servers use the simple token provider. The ordinary and lock-indexed
kits make the same mode choice at fresh startup and restart. -/
abbrev authSrvTPBuilt : Prop := authSrvTPAt (GF := GF) (hG := hG) true

/-- The built-server provider with the store kit at the lock's `Pr`. -/
abbrev authSrvTPBuiltP : Prop := authSrvTPAtP (GF := GF) (hG := hG) true

/-- The built-server provider with the store kit at a restart's history (#92). -/
abbrev authSrvTPBuiltH : Prop := authSrvTPAtH (GF := GF) (hG := hG) true

/-- `authSrvTPBuiltH` with `Er` of the error (p2-su-err). -/
abbrev authSrvTPBuiltHErr (Er : GoInterface → IProp GF) : Prop := authSrvTPAtHErr Er (GF := GF) (hG := hG) true

theorem authSrvTPAtHErr_errNe (on : Bool) (h : authSrvTPAtH (GF := GF) (hG := hG) on) :
    authSrvTPAtHErr errNe (GF := GF) (hG := hG) on := by
  intro lg opts iw ttl γy γa
  iintro %Φ Hpre HΦ
  wp_apply (h lg opts iw ttl γy γa) $$ Hpre as %tp %err ⟨H1, H2⟩
  iapply HΦ
  iframe H1 H2
  iapply errOrNil_errNe

theorem authSrvTPAtH_of_err {Er : GoInterface → IProp GF} (on : Bool) (h : authSrvTPAtHErr Er (GF := GF) (hG := hG) on) :
    authSrvTPAtH (GF := GF) (hG := hG) on := by
  intro lg opts iw ttl γy γa
  iintro %Φ Hpre HΦ
  wp_apply (h lg opts iw ttl γy γa) $$ Hpre as %tp %err ⟨H1, -, H2⟩
  iapply HΦ
  iframe H1 H2

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
variable [auth_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- **A closer of the store at the token provider's admin share** (R2b-3d stage 5b, 2026-11-05),
of `authStore.Close`'s proof under the store's invariant: what `Cleanup` would take with auth on
(the admin share the apply thread's, `authApplyRes`). -/
theorem authCloser_of_inv (hAC : auth.authStore.Close.spec (GF := GF) (hG := hG)) (stl : Loc)
    (R : IProp GF) (M : auth.AuthMode) (γc : auth.AuthBkNames) :
    auth.authInv stl R M ⊢ authCloser stl iprop(auth.tpAdmin stl M ∗ auth.closeIn M γc)
      iprop(auth.tpAdmin stl M ∗ auth.authShutM M ∗ auth.closeOut M γc) := by
  iintro #Hinv
  iunfold authCloser
  iintro !> %Φ !> ⟨#Hpkg, Ht, Hci⟩ HΦ
  iapply (hAC stl R M γc) $$ [Ht Hci]
  · iframe Hpkg Hinv Ht Hci
  iexact HΦ

/-- **`authSrvTPAt` at auth off, of `authSrvTP`** (#50 F7 S2, P-A1; until the F9 AuthC-slot refactor,
2026-11-26, `authSrvTPAt_off`, a copy of `authSrvTP_off`'s proof, deleted 2026-12-10): with auth off the names `γa` are unused, the
premises the auth-on ones (vacuous) and the post's mode off either way. -/
theorem authSrvTPAt_of_TP (on : Bool) (hon : on = false) (h : authSrvTP (GF := GF) on) :
    authSrvTPAt (GF := GF) on := by
  subst hon
  intro lg opts iw ttl γy γa
  iintro %Φ ⟨#Hpkg, #Hlg, -, -, -, -⟩ HΦ
  iapply (h lg opts iw ttl γy) $$ [Hpkg Hlg]
  · isplitr
    · iexact Hpkg
    isplitr
    · iexact Hlg
    isplitr
    · ipureintro; intro hc; exact absurd hc (by decide)
    iintro !> %hc; exact absurd hc (by decide)
  iintro !> %tp %err ⟨%Htp, Hk⟩
  iapply HΦ
  isplitr
  · ipureintro; exact Htp
  iintro %He
  ispecialize Hk $$ []
  · ipureintro; exact He
  imod Hk with ⟨%M, %HM, Hkit⟩
  imodintro
  iexists M
  isplitr
  · ipureintro
    obtain ⟨h1, -, h3, h4⟩ := HM
    exact ⟨h1, fun hc => absurd hc (by decide), h3, h4⟩
  iexact Hkit

/-- **Fresh auth names, allocated** (#50 F7 S2, P-A1): what `NewServer.wp_proofGAt` allocates to call
`NewServer.wp_proofGAtA` with auth on (as `authBoot_alloc`, the provider and `srvTpInv_alloc` did). -/
theorem srvAuthNamesFresh_alloc : ⊢ |==> ∃ γa : auth.AuthNames, srvAuthNamesFresh (GF := GF) γa := by
  unfold srvAuthNamesFresh authNamesFreshTP auth.authBootFresh
  iintro
  imod (ghost_map_alloc_empty (GF := GF) (K := GoString) (V := GoString)) with ⟨%γt, Hf⟩
  imod (auth.tokAlloc (GF := GF) γt) with ⟨%γf, Ht⟩
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%γy, Hy, -⟩
  imod (auth.authHist_alloc (GF := GF) γt γf γy [auth.bootState] auth.bootState
      [auth.bootState, auth.bump auth.bootState]
      (fun st hs => by simp at hs; subst hs; exact auth.bootState_permKeysOk))
    with ⟨%γa, %Hn, Hh, Hc1, Hc2, Hp, Hfen, Hfca, Hr, Hcap, -, Hbk, Hsucc, Hrdt⟩
  obtain ⟨ht, hf, hy⟩ := Hn
  imodintro
  iexists γa
  rw [ht, hf, hy]
  iframe Ht Hf Hy Hp Hfen Hfca Hcap Hbk Hsucc Hrdt
  isplitl [Hh Hr]
  · iunfold auth.authHist at Hh
    icases Hh with ⟨Hh, -⟩
    iapply (auth.authHist_full γa [auth.bootState]).2
    iframe Hh Hr
  · iunfold auth.authCurHalf at Hc1 Hc2
    iapply (ghostVar_split_half γa.cur 1 auth.bootState).2
    iframe Hc1 Hc2

/-- An `if on then P else True` premise from `P` (#50 F7 S2). -/
theorem ite_on_intro (on : Bool) (P : IProp GF) : P ⊢ (if on then P else iprop(True)) := by
  cases on
  · show P ⊢ iprop(True)
    iintro -; itrivial
  · show P ⊢ P
    iintro H; iexact H

/-- An `if on then P else True` premise as a wand on `on = true` (#50 F7 S2). -/
theorem ite_on_wand (on : Bool) (P : IProp GF) : (if on then P else iprop(True)) ⊢ (⌜on = true⌝ -∗ P) := by
  cases on
  · show iprop(True) ⊢ _
    iintro - %h; cases h
  · show P ⊢ _
    iintro H -; iexact H

/-- I-L (D67 lead 22). `kitRb`'s right is `Pr`'s update. -/
theorem kitRb_Pr (Pr : GMap GoString backend.BktData → IProp GF) :
    ∀ st w, kitRb (GF := GF) Pr st w ⊢ authReal.RbA_Pr Pr st w := by
  intro st w
  iintro H
  iunfold kitRb at H
  icases H with ⟨%h, #HsR⟩
  obtain ⟨x, rfl, h0, hx⟩ := h
  iunfold saveRight at HsR
  iapply HsR $$ %st %x %h0 %hx

/-- I-L. `authKitWin` at the default `Pr`. -/
theorem authKitWin_true : ⊢ authKitWin (GF := GF) (fun _ => iprop(True)) := by
  iunfold authKitWin
  isplitr
  · iapply authReal.crRight_true
  iunfold saveRight
  iintro !> %st %x %_ %_
  iunfold authReal.RbA_Pr
  iintro %v0 %_ -
  imodintro; itrivial

/-- **`authStoreKitP` gives `authStoreKit`** (at `Pr := True`, `authKitWin_true`). -/
theorem authStoreKit_of_P (M : auth.AuthMode) (tp : GoInterface) :
    authStoreKitP (GF := GF) M tp ⊢ authStoreKit M tp := by
  iintro H
  iunfold authStoreKitP at H
  icases H with ⟨%K, HK, #Ht⟩
  iunfold authStoreKit
  iexists K
  iframe HK
  iintro !> %lg %ab %abl %d %W %Pk %qo %r %cost %Φ !> ⟨HK, #H1, #H2, #H3, #H4, %H5, %H6, %H7, #H8, #H9, #HB,
    H10, H11, H12, H13, H14, %H15, %H16⟩ HΦ
  ihave #Hw := authKitWin_true (GF := GF)
  ihave HKt := Ht $$ %lg %ab %abl %d %W %Pk %qo %r %cost %(fun _ => iprop(True))
  wp_apply HKt $$ [HK H10 H11 H12 H13 H14] as %st Hpost
  · iframe HK H1 H2 H3 H4 H8 H9 HB Hw H10 H11 H12 H13 H14
    ipureintro
    exact ⟨H5, H6, H7, H15, H16⟩
  iapply HΦ
  iexact Hpost

/-- **`authStoreKitH` gives `authStoreKitP`** (#92 auth-on recovery): at the first start's history
`[bootState, bump bootState]` (`authRestartHist_boot`); a restart over buckets at `srvAuthSt0` is the restart
case at that history. -/
theorem authStoreKitP_of_H (M : auth.AuthMode) (tp : GoInterface) :
    authStoreKitH (GF := GF) M tp ⊢ authStoreKitP M tp := by
  iintro H
  iunfold authStoreKitH at H
  icases H with ⟨%K, HK, #Ht⟩
  iunfold authStoreKitP
  iexists K
  iframe HK
  iintro !> %lg %ab %abl %d %W %Pk %qo %r %cost %Pr %Φ !> ⟨HK, #H1, #H2, #H3, #H4, %H5, %H6, %H7, #H8, #H9, #HB,
    #HkW, H10, H11, H12, H13, H14, %H15, %H16⟩ HΦ
  ihave HKt := Ht $$ %lg %ab %abl %d %W %Pk %qo %r %cost %Pr %([auth.bootState, auth.bump auth.bootState] : List auth.AuthState)
    %(auth.bump auth.bootState)
  wp_apply HKt $$ [HK H10 H11 H12 H13 H14] as %st ⟨-, Hpost⟩
  · iframe HK H1 H2 H3 H4 H8 H9 HB HkW H10 H11 H12 H13 H14
    ipureintro
    refine ⟨H5, H6, H7, ?_, H16⟩
    rcases H15 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2, h3, rfl, rfl⟩
    · exact Or.inr ⟨h1, h2, auth.authRestartHist_boot⟩
  iapply HΦ
  iexact Hpost

set_option maxRecDepth 16384 in
/-- **The kit in the mode `on γa`, at the lock's `Pr`** (D67 lead 22: `authStoreKit_on`'s proof at any `Pr` whose
`NewAuthStore` writes keep it, `authKitWin Pr`; see the file header): the store's proof in the mode `on γa`
at the boot state, over D22's `authSchemaSrv` (proved: `authReal.real_srv` over the backend's and
schema's specs, at the kit's package initializations and receipt bound; auth-schema-srv A7), with the
admin side's authority, the batch lock's half and the other half of the latest state's variable at the boot state, the provider's
contract with its admin resource `A`, and the token rights' empty authority (C1's A1). -/
theorem authStoreKitH_on
    (h_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (h_Int : zap.Int'.spec (GF := GF) (hG := hG))
    (h_Revision : auth.authStore.Revision.spec (GF := GF) (hG := hG))
    (h_commit : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_metrics : auth.authStore.setupMetricsReporter.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (hCtx : auth.authStore.AuthInfoFromCtx.spec (GF := GF) (hG := hG))
    (hAdminLbO : auth.authStore.IsAdminPermitted.specLbO (GF := GF) (hG := hG))
    (hTLS : auth.authStore.AuthInfoFromTLS.spec (GF := GF) (hG := hG))
    (hPut : auth.authStore.IsPutPermitted.spec (GF := GF) (hG := hG))
    (hRange : auth.authStore.IsRangePermitted.spec (GF := GF) (hG := hG))
    (hDel : auth.authStore.IsDeleteRangePermitted.spec (GF := GF) (hG := hG))
    (hAdmin : auth.authStore.IsAdminPermitted.spec (GF := GF) (hG := hG))
    (hEn : auth.authStore.IsAuthEnabled.spec (GF := GF) (hG := hG))
    (hPutL : auth.authStore.IsPutPermitted.specL (GF := GF) (hG := hG))
    (hRangeL : auth.authStore.IsRangePermitted.specL (GF := GF) (hG := hG))
    (hDelL : auth.authStore.IsDeleteRangePermitted.specL (GF := GF) (hG := hG))
    (hAdminL : auth.authStore.IsAdminPermitted.specL (GF := GF) (hG := hG))
    (hRangeLb : auth.authStore.IsRangePermitted.specLb (GF := GF) (hG := hG))
    (hRangeLbR : auth.authStore.IsRangePermitted.specLbR (GF := GF) (hG := hG))
    (hEnLb : auth.authStore.IsAuthEnabled.specLb (GF := GF))
    (hRevLb : auth.authStore.Revision.specLb (GF := GF))
    (hAdminLb : auth.authStore.IsAdminPermitted.specLb (GF := GF) (hG := hG))
    (hPutLb : auth.authStore.IsPutPermitted.specLb (GF := GF) (hG := hG))
    (hEnableB : auth.authStore.AuthEnable.specTB (GF := GF) (hG := hG))
    (hUserAddB : auth.authStore.UserAdd.specTSureB (GF := GF) (hG := hG))
    (hRoleAddB : auth.authStore.RoleAdd.specTB (GF := GF) (hG := hG))
    (hUserGrantRoleB : auth.authStore.UserGrantRole.specTB (GF := GF) (hG := hG))
    (hRoleGrantPermissionB : auth.authStore.RoleGrantPermission.specTB (GF := GF) (hG := hG))
    (hAuthnB : auth.authStore.Authenticate.specTB (GF := GF) (hG := hG))
    (hDisableB : auth.authStore.AuthDisable.specTB (GF := GF) (hG := hG))
    (hUserDeleteB : auth.authStore.UserDelete.specTB (GF := GF) (hG := hG))
    (hChangePasswordB : auth.authStore.UserChangePassword.specTB (GF := GF) (hG := hG))
    (hUserRevokeRoleB : auth.authStore.UserRevokeRole.specTB (GF := GF) (hG := hG))
    (hRoleDeleteB : auth.authStore.RoleDelete.specTB (GF := GF) (hG := hG))
    (hRoleRevokePermissionB : auth.authStore.RoleRevokePermission.specTB (GF := GF) (hG := hG))
    (hQueriesB : apply.authQueryLaws (GF := GF) (hG := hG))
    (hCP : auth.authStore.CheckPassword.spec (GF := GF) (hG := hG))
    (hGT : auth.authStore.GenTokenPrefix.spec (GF := GF) (hG := hG))
    (rLk : schema.authBatchTx.Lock.spec (GF := GF) (hG := hG))
    (rUn : schema.authBatchTx.Unlock.spec (GF := GF) (hG := hG))
    (rPU : schema.authBatchTx.UnsafePutUser.spec (GF := GF) (hG := hG))
    (rDU : schema.authBatchTx.UnsafeDeleteUser.spec (GF := GF) (hG := hG))
    (rPR : schema.authBatchTx.UnsafePutRole.spec (GF := GF) (hG := hG))
    (rDR : schema.authBatchTx.UnsafeDeleteRole.spec (GF := GF) (hG := hG))
    (rSE : schema.authBatchTx.UnsafeSaveAuthEnabled.spec (GF := GF) (hG := hG))
    (rSR : schema.authBatchTx.UnsafeSaveAuthRevision.spec (GF := GF) (hG := hG))
    (rGU : schema.authBatchTx.UnsafeGetUser.spec (GF := GF) (hG := hG))
    (rGR : schema.authBatchTx.UnsafeGetRole.spec (GF := GF) (hG := hG))
    (rEn : schema.authBatchTx.UnsafeReadAuthEnabled.spec (GF := GF) (hG := hG))
    (rRev : schema.authBatchTx.UnsafeReadAuthRevision.spec (GF := GF) (hG := hG))
    (rGA : schema.authBatchTx.UnsafeGetAllUsers.spec (GF := GF) (hG := hG))
    (rBTs : schema.authBackend.BatchTx.spec (GF := GF) (hG := hG))
    (rFCs : schema.authBackend.ForceCommit.spec (GF := GF) (hG := hG))
    (rGUb : schema.authBackend.GetUser.spec (GF := GF) (hG := hG))
    (rGRb : schema.authBackend.GetRole.spec (GF := GF) (hG := hG))
    (rGAb : schema.authBackend.GetAllUsers.spec (GF := GF) (hG := hG))
    (rGARs : schema.authBackend.GetAllRoles.spec (GF := GF) (hG := hG))
    (rBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (rFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (rRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (rRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (rRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (rURr : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (rFEr : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (rLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (rUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (rCm : backend.batchTxBuffered.Commit.spec (GF := GF) (hG := hG))
    (rUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (rDel : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (rUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (rFE : backend.batchTxBuffered.UnsafeForEach.spec (GF := GF) (hG := hG))
    (rID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (rName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (rSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (rRTs : schema.authBackend.ReadTx.spec (GF := GF) (hG := hG))
    (rRLs : schema.authReadTx.RLock.spec (GF := GF) (hG := hG))
    (rRUs : schema.authReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (rGUt : schema.authReadTx.UnsafeGetUser.spec (GF := GF) (hG := hG))
    (rGRt : schema.authReadTx.UnsafeGetRole.spec (GF := GF) (hG := hG))
    (rEnt : schema.authReadTx.UnsafeReadAuthEnabled.spec (GF := GF) (hG := hG))
    (rRevt : schema.authReadTx.UnsafeReadAuthRevision.spec (GF := GF) (hG := hG))
    (rGAt : schema.authReadTx.UnsafeGetAllUsers.spec (GF := GF) (hG := hG))
    (rCABs : schema.authBackend.CreateAuthBuckets.spec (GF := GF) (hG := hG))
    (rLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (rCB : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (tp : GoInterface) (γa : auth.AuthNames) (A : IProp GF) :
    auth.tokenProviderOkA tp (.on γa) A ∗ A ∗ auth.authBootFresh γa ∗
      ghostMapAuth γa.tok 1 (∅ : GMap GoString GoString) ⊢
      authStoreKitH (GF := GF) (.on γa) tp := by
  iintro ⟨#HtpA, HA, Hboot, Hfr⟩
  iunfold authStoreKitH
  iexists iprop(A ∗ auth.authBootFresh γa ∗ ghostMapAuth γa.tok 1 (∅ : GMap GoString GoString))
  iframe HA Hboot Hfr
  iintro !> %lg %ab %abl %d %W %Pk %qo %r %cost %Pr %hsR %stR %Φ !> ⟨⟨HA, Hboot, Hfr⟩, #Hpkg, #Hlg, #Hbpkg, #Hspkg, %HRB,
    %Htp, %Hab, #Habbe, #Hablg, #HB, #HkW, Hopen, Hhook, Hwb, Hrbo, HkIn, %Hr, %Hhas⟩ HΦ
  -- (#92 auth-on recovery) the history the store starts at: a first start's after its commit, or a restart's
  have hhR : auth.authRestartHist hsR stR := by
    rcases Hr with ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, h⟩
    · exact auth.authRestartHist_boot
    · exact h
  -- (no-mode N3 m5a, item 2) the boot authorities at the history the buckets hold: `[bootState]` over
  -- empty buckets (a first start), `[bootState, bump bootState]` over a restart's (`authBucketsAt srvAuthSt0`)
  ihave Hst : |==> ∃ (hs0 : List auth.AuthState) (st0 : auth.AuthState),
        ⌜hs0.getLast? = some st0 ∧ ((hs0 = [auth.bootState] ∧ st0 = auth.bootState ∧
            (r.lookup go!"auth").getD ∅ = ∅ ∧ (r.lookup go!"authUsers").getD ∅ = ∅ ∧
            (r.lookup go!"authRoles").getD ∅ = ∅ ∧ hsR = [auth.bootState, auth.bump auth.bootState] ∧
            stR = auth.bump auth.bootState) ∨
          (hs0 = hsR ∧ st0 = stR ∧ authBucketsAt st0 r))⌝ ∗
        auth.authOwn (.on γa) hs0 ∗ auth.authStoreInit γa hs0 st0 ∗ auth.authLockI (.on γa) st0 ∗
        auth.capAuth γa hsR ∗
        (∀ _h : st0.revision = 0, auth.capNext (.on γa) hs0 (auth.bump st0)) ∗
        (∃ γ0 : auth.AuthBkNames, ghostVar γa.bk 1 γ0) ∗ auth.authSucc γa ∗
        auth.authPubQ γa (1 : Qp).half 0 $$ [Hboot]
  · rcases Hr with ⟨Hr1, Hr2, Hr3, Hr4, Hr5⟩ | ⟨-, Hr, -⟩
    · subst Hr4 Hr5
      imod (auth.authBoot_given (GF := GF) γa) $$ Hboot with ⟨Hown, Hcur, HI, Hcap, #Hcn, Hbk, Hsucc, HpubQ⟩
      imodintro
      iexists [auth.bootState], auth.bootState
      iframe Hown Hcur HI Hcap Hbk HpubQ
      isplitr
      · ipureintro
        exact ⟨rfl, Or.inl ⟨rfl, rfl, Hr1.resolve_right (fun h => nomatch h.1), Hr2, Hr3, rfl, rfl⟩⟩
      isplitr
      · iintro %_; iexact Hcn
      unfold auth.authSucc; iexact Hsucc
    · -- (#92 auth-on recovery) the boot authorities advanced to the recovered history (codex-1's
      -- `authBoot_givenHist`)
      imod (auth.authBoot_givenHist (GF := GF) γa hsR stR hhR.1 hhR.2.1 hhR.2.2.1) $$ Hboot with
        ⟨Hown, Hcur, HI, Hcap, Hbk, Hsucc, HpubQ⟩
      imodintro
      iexists hsR, stR
      iframe Hown Hcur HI Hcap Hbk HpubQ Hsucc
      isplitr
      · ipureintro; exact ⟨hhR.2.1, Or.inr ⟨rfl, rfl, Hr⟩⟩
      iintro %h; exfalso; exact hhR.2.2.2.2.1 h
  imod Hst with ⟨%hs0, %st0, %Hst0, Hown, Hcur, HI, Hcap, #Hcn, ⟨%γ0, Hbk⟩, Hsucc, HpubQ⟩
  simp only [authKitIn]
  icases HkIn with ⟨HopQ, Hslots0, Hwb3, Hwb4⟩
  -- (auth-schema-fix F1) the boot's four write-back tokens: the kit's two and `authKitIn`'s two
  icases ownToks_add_1 1 1 d.γB.wb $$ Hwb with ⟨Hwb1, Hwb2⟩
  ihave Hwb1 : backend.wbTok d.γB $$ [Hwb1]
  · iunfold backend.wbTok; iexact Hwb1
  ihave Hwb2 : backend.wbTok d.γB $$ [Hwb2]
  · iunfold backend.wbTok; iexact Hwb2
  -- (auth-schema-srv A7) D22's `authSchemaSrv`, of its realization
  -- (D67 lead 22) at the lock's `Pr`: the boot contract's right `kitRb Pr` gives `Pr`'s update (`kitRb_Pr`)
  iunfold authKitWin at HkW
  icases HkW with ⟨#Hcr, #HsR⟩
  ihave #HD := authReal.real_srvP rLk rUn rPU rDU rPR rDR rSE rSR rGU rGR rEn rRev rGA rBTs rFCs rGUb rGRb rGAb
    rGARs rBT rFC rRT rRL rRU rURr rFEr rLI rUL rCm rUP rDel rUR rFE rID rName rSafe HRB rRTs rRLs rRUs rGUt
    rGRt rEnt rRevt rGAt rCABs rLO rCB Pr (kitRb Pr) (kitRb_Pr Pr) $$ [$Hbpkg $Hspkg]
  -- (E2k) the fuel at the history the store starts at (#92: `hsR`, from no receipt)
  imod (auth.authFuel_restart (GF := GF) hsR stR hhR) with Hfu
  iunfold authReal.authSchemaSrvP at HD
  ihave HD' := HD $$ %γa %lg %abl %d %W %Pk %qo %r %st0 [] [] [] [] HB Hcr Hopen HopQ Hslots0 Hhook Hrbo
    Hsucc HI HpubQ
  · iapply zapLoggerOk_ne_null; iexact Hlg
  · ipureintro
    rcases Hst0 with ⟨-, ⟨-, rfl, H1, H2, H3, -⟩ | ⟨-, -, H⟩⟩
    · exact Or.inl ⟨rfl, H1, H2, H3⟩
    · exact Or.inr H
  · iunfold ablOn; iframe Habbe Hablg
  · ipureintro; exact Hhas
  imod HD' with ⟨%R, %P, %f, %Pre, %Q, %Post, %γc, #Hrdok, Hcu, #HwokR, #HwAt, #HLend, #HCreate, HT, Hpt,
    #Hlife, Hcs, HRs, Hback, #Hsnap⟩
  -- (the Prove step) the current backend's names, set to the new backend's: the store's half and
  -- the apply thread's
  imod (ghostVar_update γc γa.bk γ0) $$ Hbk with Hbk
  icases (ghostVar_split_half γa.bk 1 γc).1 $$ Hbk with ⟨Hbk, Hbk'⟩
  subst Hab
  -- (R-D2, 2026-11-04) the store hands out `authRdN - 1` readers, each with its ticket for the
  -- store's currency, and no more (`auth.authRdTotal`)
  -- (D67 lead 22) the first commit's right: `kitRb Pr` at revision `0`, value `1` (`revAfter`)
  ihave #HRb0 : □ ∀ sta : auth.AuthState, ⌜sta.revision = 0⌝ -∗ auth.saveRevRb (kitRb Pr) (.on γa) sta $$ []
  · iintro !> %sta %h0
    iunfold auth.saveRevRb
    iintro !> %x %hx
    iunfold kitRb
    iframe HsR
    ipureintro
    simp only [auth.revAfter] at hx
    exact ⟨x, rfl, h0, by omega⟩
  have hR : backend.authRdN - 1 ≤ Int.toNat sync.rwmutex.actualMaxReaders := by
    rw [sync.rwmutex.actualMaxReaders_unseal]; unfold backend.authRdN; decide
  wp_apply (auth.NewAuthStore.wp_proofOnT h_Warn h_Int h_Revision h_commit h_metrics h_refresh lg
      (authBkIface abl) tp cost
      (interface.mk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.authBackend.ty)
        #abl) γa γc R P f (iprop(auth.authWTok γc ∗ backend.plHook d.γB func.nil)) (backend.wbTok d.γB) A Pre Q Post hs0 st0 Hst0.1
      (by rcases Hst0 with ⟨-, ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩⟩
          · exact auth.bootState_permsFit
          · exact hhR.2.2.2.1)
      (by rcases Hst0 with ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
          · exact ⟨auth.bootState, List.mem_singleton_self _, rfl⟩
          · exact auth.authRestartHist_empty hhR)
      (backend.authRdN - 1) hR (RbA := kitRb Pr))
    $$ [$Hpkg $Hrdok Hbk $Hcu $HwokR $HRb0 $HCreate $HT $Hwb1 $Hwb2 $Hwb3 $Hwb4 $Hcs $HtpA $HA $Hown $Hcur $Hcn]
    as %st ⟨%stp, %hs', %Hst, #HtpField, #Hinv, HWR, HtpAd, HPost, Hown', %Hhs', #Hbc, #Htot, Hslots⟩
  · iframe; isplitr
    · iexact Hlg
    isplitr
    · ipureintro; rfl
    unfold auth.authBkCur; iexact Hbk
  ihave Hopen := Hback $$ HPost
  iunfold auth.authWRAtT at HWR
  -- (fix (A)) the boot write token back: the write token and the unset hook; (#92) the halves tied
  icases HWR with ⟨⟨Hbe, -⟩, ⟨HT', Hhook⟩, HX⟩
  -- (E2k) the history the store starts at, `hsR`: a first start's after its commit (revision `0`), a
  -- restart's unchanged (revision not `0`)
  have hhs' : hs' = hsR := by
    rcases Hst0 with ⟨-, ⟨rfl, rfl, -, -, -, h4, -⟩ | ⟨rfl, rfl, -⟩⟩ <;> rcases Hhs' with ⟨h1, h⟩ | ⟨h1, h⟩
    · exact absurd rfl h1
    · rw [h, h4]; rfl
    · exact h
    · exact absurd h1 hhR.2.2.2.2.1
  ihave ⟨#HisReq, #HisAuth⟩ := authSrvContracts_on hCtx hTLS hPut hRange hDel hAdmin hEn h_Revision
    stp R γa $$ [$Hpkg $Hinv]
  -- (E3l) the store's checks at the latest state, of its invariant
  ihave #HstL : authStoreLatestM (.on γa) (auth.authIface stp) (auth.authRd stp R (.on γa)) stp
    $$ []
  · simp only [authStoreLatestM]
    iintro !> %γc'
    iapply apply.isAuthStoreL_of_authInv hPutL hRangeL hDelL hAdminL stp R (.on γa) γc'
      $$ [$Hpkg $Hinv]
  -- (E3s) the range check at a reader's lower bound, of its invariant
  ihave #HstLb : authStoreLbM (.on γa) (auth.authIface stp) (auth.authRd stp R (.on γa)) $$ []
  · unfold authStoreLbM
    iintro !> %n #Hlb
    isplitr
    · iapply apply.isAuthStoreRangeLb_of_authInv hRangeLb stp R (.on γa) n $$ [$Hpkg $Hinv $Hlb]
    -- (the lease-src plan) the lease checks' methods at the same lower bound
    isplitr
    · iapply isAuthStoreLeaseLb_of_authInv hEnLb hRevLb hAdminLb hPutLb hRangeLb stp R (.on γa) n
        $$ [$Hpkg $Hinv $Hlb]
    -- (auth-guard-completeness) the range check with why it refused
    · iapply apply.isAuthStoreRangeLbR_of_authInv hRangeLbR stp R (.on γa) n $$ [$Hpkg $Hinv $Hlb]
  -- (E3t) publication, of its invariant
  ihave #HstPub := authPublishM_of_authInv stp R γa $$ Hinv
  -- (E3zb) the request side bound to the request context's token, of its invariant
  ihave #HbB := isReqAuthBound_of_authInv hEnLb hCtx hAdminLbO stp R (.on γa) $$ [$Hpkg $Hinv]
  subst hs'
  -- (E3l) the store's admin steps, keeping its backend, at the server's admin resource; (E3n) at
  -- whichever post-lock hook the server freezes
  ihave HAR : authApplyResPre (.on γa) stp stR d (auth.authRd stp R (.on γa)) $$ [Hown' Hfu HT' Hbk' Hpt HX HtpAd Hfr]
  · unfold authApplyResPre
    iexists hsR, P, f, γc, (authBkIface abl)
    iunfold auth.authOwnFu
    iframe Hown' Hfu HX HtpAd Hfr Hpt
    isplitr
    · iexists abl, lg
      isplitr
      · ipureintro; rfl
      iunfold ablOn; iframe Habbe Hablg
    isplitl [HT' Hbk']
    · iunfold auth.authWHeld; iframe HT'; unfold auth.authBkCur; iexact Hbk'
    isplitr
    · iexists (backend.bOpen d.γB authOpenQ); iexact Hlife
    isplitr
    · ipureintro; exact hhR.2.1
    isplitr
    · iunfold authStepsAtHook
      iintro !> %W' %Pk' %f' #HB' #Hhk' %Hf'
      ihave #Hwa : authWBackendAt d.be (.on γa) Pk' f' (auth.authWTok γc) (backend.wbTok d.γB) $$ []
      · iunfold authWBackendAt
        iintro !> %abl' %lg' #Hb #Hl
        iapply auth.authWBackendOk_of_R
        -- (D67 step 3b) boundary: the hook's contract lends `d`'s read; the admin steps take it at the default
        iapply (auth.authWBackendOkR_unlend (BL := backend.rtHeldBL d.γB d.P d.be))
        ihave #HwAt := authWAtHook_write _ _ _ $$ HwAt
        iapply HwAt $$ %abl' %lg' %W' %Pk' %f' [] HB' Hhk' []
        · iunfold ablOn; iframe Hb Hl
        ipureintro; exact Hf'
      iframe Hwa
      -- (I-A, I-L) the steps with the contract outside their resource (`authStepsX_adminW`)
      iapply (authStepsX_adminW hEnableB hUserAddB hRoleAddB hUserGrantRoleB
        hRoleGrantPermissionB hAuthnB hDisableB hUserDeleteB hChangePasswordB hUserRevokeRoleB hRoleDeleteB hRoleRevokePermissionB hQueriesB stp R (.on γa) d.be Pk' f' (auth.authWTok γc) (backend.wbTok d.γB))
      iframe Hpkg Hinv
      isplitr
      · iapply getUserAt_of_wbAt; iexact Hwa
      iintro !> %_; iexact Hwa
    -- (P6.2) what an install needs: the lifecycle at the backend's open share, the hook clause,
    -- the admin steps at any backend
    ihave #Htot' := Htot
    iunfold auth.authRdTotal at Htot'
    icases Htot' with ⟨-, #Hci⟩
    iunfold authInstallPre
    iframe Hlife HwAt HLend Hci
    iunfold authStepsAny
    isplitr
    · iexists R; iframe Hinv; ipureintro; rfl
    iintro !> %G' %bel %Pk' %f' %T' %Wb' %_ #Hgu #Hwr
    iapply (authStepsX_adminW hEnableB hUserAddB hRoleAddB hUserGrantRoleB
        hRoleGrantPermissionB hAuthnB hDisableB hUserDeleteB hChangePasswordB hUserRevokeRoleB hRoleDeleteB hRoleRevokePermissionB hQueriesB stp R (.on γa) bel Pk' f' T' Wb')
    iframe Hpkg Hinv Hgu Hwr
  iapply HΦ
  isplitl []
  · iexists stp, R; iframe HtpField Hinv; ipureintro; exact Hst
  iframe Hopen Hhook
  isplitr
  · simp only [authKitOut]; itrivial
  iexists (auth.authRd stp R (.on γa)), stp
  subst Hst
  iframe HisReq HisAuth HstL HstLb HstPub HAR
  isplitr
  · ipureintro; rfl
  isplitl [Hbe]
  · iunfold authBeOn
    iexists abl, lg
    iframe Hbe Habbe Hablg
    iapply zapLoggerOk_ne_null; iexact Hlg
  isplitl [Hslots HRs]
  · ihave Hsl := BigSepL.bigSepL_sep_eqv.2 $$ [Hslots HRs]
    · iframe Hslots HRs
    unfold authRdSupply
    iapply (replicate_mono _ (auth.authRd stp R (.on γa)) _
      (by iintro ⟨⟨He, Hc, Hb⟩, HR⟩; unfold auth.authRd; iframe He Hc Hb HR)) $$ Hsl
  isplitr
  · iintro !> -; iexact HbB
  isplitl [Hcap]
  · unfold authCapM
    isplitl [Hcap]
    · iexact Hcap
    iexists R; iexact Hinv
  -- (R-D2, 2026-11-04) the abandoned store: every reader's ticket, the apply thread's write side and
  -- its backend's lifecycle at the realization's share
  isplitr
  · iunfold authAbandonM
    iintro !> %st HRDs HAR
    unfold authRdSupply authOpenM
    simp only [authApplyResPre]
    icases HAR with ⟨%hs0, %P0, %f00, %T, %be0, -, -, -, HW, -, Hpt, -, -, -, -, HIP⟩
    iunfold authInstallPre at HIP
    icases HIP with ⟨#Hlife, -⟩
    iapply (auth.authRd_abandon stp R γa (backend.authRdN - 1) T) $$ Htot HRDs HW Hpt Hlife
  -- (D22 J1a) the mode is `on`: no `Recover` clause
  isplitr
  · iintro !> %Hm
    exfalso; cases Hm
  -- nor a `Close` clause (R2b-3d stage 5b)
  isplitr
  · iintro !> %Hm
    exfalso; cases Hm
  -- (decision 8) the snapshot clause: the invariant and `authSchemaSrv`'s clause, at `R`
  isplitr
  · unfold authSnapKitM
    iexists R
    iframe Hinv Hsnap
    ipureintro; rfl
  iintro !> -
  iframe Hbc
  iapply authnStoreOk_of_authInv hCP hGT h_Revision stp R (.on γa) rfl $$ [$Hpkg $Hinv]

set_option maxRecDepth 16384 in
/-- **The kit in the mode `on γa`, at the lock's `Pr`** (`authStoreKitH_on` at the first start's history,
`authStoreKitP_of_H`). -/
theorem authStoreKitP_on
    (h_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (h_Int : zap.Int'.spec (GF := GF) (hG := hG))
    (h_Revision : auth.authStore.Revision.spec (GF := GF) (hG := hG))
    (h_commit : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_metrics : auth.authStore.setupMetricsReporter.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (hCtx : auth.authStore.AuthInfoFromCtx.spec (GF := GF) (hG := hG))
    (hAdminLbO : auth.authStore.IsAdminPermitted.specLbO (GF := GF) (hG := hG))
    (hTLS : auth.authStore.AuthInfoFromTLS.spec (GF := GF) (hG := hG))
    (hPut : auth.authStore.IsPutPermitted.spec (GF := GF) (hG := hG))
    (hRange : auth.authStore.IsRangePermitted.spec (GF := GF) (hG := hG))
    (hDel : auth.authStore.IsDeleteRangePermitted.spec (GF := GF) (hG := hG))
    (hAdmin : auth.authStore.IsAdminPermitted.spec (GF := GF) (hG := hG))
    (hEn : auth.authStore.IsAuthEnabled.spec (GF := GF) (hG := hG))
    (hPutL : auth.authStore.IsPutPermitted.specL (GF := GF) (hG := hG))
    (hRangeL : auth.authStore.IsRangePermitted.specL (GF := GF) (hG := hG))
    (hDelL : auth.authStore.IsDeleteRangePermitted.specL (GF := GF) (hG := hG))
    (hAdminL : auth.authStore.IsAdminPermitted.specL (GF := GF) (hG := hG))
    (hRangeLb : auth.authStore.IsRangePermitted.specLb (GF := GF) (hG := hG))
    (hRangeLbR : auth.authStore.IsRangePermitted.specLbR (GF := GF) (hG := hG))
    (hEnLb : auth.authStore.IsAuthEnabled.specLb (GF := GF))
    (hRevLb : auth.authStore.Revision.specLb (GF := GF))
    (hAdminLb : auth.authStore.IsAdminPermitted.specLb (GF := GF) (hG := hG))
    (hPutLb : auth.authStore.IsPutPermitted.specLb (GF := GF) (hG := hG))
    (hEnableB : auth.authStore.AuthEnable.specTB (GF := GF) (hG := hG))
    (hUserAddB : auth.authStore.UserAdd.specTSureB (GF := GF) (hG := hG))
    (hRoleAddB : auth.authStore.RoleAdd.specTB (GF := GF) (hG := hG))
    (hUserGrantRoleB : auth.authStore.UserGrantRole.specTB (GF := GF) (hG := hG))
    (hRoleGrantPermissionB : auth.authStore.RoleGrantPermission.specTB (GF := GF) (hG := hG))
    (hAuthnB : auth.authStore.Authenticate.specTB (GF := GF) (hG := hG))
    (hDisableB : auth.authStore.AuthDisable.specTB (GF := GF) (hG := hG))
    (hUserDeleteB : auth.authStore.UserDelete.specTB (GF := GF) (hG := hG))
    (hChangePasswordB : auth.authStore.UserChangePassword.specTB (GF := GF) (hG := hG))
    (hUserRevokeRoleB : auth.authStore.UserRevokeRole.specTB (GF := GF) (hG := hG))
    (hRoleDeleteB : auth.authStore.RoleDelete.specTB (GF := GF) (hG := hG))
    (hRoleRevokePermissionB : auth.authStore.RoleRevokePermission.specTB (GF := GF) (hG := hG))
    (hQueriesB : apply.authQueryLaws (GF := GF) (hG := hG))
    (hCP : auth.authStore.CheckPassword.spec (GF := GF) (hG := hG))
    (hGT : auth.authStore.GenTokenPrefix.spec (GF := GF) (hG := hG))
    (rLk : schema.authBatchTx.Lock.spec (GF := GF) (hG := hG))
    (rUn : schema.authBatchTx.Unlock.spec (GF := GF) (hG := hG))
    (rPU : schema.authBatchTx.UnsafePutUser.spec (GF := GF) (hG := hG))
    (rDU : schema.authBatchTx.UnsafeDeleteUser.spec (GF := GF) (hG := hG))
    (rPR : schema.authBatchTx.UnsafePutRole.spec (GF := GF) (hG := hG))
    (rDR : schema.authBatchTx.UnsafeDeleteRole.spec (GF := GF) (hG := hG))
    (rSE : schema.authBatchTx.UnsafeSaveAuthEnabled.spec (GF := GF) (hG := hG))
    (rSR : schema.authBatchTx.UnsafeSaveAuthRevision.spec (GF := GF) (hG := hG))
    (rGU : schema.authBatchTx.UnsafeGetUser.spec (GF := GF) (hG := hG))
    (rGR : schema.authBatchTx.UnsafeGetRole.spec (GF := GF) (hG := hG))
    (rEn : schema.authBatchTx.UnsafeReadAuthEnabled.spec (GF := GF) (hG := hG))
    (rRev : schema.authBatchTx.UnsafeReadAuthRevision.spec (GF := GF) (hG := hG))
    (rGA : schema.authBatchTx.UnsafeGetAllUsers.spec (GF := GF) (hG := hG))
    (rBTs : schema.authBackend.BatchTx.spec (GF := GF) (hG := hG))
    (rFCs : schema.authBackend.ForceCommit.spec (GF := GF) (hG := hG))
    (rGUb : schema.authBackend.GetUser.spec (GF := GF) (hG := hG))
    (rGRb : schema.authBackend.GetRole.spec (GF := GF) (hG := hG))
    (rGAb : schema.authBackend.GetAllUsers.spec (GF := GF) (hG := hG))
    (rGARs : schema.authBackend.GetAllRoles.spec (GF := GF) (hG := hG))
    (rBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (rFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (rRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (rRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (rRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (rURr : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (rFEr : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (rLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (rUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (rCm : backend.batchTxBuffered.Commit.spec (GF := GF) (hG := hG))
    (rUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (rDel : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (rUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (rFE : backend.batchTxBuffered.UnsafeForEach.spec (GF := GF) (hG := hG))
    (rID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (rName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (rSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (rRTs : schema.authBackend.ReadTx.spec (GF := GF) (hG := hG))
    (rRLs : schema.authReadTx.RLock.spec (GF := GF) (hG := hG))
    (rRUs : schema.authReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (rGUt : schema.authReadTx.UnsafeGetUser.spec (GF := GF) (hG := hG))
    (rGRt : schema.authReadTx.UnsafeGetRole.spec (GF := GF) (hG := hG))
    (rEnt : schema.authReadTx.UnsafeReadAuthEnabled.spec (GF := GF) (hG := hG))
    (rRevt : schema.authReadTx.UnsafeReadAuthRevision.spec (GF := GF) (hG := hG))
    (rGAt : schema.authReadTx.UnsafeGetAllUsers.spec (GF := GF) (hG := hG))
    (rCABs : schema.authBackend.CreateAuthBuckets.spec (GF := GF) (hG := hG))
    (rLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (rCB : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (tp : GoInterface) (γa : auth.AuthNames) (A : IProp GF) :
    auth.tokenProviderOkA tp (.on γa) A ∗ A ∗ auth.authBootFresh γa ∗
      ghostMapAuth γa.tok 1 (∅ : GMap GoString GoString) ⊢
      authStoreKitP (GF := GF) (.on γa) tp := by
  iintro H
  iapply authStoreKitP_of_H
  iapply (authStoreKitH_on h_Warn h_Int h_Revision h_commit h_metrics h_refresh hCtx hAdminLbO hTLS hPut hRange hDel hAdmin hEn hPutL hRangeL hDelL hAdminL hRangeLb hRangeLbR hEnLb hRevLb hAdminLb hPutLb hEnableB hUserAddB hRoleAddB hUserGrantRoleB hRoleGrantPermissionB hAuthnB hDisableB hUserDeleteB hChangePasswordB hUserRevokeRoleB hRoleDeleteB hRoleRevokePermissionB hQueriesB hCP hGT rLk rUn rPU rDU rPR rDR rSE rSR rGU rGR rEn rRev rGA rBTs rFCs rGUb rGRb rGAb rGARs rBT rFC rRT rRL rRU rURr rFEr rLI rUL rCm rUP rDel rUR rFE rID rName rSafe rRTs rRLs rRUs rGUt rGRt rEnt rRevt rGAt rCABs rLO rCB tp γa A) $$ H

/-- **The kit in the mode `on γa`** (`authStoreKitP_on` at `Pr := True`, `authStoreKit_of_P`). -/
theorem authStoreKit_on
    (h_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (h_Int : zap.Int'.spec (GF := GF) (hG := hG))
    (h_Revision : auth.authStore.Revision.spec (GF := GF) (hG := hG))
    (h_commit : auth.authStore.commitRevision.spec (GF := GF) (hG := hG))
    (h_metrics : auth.authStore.setupMetricsReporter.spec (GF := GF) (hG := hG))
    (h_refresh : auth.authStore.refreshRangePermCache.spec (GF := GF) (hG := hG))
    (hCtx : auth.authStore.AuthInfoFromCtx.spec (GF := GF) (hG := hG))
    (hAdminLbO : auth.authStore.IsAdminPermitted.specLbO (GF := GF) (hG := hG))
    (hTLS : auth.authStore.AuthInfoFromTLS.spec (GF := GF) (hG := hG))
    (hPut : auth.authStore.IsPutPermitted.spec (GF := GF) (hG := hG))
    (hRange : auth.authStore.IsRangePermitted.spec (GF := GF) (hG := hG))
    (hDel : auth.authStore.IsDeleteRangePermitted.spec (GF := GF) (hG := hG))
    (hAdmin : auth.authStore.IsAdminPermitted.spec (GF := GF) (hG := hG))
    (hEn : auth.authStore.IsAuthEnabled.spec (GF := GF) (hG := hG))
    (hPutL : auth.authStore.IsPutPermitted.specL (GF := GF) (hG := hG))
    (hRangeL : auth.authStore.IsRangePermitted.specL (GF := GF) (hG := hG))
    (hDelL : auth.authStore.IsDeleteRangePermitted.specL (GF := GF) (hG := hG))
    (hAdminL : auth.authStore.IsAdminPermitted.specL (GF := GF) (hG := hG))
    (hRangeLb : auth.authStore.IsRangePermitted.specLb (GF := GF) (hG := hG))
    (hRangeLbR : auth.authStore.IsRangePermitted.specLbR (GF := GF) (hG := hG))
    (hEnLb : auth.authStore.IsAuthEnabled.specLb (GF := GF))
    (hRevLb : auth.authStore.Revision.specLb (GF := GF))
    (hAdminLb : auth.authStore.IsAdminPermitted.specLb (GF := GF) (hG := hG))
    (hPutLb : auth.authStore.IsPutPermitted.specLb (GF := GF) (hG := hG))
    (hEnableB : auth.authStore.AuthEnable.specTB (GF := GF) (hG := hG))
    (hUserAddB : auth.authStore.UserAdd.specTSureB (GF := GF) (hG := hG))
    (hRoleAddB : auth.authStore.RoleAdd.specTB (GF := GF) (hG := hG))
    (hUserGrantRoleB : auth.authStore.UserGrantRole.specTB (GF := GF) (hG := hG))
    (hRoleGrantPermissionB : auth.authStore.RoleGrantPermission.specTB (GF := GF) (hG := hG))
    (hAuthnB : auth.authStore.Authenticate.specTB (GF := GF) (hG := hG))
    (hDisableB : auth.authStore.AuthDisable.specTB (GF := GF) (hG := hG))
    (hUserDeleteB : auth.authStore.UserDelete.specTB (GF := GF) (hG := hG))
    (hChangePasswordB : auth.authStore.UserChangePassword.specTB (GF := GF) (hG := hG))
    (hUserRevokeRoleB : auth.authStore.UserRevokeRole.specTB (GF := GF) (hG := hG))
    (hRoleDeleteB : auth.authStore.RoleDelete.specTB (GF := GF) (hG := hG))
    (hRoleRevokePermissionB : auth.authStore.RoleRevokePermission.specTB (GF := GF) (hG := hG))
    (hQueriesB : apply.authQueryLaws (GF := GF) (hG := hG))
    (hCP : auth.authStore.CheckPassword.spec (GF := GF) (hG := hG))
    (hGT : auth.authStore.GenTokenPrefix.spec (GF := GF) (hG := hG))
    (rLk : schema.authBatchTx.Lock.spec (GF := GF) (hG := hG))
    (rUn : schema.authBatchTx.Unlock.spec (GF := GF) (hG := hG))
    (rPU : schema.authBatchTx.UnsafePutUser.spec (GF := GF) (hG := hG))
    (rDU : schema.authBatchTx.UnsafeDeleteUser.spec (GF := GF) (hG := hG))
    (rPR : schema.authBatchTx.UnsafePutRole.spec (GF := GF) (hG := hG))
    (rDR : schema.authBatchTx.UnsafeDeleteRole.spec (GF := GF) (hG := hG))
    (rSE : schema.authBatchTx.UnsafeSaveAuthEnabled.spec (GF := GF) (hG := hG))
    (rSR : schema.authBatchTx.UnsafeSaveAuthRevision.spec (GF := GF) (hG := hG))
    (rGU : schema.authBatchTx.UnsafeGetUser.spec (GF := GF) (hG := hG))
    (rGR : schema.authBatchTx.UnsafeGetRole.spec (GF := GF) (hG := hG))
    (rEn : schema.authBatchTx.UnsafeReadAuthEnabled.spec (GF := GF) (hG := hG))
    (rRev : schema.authBatchTx.UnsafeReadAuthRevision.spec (GF := GF) (hG := hG))
    (rGA : schema.authBatchTx.UnsafeGetAllUsers.spec (GF := GF) (hG := hG))
    (rBTs : schema.authBackend.BatchTx.spec (GF := GF) (hG := hG))
    (rFCs : schema.authBackend.ForceCommit.spec (GF := GF) (hG := hG))
    (rGUb : schema.authBackend.GetUser.spec (GF := GF) (hG := hG))
    (rGRb : schema.authBackend.GetRole.spec (GF := GF) (hG := hG))
    (rGAb : schema.authBackend.GetAllUsers.spec (GF := GF) (hG := hG))
    (rGARs : schema.authBackend.GetAllRoles.spec (GF := GF) (hG := hG))
    (rBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (rFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (rRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (rRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (rRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (rURr : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (rFEr : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (rLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (rUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (rCm : backend.batchTxBuffered.Commit.spec (GF := GF) (hG := hG))
    (rUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (rDel : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (rUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (rFE : backend.batchTxBuffered.UnsafeForEach.spec (GF := GF) (hG := hG))
    (rID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (rName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (rSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (rRTs : schema.authBackend.ReadTx.spec (GF := GF) (hG := hG))
    (rRLs : schema.authReadTx.RLock.spec (GF := GF) (hG := hG))
    (rRUs : schema.authReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (rGUt : schema.authReadTx.UnsafeGetUser.spec (GF := GF) (hG := hG))
    (rGRt : schema.authReadTx.UnsafeGetRole.spec (GF := GF) (hG := hG))
    (rEnt : schema.authReadTx.UnsafeReadAuthEnabled.spec (GF := GF) (hG := hG))
    (rRevt : schema.authReadTx.UnsafeReadAuthRevision.spec (GF := GF) (hG := hG))
    (rGAt : schema.authReadTx.UnsafeGetAllUsers.spec (GF := GF) (hG := hG))
    (rCABs : schema.authBackend.CreateAuthBuckets.spec (GF := GF) (hG := hG))
    (rLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (rCB : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (tp : GoInterface) (γa : auth.AuthNames) (A : IProp GF) :
    auth.tokenProviderOkA tp (.on γa) A ∗ A ∗ auth.authBootFresh γa ∗
      ghostMapAuth γa.tok 1 (∅ : GMap GoString GoString) ⊢
      authStoreKit (GF := GF) (.on γa) tp := by
  iintro H
  iapply authStoreKit_of_P
  iapply (authStoreKitP_on h_Warn h_Int h_Revision h_commit h_metrics h_refresh hCtx hAdminLbO hTLS hPut hRange hDel hAdmin hEn hPutL hRangeL hDelL hAdminL hRangeLb hRangeLbR hEnLb hRevLb hAdminLb hPutLb hEnableB hUserAddB hRoleAddB hUserGrantRoleB hRoleGrantPermissionB hAuthnB hDisableB hUserDeleteB hChangePasswordB hUserRevokeRoleB hRoleDeleteB hRoleRevokePermissionB hQueriesB hCP hGT rLk rUn rPU rDU rPR rDR rSE rSR rGU rGR rEn rRev rGA rBTs rFCs rGUb rGRb rGAb rGARs rBT rFC rRT rRL rRU rURr rFEr rLI rUL rCm rUP rDel rUR rFE rID rName rSafe rRTs rRLs rRUs rGUt rGRt rEnt rRevt rGAt rCABs rLO rCB tp γa A) $$ H

/-- **`authSrvTPAtP` gives `authSrvTPAt`** (the kit at `Pr := True`, `authStoreKit_of_P`). -/
theorem authSrvTPAt_of_P (on : Bool) (h : authSrvTPAtP (GF := GF) on) : authSrvTPAt (GF := GF) on := by
  intro lg opts iw ttl γy γa
  iintro %Φ Hpre HΦ
  iapply (h lg opts iw ttl γy γa) $$ [Hpre]
  · iexact Hpre
  iintro !> %tp %err ⟨%H1, H2⟩
  iapply HΦ
  isplitr
  · ipureintro; exact H1
  iintro %he
  imod H2 $$ %he with ⟨%M, %HM, Hk⟩
  imodintro
  iexists M
  isplitr
  · ipureintro; exact HM
  iapply authStoreKit_of_P $$ Hk

/-- **`authSrvTPAtH` gives `authSrvTPAtP`** (#92 auth-on recovery; `authStoreKitP_of_H`). -/
theorem authSrvTPAtP_of_H (on : Bool) (h : authSrvTPAtH (GF := GF) on) : authSrvTPAtP (GF := GF) on := by
  intro lg opts iw ttl γy γa
  iintro %Φ Hpre HΦ
  iapply (h lg opts iw ttl γy γa) $$ [Hpre]
  · iexact Hpre
  iintro !> %tp %err ⟨%H1, H2⟩
  iapply HΦ
  isplitr
  · ipureintro; exact H1
  iintro %he
  imod H2 $$ %he with ⟨%M, %HM, -, Hk⟩
  imodintro
  iexists M
  isplitr
  · ipureintro; exact HM
  iapply authStoreKitP_of_H $$ Hk

/-! ### The kit's resources at `NewServer` (the Prove step's P5), by the mode -/

/-- **The buckets the constructing thread holds idle after the store's construction, by the
mode**: in `on γa` all but the auth ones (which the realization keeps), in the others all. -/
def kitSet (M : auth.AuthMode) (n : GoString) : Prop :=
  match M with
  | .on _ => ¬ authBkts n
  | _ => True

theorem kitSet_of (M : auth.AuthMode) (n : GoString) (h : ¬ authBkts n) : kitSet M n := by
  cases M <;> simp only [kitSet] <;> first | trivial | exact h

/-- **The kit's pre from the constructors' half of the open token, the auth share of the
reader slots and two write-back tokens**: in `on` a quarter of the token, the slots and the tokens
(auth-schema-fix F1: the boot's two beyond the kit's) to the kit, the apply thread keeping
`srvOpenQ` (a quarter); in the others the half kept, the slots dropped and the tokens to the kit
(#89 step 1d.1, 2026-12-05; until then dropped). -/
theorem authKitIn_take (M : auth.AuthMode) (d : mvcc.KBReal) :
    backend.bOpen (GF := GF) d.γB (1 : Qp).half ∗ authRdSlots d ∗ backend.wbTok d.γB ∗
        backend.wbTok d.γB ⊢
      authKitIn M d ∗ backend.bOpen d.γB (srvOpenQ M) := by
  cases M with
  | on γa =>
    simp only [authKitIn, srvOpenQ, authOpenQ]
    iintro ⟨Ho, Hs, Hw1, Hw2⟩
    icases (backend.bOpen_add (GF := GF) d.γB (1 : Qp).half.half (1 : Qp).half.half).1 $$ [Ho]
      with ⟨Ho1, Ho2⟩
    · rw [Qp.half_add_half]; iexact Ho
    iframe Ho1 Hs Ho2 Hw1 Hw2
  | _ =>
    simp only [authKitIn, srvOpenQ]
    iintro ⟨Ho, -, Hw1, Hw2⟩
    iframe Ho Hw1 Hw2

/-- **The idle buckets after the store's construction, by the mode**: the other buckets the
constructing thread kept, with what the kit gives back (`authKitOut`), at the buckets after
`NewAuthStore` (`authBucketsAfter`, which changes only the auth ones). -/
theorem authKitOut_join (M : auth.AuthMode) (d : mvcc.KBReal) (r : GMap GoString backend.BktData) :
    backend.rbOwnIn (GF := GF) d.γB (fun n => ¬ authBkts n) r ∗ authKitOut M d r ⊢
      backend.rbOwnIn d.γB (kitSet M) (authBucketsAfter r) := by
  have hag : ∀ n, ¬ authBkts n → r.lookup n = (authBucketsAfter r).lookup n := by
    intro n hn
    simp only [authBkts, auth.authBkts, not_or] at hn
    simp [authBucketsAfter]
    rw [if_neg (Ne.symm hn.2.2), if_neg (Ne.symm hn.2.1), if_neg (Ne.symm hn.1)]
  iintro ⟨Hn, Hk⟩
  ihave Hn := (backend.rbOwnIn_congr (GF := GF) d.γB _ r (authBucketsAfter r) hag).1 $$ Hn
  cases M with
  | on γa =>
    iapply (backend.rbOwnIn_set (GF := GF) d.γB (fun n => ¬ authBkts n) (kitSet (.on γa)) _
      (fun n => Iff.rfl)).1
    iexact Hn
  | offN γo =>
    simp only [authKitOut]
    ihave H := (backend.rbOwnIn_split_compl (GF := GF) d.γB authBkts _).2 $$ [Hk Hn]
    · iframe Hk Hn
    iapply (backend.rbOwnIn_set (GF := GF) d.γB (fun _ => True) (kitSet (.offN γo)) _
      (fun n => Iff.rfl)).1
    iexact H
  | any =>
    simp only [authKitOut]
    ihave H := (backend.rbOwnIn_split_compl (GF := GF) d.γB authBkts _).2 $$ [Hk Hn]
    · iframe Hk Hn
    iapply (backend.rbOwnIn_set (GF := GF) d.γB (fun _ => True) (kitSet .any) _
      (fun n => Iff.rfl)).1
    iexact H

/-- **The idle buckets after the constructors, as the rest resource holds them**: the cluster's
idle, the others of the mode's rest set (`restSet`) a part. -/
theorem rbOwnIn_kit_rest (M : auth.AuthMode) (γB : backend.BNames) (r : GMap GoString backend.BktData) :
    backend.rbOwnIn (GF := GF) γB (kitSet M) r ⊢
      backend.rbOwnIn γB membership.clusterBkts r ∗ backend.rbPart γB (restSet M) r := by
  have hcl : ∀ n, membership.clusterBkts n → ¬ authBkts n := by
    intro n hc ha
    simp only [membership.clusterBkts, membership.memberBkts] at hc
    simp only [authBkts, auth.authBkts] at ha
    rcases hc with (h | h) | h <;> rcases ha with h' | h' | h' <;> rw [h] at h' <;> exact absurd h' (by decide)
  have hset : ∀ n, kitSet M n ↔ (membership.clusterBkts n ∨ restSet M n) := by
    intro n
    cases M <;> simp only [kitSet, restSet]
    all_goals first
      | exact ⟨fun _ => Classical.em _ |>.elim Or.inl Or.inr, fun _ => trivial⟩
      | exact ⟨fun h => (Classical.em (membership.clusterBkts n)).elim Or.inl
          (fun hc => Or.inr ⟨hc, h⟩), fun h => h.elim (hcl n) And.right⟩
  iintro H
  ihave H := (backend.rbOwnIn_set (GF := GF) γB _ _ r hset).1 $$ H
  icases (backend.rbOwnIn_split (GF := GF) γB _ _ r (fun n h1 h2 => restSet_ncl M n h2 h1)).1 $$ H
    with ⟨Hc, Hr⟩
  iframe Hc
  iapply backend.rbOwnIn_part $$ Hr

/-- After NewLessor the protected lease client is separate. The
constructor can still take exactly the auth buckets. -/
theorem rbOwnIn_auth_split_protected (γB : backend.BNames) (r : backend.Data) :
    backend.rbOwnIn (GF := GF) γB (fun n => n ≠ mvcc.leaseName) r ⊣⊢
      iprop(backend.rbOwnIn γB authBkts r ∗
        backend.rbOwnIn γB (fun n => ¬ authBkts n ∧ n ≠ mvcc.leaseName) r) := by
  have hla : ¬ authBkts mvcc.leaseName := by
    simp [authBkts, auth.authBkts, mvcc.leaseName, go_etcd_io.etcd.server.v3.storage.schema.leaseName]
  have he : ∀ n, n ≠ mvcc.leaseName ↔ authBkts n ∨ (¬ authBkts n ∧ n ≠ mvcc.leaseName) := by
    intro n
    constructor
    · intro hn
      exact (Classical.em (authBkts n)).elim Or.inl (fun h => Or.inr ⟨h, hn⟩)
    rintro (h | h)
    · exact fun he => hla (he ▸ h)
    exact h.2
  refine (backend.rbOwnIn_set γB _ _ r he).trans ?_
  exact backend.rbOwnIn_split γB _ _ r (fun n ha hn => hn.1 ha)

/-- The post-auth buckets with the lease part already protected. -/
theorem authKitOut_join_protected (M : auth.AuthMode) (d : mvcc.KBReal) (r : backend.Data) :
    backend.rbOwnIn (GF := GF) d.γB (fun n => ¬ authBkts n ∧ n ≠ mvcc.leaseName) r ∗
      authKitOut M d r ⊢
    backend.rbOwnIn d.γB (fun n => kitSet M n ∧ n ≠ mvcc.leaseName) (authBucketsAfter r) := by
  have hag : ∀ n, (¬ authBkts n ∧ n ≠ mvcc.leaseName) → r.lookup n = (authBucketsAfter r).lookup n := by
    intro n hn
    have hn := hn.1
    simp only [authBkts, auth.authBkts, not_or] at hn
    simp [authBucketsAfter]
    rw [ite_eq_right (Ne.symm hn.2.2), ite_eq_right (Ne.symm hn.2.1), ite_eq_right (Ne.symm hn.1)]
  iintro ⟨Hn, Hk⟩
  ihave Hn := (backend.rbOwnIn_congr d.γB _ r (authBucketsAfter r) hag).1 $$ Hn
  cases M with
  | on γa =>
    simp only [kitSet]
    iexact Hn
  | offN γo | any =>
    simp only [authKitOut, kitSet, true_and]
    iapply (rbOwnIn_auth_split_protected d.γB _).2
    iframe Hk Hn

theorem rbCell_authBucketsAfter (γB : backend.BNames) (r : backend.Data) :
    backend.rbCell (GF := GF) true γB mvcc.leaseName r ⊢
      backend.rbCell true γB mvcc.leaseName (authBucketsAfter r) := by
  refine (backend.rbCell_congr true γB _ r _ ?_).1
  simp [authBucketsAfter, mvcc.leaseName, go_etcd_io.etcd.server.v3.storage.schema.leaseName]

/-- Reassemble the protected rest part after the constructors, leaving
the membership buckets idle for their readers. -/
theorem rbOwnIn_kit_rest_protected (M : auth.AuthMode) (γB : backend.BNames) (r : backend.Data) :
    backend.rbOwnIn (GF := GF) γB (fun n => kitSet M n ∧ n ≠ mvcc.leaseName) r ∗
      backend.rbCell true γB mvcc.leaseName r ⊢
      backend.rbOwnIn γB membership.clusterBkts r ∗ srvRestPart true M γB r := by
  have hcl : ∀ n, membership.clusterBkts n → ¬ authBkts n := by
    intro n hc ha
    simp only [membership.clusterBkts, membership.memberBkts] at hc
    simp only [authBkts, auth.authBkts] at ha
    rcases hc with (h | h) | h <;> rcases ha with h' | h' | h' <;> rw [h] at h' <;> exact absurd h' (by decide)
  have hls : ¬ membership.clusterBkts mvcc.leaseName := by
    simp [membership.clusterBkts, membership.memberBkts, mvcc.leaseName,
      go_etcd_io.etcd.server.v3.storage.schema.leaseName]
  have hset : ∀ n, (kitSet M n ∧ n ≠ mvcc.leaseName) ↔
      membership.clusterBkts n ∨ (restSet M n ∧ n ≠ mvcc.leaseName) := by
    intro n
    by_cases hc : membership.clusterBkts n
    · exact ⟨fun _ => Or.inl hc, fun _ => ⟨kitSet_of M n (hcl n hc), fun h => hls (h ▸ hc)⟩⟩
    cases M <;> simp [kitSet, restSet, hc, authBkts]
  iintro ⟨H, Hl⟩
  ihave H := (backend.rbOwnIn_set γB _ _ r hset).1 $$ H
  icases (backend.rbOwnIn_split γB _ _ r (fun n h1 h2 => restSet_ncl M n h2.1 h1)).1 $$ H
    with ⟨Hc, Hr⟩
  simp only [srvRestPart, ↓reduceIte]
  iframe Hc Hl
  iapply backend.rbOwnIn_part $$ Hr

end proof

end EtcdGrove
end Perennial
