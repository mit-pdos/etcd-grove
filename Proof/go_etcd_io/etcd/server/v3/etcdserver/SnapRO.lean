/-
**The server's snapshot path's persistent bundle and its boot resources** (D22 J1a, 2026-10-26;
`notes/snapshot-sj-plan.md`, "J1a" and "J0 decisions"; `notes/decisions.md`, "D22 J1a"). Lean-first.

`NewServer` makes, and `start`, `run` and `Start` thread (`isServerBuilt`, `isServerRunC`), what the
apply thread's snapshot path (`applySnapshot.specSnapM`, J8a) takes of the server's construction,
with the names it is stated over (`srvSnapBoot`):
* `srvSnapRO` (persistent): the configuration's fields the path reads (its logger, data
  directory, feature gate, quota and apply-duration warning), the snapshotter, the backend hooks
  over the consistent index, the raft storage over the snapshotter (`storage.storageSnap`, from
  `NewStorage`'s contract `rnNewStorageOk`), the member's snapshot directory's invariant at the
  names raft's names give the member (`SrvRaft.snapLoc`) with the server's removal fact
  `snapRmM` (restart S6a; J0 item 3's `srvSnapRm` until then), the stores and their contracts on whichever backend (the alarm store's,
  the auth store's in the environment's mode and, in the mode `off`, its `Recover`, the lessor's,
  the cluster's) (until 2026-12-11 also the cluster's `Members()`, `srvMembersDir`, which the walk takes from
  `ccMembRes` since and which was false: `notes/specs-only/ledger.md`), and the
  Key bucket's size bound of every backend at the boot parameters (`keySized`, proved since premise fixes 5: `mvcc.keySized_at`);
* the removal counter's authority at `0` (`γm`, the removal fact's; restart S6a: the member's,
  until then the snapshot-taken counter `γt`);
* (until J8a-6, 2026-11-01) a reader-slot stock (`srvSnapStock`): `lgMu`'s reader slots for the
  snapshots' `AddPeer`s (and until J8a-1 the auth store's reader resource `E.RD`, which the
  snapshots' `NewUberApplier` took until the auth layer's `Apply` borrowed its caller's). Gone: the
  transport's peers borrow from its thread pool (`raftPool`), so an `AddPeer` takes no slot.

The whole configuration read-only (`srvCfgAddr s ↦□ cfg`, which `applySnapshot` reads as a
struct) is the bundle's last conjunct, a rebuild from the two fields `start` writes (J8a-3,
2026-11-01: the fork's `NewWatchServer` no longer writes the configuration,
`nonissues/etcd-cfg-watch-progress-interval-race.md`; `isServerRunC`'s `"#Hsncfg"` holds the fields).
Not here (J1a's findings, `notes/decisions.md`, "D22 J1a"): the meta reads of every backend
(`specSnapM`'s `isMetaBackend` family, false as stated for names the backend was not opened with;
J8a-4).

The stores' apply contracts (`alarmApplyOk`, `authApplyOkM`, `lessorApplyOk`, `clusterApplyOk`),
(Strict M1, 2026-11-06.) Over mvcc's API: a backend is a `mvcc.KBReal` (`d.γB`, `d.P`, `d.be`), the
stores' contracts at the backend tie `srvBkTie d` and the batch lock's invariant `Pk` of every
backend of the epoch (`fun _ => Pk`) in place of the store's names `γ` with `γ.kb = some d`; the
backend's compaction mode and the store's watch flag gone (the API's backend always compacts, its
store has one form), the KV a store handle (`□ isMvcc kv E.γ`), the lessor at the store's lessor
names (`mvccLeases E.γ`); the KV's closer (`srvKVCloser`, `srvKVCloserW`) deleted: what `Restore`
takes of the store, mvcc's open token `mvccOpen`, is the apply thread's (`apply.cmpOwn`).

`memberDirIs`, `srvMembersDir` and `lessorLookupOk` moved here from `InvBoot.lean` and
`SnapApplyDefs.lean` (J1a), unchanged (`memberDirIs` and `srvMembersDir` moved on to
`InvApRes.lean`, 2026-11-01, for `ccMembRes`; 2026-12-11: `srvMembersDir` deleted, `memberDirIs` in `MembersDir.lean`); `authRecoverOk` is S8d's `srvAuthRecoverOk`, renamed.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeReg
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.go_etcd_io.etcd.server.v3.storage.InvHooks
public import Proof.go_etcd_io.etcd.server.v3.storage.InvOpen
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.BackendBridge
public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSnapKit
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RbUpdS
public import Perennial.Ghost.MonoNat
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvWatchSync
public import Proof.go_etcd_io.etcd.server.v3.config.Defs
public import Proof.go_etcd_io.etcd.pkg.v3.notify.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api (isMvcc mvccLeases)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}


/-- **The alarm store `a`'s apply contract on whichever backend it is on** (persistent; D22 receiver
epochs, S7c, 2026-10-23; proved: `alarmApplyOk_of`, `api/v3alarm/NewAlarmStore.lean`, from the
store's `Get`, `Activate` and `Deactivate`): for a real backend
`d` (its contract at some `W`, `Pk`, its frozen post-lock hook `f`) and the rest resource `RO` lending
the tracked buckets' half of `d` and the store's user's half of `a.be` at an alarm backend over
`d`, at the set whose image the rest state's alarm bucket is (`roLens`, `srvAlarmTie`), the apply
package's contract at `d`'s batch lock `Pk` and hook `f`. The user's
half, with the lock's (`alarmLockInv`), is what pins the store's writes to `d`, so the contract
stays true when `Recover` moves the store to another backend (the old user's half is gone, the new
one names the new backend; until S7c the contract was for `NewAlarmStore`'s backend only, false
once `Recover` runs). (alarm-noax, 2026-12-05, coordinator-E's OK on #50 7430006769) At a backend
whose table has the alarm bucket (`d.P.has mvcc.alarmBI`: schema's `Alarm`, id 4), which the writes'
puts and deletes take (`MustPutAlarm`/`MustDeleteAlarm`); every backend the server builds has it
(`bootOk`'s, `applySnapshot`'s `halbi`). (#89 step 3 P2, a8, T2; piece E) Over `RO`, no longer over a write
right the server never has: the calls are used, not vacuous. (#102 item 9, 2026-12-22) For a store whose set
satisfies `PA` (`isAlarmStore a PA`); the calls only if `PA` admits every set of `NOSPACE` alarms, which is all they
make of one (`Activate`'s contract is for `NOSPACE`). At a backend of any batch-lock `Pr`: the crash walks' is the
installed writer's (`srvPr`), which a write moves with the hook's (`rbCloseS`). -/
def alarmApplyOk (a : Loc) (PA : AlarmSet → Prop) : IProp GF :=
  -- The pointer survives replacement independently of the installed backend writer.
  iprop(⌜a ≠ null⌝ ∗ □ ∀ (_ : ∀ S, CorruptionCheck.noSpaceOnly S → PA S) (secured : Bool) (M : auth.AuthMode) (c : Loc)
      (d : mvcc.KBReal) (W Pk : IProp GF) (f : GoFunc) (RO : apply.RestM → IProp GF)
      (Pr : GMap GoString backend.BktData → IProp GF),
    backend.isBackend d.γB d.P W Pk d.be Pr -∗ backend.plHookRO d.γB f -∗
    ⌜f ≠ func.nil⌝ -∗ ⌜d.P.has mvcc.alarmBI⌝ -∗
    roLens RO (fun r => iprop(srvRestOwnAt secured M d.γB c r ∗ srvAlarmTie a d.be r)) -∗
    apply.isAlarmStore a (fun _ => Pk) f (srvBkTie d) RO (fun _ => Pr))

instance alarmApplyOk_persistent (a : Loc) (PA : AlarmSet → Prop) :
    Persistent (alarmApplyOk (GF := GF) a PA) := by
  unfold alarmApplyOk; infer_instance

/-- **The auth store `stl`'s apply contract on whichever backend it is on, in the auth mode
`M`** (the auth plan's E2i, 2026-10-26; until then in the mode `off` only, `authApplyOk`): with
the store's verdicts in the mode `M`; the real store in the mode `on γa` meets it (`authApplyOkM_on`,
`AuthApplyOn.lean`; its admin clauses vacuous there, `apply.adminAdmitted`). (I-L; G1, D67 lead 20) At a backend of any
batch-lock `Pr`: the clauses that write are the admin ones, vacuous, so the real store's contract reads nothing of the
backend (`authApplyOkM_on` drops it), and the server's backend at its installed `Pr` (`srvPr`) is one. -/
def authApplyOkM (M : auth.AuthMode) (stl : Loc) (RD : IProp GF) : IProp GF :=
  iprop(□ ∀ (d : mvcc.KBReal) (W Pk : IProp GF) (f : GoFunc) (RW : IProp GF)
      (Pr : GMap GoString backend.BktData → IProp GF),
    backend.isBackend d.γB d.P W Pk d.be Pr -∗ backend.plHookRO d.γB f -∗
    ⌜f ≠ func.nil⌝ -∗ rwLens RW iprop(srvRestRW d.γB ∗ authBeOn stl d.be) -∗
    apply.isAuthStore (auth.authIface stl) (fun _ => Pk) f (srvBkTie d) RD M RW)

/-- **The auth store `stl`'s apply contract on whichever backend it is on** (persistent; S7c;
`auth.NewAuthStore.spec`'s, the trust boundary, until that dead axiom's deletion, 2026-12-10), with the reader resource `RD`: as
`alarmApplyOk`, its writes pinned to the backend by the user's half of `st.be` (`authBeOn`); its
admin clauses vacuous (`apply.adminAdmitted`, #89 step 1d.0, 2026-12-05). -/
def authApplyOk (stl : Loc) (RD : IProp GF) : IProp GF :=
  iprop(□ ∀ (d : mvcc.KBReal) (W Pk : IProp GF) (f : GoFunc) (RW : IProp GF)
      (Pr : GMap GoString backend.BktData → IProp GF),
    backend.isBackend d.γB d.P W Pk d.be Pr -∗ backend.plHookRO d.γB f -∗
    ⌜f ≠ func.nil⌝ -∗ rwLens RW iprop(srvRestRW d.γB ∗ authBeOn stl d.be) -∗
    apply.isAuthStore (auth.authIface stl) (fun _ => Pk) f (srvBkTie d) RD .off RW)

theorem authApplyOk_eq (stl : Loc) (RD : IProp GF) :
    authApplyOk (GF := GF) stl RD = authApplyOkM .off stl RD := rfl

instance authApplyOkM_persistent (M : auth.AuthMode) (stl : Loc) (RD : IProp GF) :
    Persistent (authApplyOkM (GF := GF) M stl RD) := by
  unfold authApplyOkM; infer_instance

/-- **The lessor `lp`'s backend contract on whichever backend it is on** (persistent; D22
receiver epochs, S7c; `lease.NewLessor.spec`'s, the trust boundary): as `alarmApplyOk`, its writes
pinned to the backend by the user's half of `le.b` (`lease.lessorBeOn`), which the write right
lends; one write-back token per write, the reader's open share and the write right lent and given
back (the coordinator's decision, 2026-11-06: until then the write right was in the write token,
which a write consumes); the put into `Lease` (a
tracked bucket, D22) with the lease bucket's part (`backend.rbPart d.γB (· = "lease")`, per bucket:
the lessor's put writes `Lease` only; 2026-11-01, the backend-auth-split stage: until then the
whole client half `backend.rbOwn`), given back with the record put (leases T3, L3c, 2026-10-27:
until then the write right lent the half, `srvRestRW`, and the put's effect was not stated; the
real backend's `LockInsideApply` does not need it, its `UnsafePut` does). (The lease-grant stage,
2.12, 2026-11-02, the user's freeze) The counted write-back token is spent and the lent part `RW`
given back (until then spent with it): true of Go, `persistTo(le.b)` reads the field before
`BatchTx()`, and `LockInsideApply`/`Unlock` do not write it (`lease.go:55-61`). (prove-ps2-newlessor5, 2026-11-21, the
main session's decision under the user's rule) At a backend whose parameters let the lessor write
`Lease` (`mvcc.leaseParams d.P`: the bucket in the table, tracked, none of its keys a hook's; the
real backend's `UnsafePut` needs the bucket in its table, `batchTxBuffered.UnsafePut.spec`'s
`P.has bi`, a `Fatal` otherwise): until then at any `d`, which the real backend does not meet.
Every applier has it (`snap_isApplyLessor`'s `hlp`, the boot's facts, mvccrand's `rcP_lease`). (I-B; D67 step 3b,
ledger 4ca16693ab7/5b4bcc60623) The lock's hook is lent `d`'s batch-lock read (`rtHeldBL`). -/
def lessorApplyOk (lp : Loc) : IProp GF :=
  iprop(□ ∀ (d : mvcc.KBReal) (W Pk : IProp GF) (f : GoFunc) (RW : IProp GF)
      (Pr : GMap GoString backend.BktData → IProp GF),
    ⌜mvcc.leaseParams d.P⌝ -∗
    backend.isBackend d.γB d.P W Pk d.be Pr -∗ backend.plHookRO d.γB f -∗ ⌜f ≠ func.nil⌝ -∗
    rwLens RW (lease.lessorBeOn lp d.be) -∗
    lease.lessorBackend lp Pk #f (backend.wbTok d.γB) RW (apply.bkRT d)
      (backend.rbPart d.γB (· = go!"lease"))
      (fun r kb vb => backend.rbUpdS Pr (· = go!"lease") r (mvcc.rbSet r go!"lease" kb vb))
      (backend.rtHeldBL d.γB d.P d.be))

instance lessorApplyOk_persistent (lp : Loc) : Persistent (lessorApplyOk (GF := GF) lp) := by
  unfold lessorApplyOk; infer_instance

/-- The server's write right holds the lessor's write token's part (its half of `le.b`) and the
lease bucket's part of the tracked buckets' client half, the right its put takes (leases T3, L3c,
2026-10-27; the lease bucket's part since 2026-11-02, the backend-auth-split stage, as
`lessorApplyOk` now takes it). -/
theorem srvRestRWH_lessor [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] {U : w64 → Option (List GoString)}
    (γB : backend.BNames) (ast lp cl be : Loc) :
    ⊢ □ (srvRestRWH (GF := GF) γB (srvObjs0 ast lp cl be U) -∗
      lease.lessorBeOn lp be ∗ ∃ r, backend.rbPart γB (· = go!"lease") r) := by
  iintro !> Hrw
  iunfold srvRestRWH at Hrw
  iunfold srvObjs0 at Hrw
  icases Hrw with ⟨Hrw, -, Hle, -⟩
  ihave ⟨%r, Hrw, -, -⟩ := srvRestRW_lend (GF := GF) γB (fun n : GoString => n = go!"lease")
    [go!"lease"] (fun n => by simp) (fun n hn => by subst hn; unfold auth.authBkts; decide) $$ Hrw
  iframe Hle
  iexists r
  iexact Hrw

/-- The lessor's write token's part lends itself. -/
theorem lessorBeOn_lens (lp be : Loc) :
    ⊢ rwLens (GF := GF) (lease.lessorBeOn lp be) (lease.lessorBeOn lp be) := by
  iunfold rwLens
  iintro !> Hle
  iframe Hle
  iintro Hle; iexact Hle

/-- The `Lease` bucket is not one of the cluster's (2026-11-02, the backend-auth-split stage). -/
theorem lease_not_clusterBkts : ¬ membership.clusterBkts mvcc.leaseName := by
  simp [membership.clusterBkts, membership.memberBkts, mvcc.leaseName,
    go_etcd_io.etcd.server.v3.storage.schema.leaseName]

/-- Both modes expose a single lease client and the same remaining
buckets. Only the ordinary mode has an unrestricted client part. -/
theorem srvRestPart_split (secured : Bool) (M : auth.AuthMode) (γB : backend.BNames) (r : backend.Data) :
    srvRestPart (GF := GF) secured M γB r ⊣⊢
      iprop(backend.rbCell secured γB mvcc.leaseName r ∗
        backend.rbPart γB (fun n => restSet M n ∧ n ≠ mvcc.leaseName) r) := by
  cases secured
  case true => exact ⟨.rfl, .rfl⟩
  have hls : restSet M mvcc.leaseName := restSet_of M _ lease_not_clusterBkts (by
    simp [auth.authBkts, mvcc.leaseName, go_etcd_io.etcd.server.v3.storage.schema.leaseName])
  have hset : ∀ n, restSet M n ↔
      (n = mvcc.leaseName ∨ (restSet M n ∧ n ≠ mvcc.leaseName)) := by
    intro n
    by_cases h : n = mvcc.leaseName
    · subst h; exact ⟨fun _ => Or.inl rfl, fun _ => hls⟩
    · exact ⟨fun hc => Or.inr ⟨hc, h⟩, fun hx => hx.elim (fun e => absurd e h) And.left⟩
  simp only [srvRestPart, backend.rbCell, Bool.false_eq_true, ↓reduceIte]
  refine (backend.rbPart_set γB _ _ r hset).trans ?_
  exact backend.rbPart_split γB _ _ r (fun n h1 h2 => h2.2 h1)

/-- The handoff at the return of NewLessor or Recover. No hook or
timer is involved. The installed predicate stays in the batch lock. -/
theorem srvLeaseProtect (γB : backend.BNames) (r : backend.Data) (h : (r.lookup mvcc.leaseName).isSome) :
    backend.rbOwnIn (GF := GF) γB (fun _ => True) r ⊢ |={⊤}=>
      backend.rbProtected γB mvcc.leaseName ∗ backend.rbCell true γB mvcc.leaseName r ∗
      backend.rbOwnIn γB (fun n => n ≠ mvcc.leaseName) r := by
  iintro H
  icases (backend.rbOwnIn_split_compl γB (· = mvcc.leaseName) r).1 $$ H with ⟨Hl, Hr⟩
  ihave Hl := backend.rbOwnIn_part γB _ r $$ Hl
  imod backend.rbCell_alloc γB mvcc.leaseName r h $$ Hl with ⟨#Hp, Hl⟩
  imodintro
  iframe Hp Hl Hr

theorem srvRestPart_congr (secured : Bool) (M : auth.AuthMode) (γB : backend.BNames) (r r' : backend.Data)
    (h : ∀ n, restSet M n → r.lookup n = r'.lookup n) :
    srvRestPart (GF := GF) secured M γB r ⊣⊢ srvRestPart secured M γB r' := by
  have hl := h mvcc.leaseName (restSet_of M _ lease_not_clusterBkts (by
    simp [auth.authBkts, mvcc.leaseName, go_etcd_io.etcd.server.v3.storage.schema.leaseName]))
  have hc := backend.rbCell_congr (GF := GF) secured γB _ r r' hl
  have hn := backend.rbPart_congr (GF := GF) γB (fun n => restSet M n ∧ n ≠ mvcc.leaseName)
    r r' (fun n h' => h n h'.1)
  refine (srvRestPart_split secured M γB r).trans ?_
  refine .trans ?_ (srvRestPart_split secured M γB r').symm
  constructor
  · iintro ⟨Hc, Hn⟩
    isplitl [Hc]; iapply hc.1 $$ Hc
    iapply hn.1 $$ Hn
  iintro ⟨Hc, Hn⟩
  isplitl [Hc]; iapply hc.2 $$ Hc
  iapply hn.2 $$ Hn

theorem srvRestPart_agree (secured : Bool) (M : auth.AuthMode) (γB : backend.BNames) (r r' : backend.Data) :
    srvRestPart (GF := GF) secured M γB r ∗ backend.rbOwn γB r' ⊢
      srvRestPart secured M γB r ∗ backend.rbOwn γB r' ∗
        ⌜∀ n, restSet M n → r.lookup n = r'.lookup n⌝ := by
  iintro ⟨Hp, Ho⟩
  icases (srvRestPart_split secured M γB r).1 $$ Hp with ⟨Hl, Hn⟩
  icases backend.rbCell_rbOwn_agree secured γB _ r r' $$ [$Hl $Ho] with ⟨Hl, Ho, %hl⟩
  iunfold backend.rbOwn at Ho
  icases backend.rbPart_agree γB _ (fun _ => True) r r' $$ [$Hn $Ho] with ⟨Hn, Ho, %hn⟩
  isplitl [Hl Hn]
  · iapply (srvRestPart_split secured M γB r).2; iframe Hl Hn
  isplitl [Ho]
  · iunfold backend.rbOwn; iexact Ho
  ipureintro
  intro n h
  by_cases he : n = mvcc.leaseName
  · subst n; exact hl
  exact hn n ⟨h, he⟩ trivial

/-- **The server's rest resource lends the lessor's revocation its buckets** (the lease-revoke
plan, 2026-10-31; `apply.isApplyLessor_of_lessorInv`'s lens): at the store's real backend `d` (its
parameters naming the `Lease` bucket, tracked, with no hook keys: `leaseParams`, a boot fact), the
`Lease` bucket's part (`rbPart`, with the parameters' `leaseParams`: what `lessor.Revoke.spec` takes;
strict M1, 2026-11-06: until then mvcc's `storeRb`, the same) and the lessor's half of `le.b`, given back at
any buckets agreeing with the model's off `lease`. (2026-11-02, the backend-auth-split stage: the
part of `Lease`, split off `srvRestOwn`'s part of the non-cluster buckets; until then the whole
client half, given back at any buckets.) -/
theorem srvRestOwnAtH_lens_revoke (secured : Bool) [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] {U : w64 → Option (List GoString)}
    (d : mvcc.KBReal) (hlp : mvcc.leaseParams d.P) (M : auth.AuthMode) (al ast lp cl : Loc) :
    ⊢ □ (∀ rs : apply.RestM, srvRestOwnAtH secured (GF := GF) M d.γB cl (srvObjsOn al ast lp cl d.be U) rs -∗
      backend.rbCell secured d.γB mvcc.leaseName rs.bk ∗ ⌜mvcc.leaseParams d.P⌝ ∗
        lease.lessorBeOn lp d.be ∗
        (∀ bk, ⌜∀ n, n ≠ mvcc.leaseName → bk.lookup n = rs.bk.lookup n⌝ -∗
          ⌜(rs.bk.lookup mvcc.leaseName).isSome → (bk.lookup mvcc.leaseName).isSome⌝ -∗
          backend.rbCell secured d.γB mvcc.leaseName bk ∗ lease.lessorBeOn lp d.be -∗
          srvRestOwnAtH secured M d.γB cl (srvObjsOn al ast lp cl d.be U) { rs with bk := bk })) := by
  have hlc := lease_not_clusterBkts
  iintro !> %rs Hro
  iunfold srvRestOwnAtH at Hro
  iunfold srvObjsOn at Hro
  icases Hro with ⟨Hro, Hal, Hau, Hle, Hcb⟩
  iunfold srvRestOwnAt at Hro
  icases Hro with ⟨Hcl, Hnc, ⟨Hmem, Hvt⟩, %Hmi⟩
  icases (srvRestPart_split secured M d.γB rs.bk).1 $$ Hnc with ⟨Hl, Hnc⟩
  iframe Hl Hle
  isplitr
  · ipureintro; exact hlp
  iintro %bk %hbk %hl ⟨Hl, Hle⟩
  iunfold srvRestOwnAtH
  iunfold srvObjsOn
  iunfold srvRestOwnAt
  ihave Hvt := membership.clusterVerTie_mono cl (apply.clusterVerIn_congr
    (hbk go!"cluster" (by unfold mvcc.leaseName; decide))) $$ Hvt
  ihave Hal := srvAlarmTie_congr (GF := GF) al d.be (r := rs) (r' := { rs with bk := bk })
    (hbk go!"alarm" (by unfold mvcc.leaseName; decide)) $$ Hal
  iframe Hmem Hvt Hal Hau Hle Hcb
  isplitl [Hcl]
  · iapply (backend.rbOwnIn_congr (GF := GF) d.γB _ rs.bk bk
      (fun n hn => (hbk n (fun e => hlc (e ▸ hn))).symm)).1 $$ Hcl
  isplitl [Hl Hnc]
  · iapply (srvRestPart_split secured M d.γB bk).2
    iframe Hl
    iapply (backend.rbPart_congr (GF := GF) d.γB _ rs.bk bk (fun n hn => (hbk n hn.2).symm)).1 $$ Hnc
  · ipureintro; exact ⟨Hmi.1, restPresent_lens _ _ hbk hl Hmi.2⟩

theorem srvRestOwnH_lens_revoke [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] {U : w64 → Option (List GoString)}
    (d : mvcc.KBReal) (hlp : mvcc.leaseParams d.P) (M : auth.AuthMode) (al ast lp cl : Loc) :
    ⊢ □ (∀ rs : apply.RestM, srvRestOwnH (GF := GF) M d.γB cl (srvObjsOn al ast lp cl d.be U) rs -∗
      backend.rbPart d.γB (· = mvcc.leaseName) rs.bk ∗ ⌜mvcc.leaseParams d.P⌝ ∗
        lease.lessorBeOn lp d.be ∗
        (∀ bk, ⌜∀ n, n ≠ mvcc.leaseName → bk.lookup n = rs.bk.lookup n⌝ -∗
          ⌜(rs.bk.lookup mvcc.leaseName).isSome → (bk.lookup mvcc.leaseName).isSome⌝ -∗
          backend.rbPart d.γB (· = mvcc.leaseName) bk ∗ lease.lessorBeOn lp d.be -∗
          srvRestOwnH M d.γB cl (srvObjsOn al ast lp cl d.be U) { rs with bk := bk })) :=
  srvRestOwnAtH_lens_revoke (U := U) false d hlp M al ast lp cl

/-- **The cluster `c`'s apply contract on whichever backend it is on** (persistent; D22 receiver
epochs, S7e, 2026-10-23; `bootOk`'s, the bootstrap contract): for a real backend `d` (its
contract at some `W`, `Pk`, its frozen post-lock hook `f`), the apply package's `isCluster` at `d`'s
batch lock `Pk` and hook `f`, given a rest resource `RO` lending the backend's tracked buckets'
half and the cluster's in-memory members with its `be` field at a membership backend over `d`
(`clusterBeOn`, `roLensA`: given back with the alarm bucket as it was, which the cluster's rows never write), and a write right `RW` lending the half and the field (`rwLens`). The
field (`c.be`: no lock guards it, the apply thread is its only reader and writer) pins the
cluster's writes to `d`; `SetBackend` replaces it. Until S7e the contract was for the boot
backend's batch lock only, false once `applySnapshot` calls `SetBackend`. (2026-11-01, the
backend-auth-split stage: the rest resource holds the cluster's buckets idle. True of the Go code:
`SetVersion`'s `MustSaveClusterVersionToBackend` and `UpdateAttributes`' `MustSaveMemberToBackend`
lock the batch (`LockInsideApply`), put, and `Unlock`, which writes the put back, the Go basis;
without `shouldApplyV3` they write nothing; so after either, the readers see the writer's contents
on the cluster's buckets, `TestBks2WriterAnySIdle`. `UpdateAttributes` saves under
`BackendMemberKey(m.ID)`, which is the model's `memberKey a.memberID` because `srvRestOwn` holds
`memIdOk`, kept by both rows (`restModel_memIdOk`'s steps).) (2026-11-02, the cluster-rows stage:
the rows' premises, the version not above the server's and `UpdateAttributes`' member in `r.mem`,
`SetVersion`'s callback fixed with its package initializations; the rest resource and the write
right hold the rest buckets present, and the members' client URLs are read-only. Until then the
rows claimed a return where Go panics or is fatal; they still do above bbolt's `MaxValueSize`, as
`isCluster` says.) (The auth-on snapshot plan's P5, 2026-11-03, the user's approval: at every auth
mode `M`, the rest resource's part `srvRestOwn M` mode-indexed; true of Go: the rows write only the
cluster's buckets and in-memory members, never the part's buckets.) (#89 step 1c-A, 2026-12-05,
coordinator-E #89 7442619791) The write right lends only the cluster's buckets, present (`srvClusterRW`;
until then the whole `srvRestRW`, which now holds the auth buckets idle and decodable): the rows write
only them (`SetDowngradeInfo`, `cluster`). -/
-- (cluster-writers, 2026-12-08) its wand takes the two cluster buckets in the backend's table, as
-- `clusterApplyRest`'s (the savers' `UnsafePut`s; `notes/specs-only/ledger.md`)
-- (I-L; D67 lead 24) at the backend contract's `Pr`, any: the `SetVersion`/`UpdateAttributes` rows spend the installed
-- writer's close (`rbCloseS` at `Pr`), `SetDowngradeInfo`'s the write right's update (ledger 2026-12-13)
-- (k0, (a′), 2026-12-12) the lenses at the cluster's lock's URL map `U`, any (`clusterBeOnU`, `srvObjsOn`'s): the rows
-- keep the lock's `U` (the version slot's share given back at its own lock)
def clusterApplyOk (c : Loc) : IProp GF :=
  iprop(□ ∀ (secured : Bool) (M : auth.AuthMode) (d : mvcc.KBReal) (W Pk : IProp GF) (f : GoFunc)
      (RO : apply.RestM → IProp GF) (RW : IProp GF) (U : w64 → Option (List GoString))
      (Pr : GMap GoString backend.BktData → IProp GF),
    backend.isBackend d.γB d.P W Pk d.be Pr -∗ backend.plHookRO d.γB f -∗
    ⌜f ≠ func.nil⌝ -∗ ⌜d.P.has mvcc.membersBI ∧ d.P.has mvcc.clusterBI⌝ -∗
    (∃ n : Loc, membership.rcVersionChangedAddr c ↦□ n) -∗
    roLensA RO (fun r => iprop(srvRestOwnAt secured M d.γB c r ∗ clusterBeOnU c d.be U)) -∗
    rwLens RW iprop(srvClusterRW d.γB ∗ clusterBeOnU c d.be U) -∗
    -- (I-L; D67 lead 24) the write right's saves update `Pr` (`True` at `Pr := True`, vacuous at `RW := False`)
    □ (RW -∗ RW ∗ □ ∀ (S : GoString → Prop) (bk bk' : GMap GoString backend.BktData), backend.rbUpdS Pr S bk bk') -∗
    apply.isCluster c (fun _ => Pk) f (srvBkTie d) RO RW (fun _ => Pr))

instance clusterApplyOk_persistent (c : Loc) : Persistent (clusterApplyOk (GF := GF) c) := by
  unfold clusterApplyOk; infer_instance

/-- **`clusterApplyOk` without the proved rows** (prove-ps2-bootstage1, 2026-11-23, #34 stage 1: `bootOk`'s
and `bootOkR`'s trusted clause `Hisc`, the rows `isClusterRest` keeps: `SetVersion`, `UpdateAttributes`,
`SetDowngradeInfo`, and the cluster not nil): `clusterApplyOk` follows from it, the cluster's lock
(`isRaftCluster`) and its id (`clusterCid`), through `RaftCluster.Version`'s and `ID`'s proofs
(`clusterApplyOk_of`, `ClusterLaws.lean`). (cluster-writers, 2026-12-08, coordinator-E #84 7525570448;
`notes/specs-only/ledger.md`) No longer trusted: proved of the writers' specs (`clusterApplyRest_of`,
`ClusterLaws.lean`); its wand takes the two cluster buckets in the backend's table (the savers' `UnsafePut`s)
and the `versionChanged` field nil or a notifier (`SetVersion`'s `Notify`). -/
def clusterApplyRest (c : Loc) : IProp GF :=
  iprop(⌜c ≠ null⌝ ∗ □ ∀ (secured : Bool) (M : auth.AuthMode) (d : mvcc.KBReal) (W Pk : IProp GF) (f : GoFunc)
      (RO : apply.RestM → IProp GF) (RW : IProp GF) (U : w64 → Option (List GoString))
      (Pr : GMap GoString backend.BktData → IProp GF),
    backend.isBackend d.γB d.P W Pk d.be Pr -∗ backend.plHookRO d.γB f -∗
    ⌜f ≠ func.nil⌝ -∗ ⌜d.P.has mvcc.membersBI ∧ d.P.has mvcc.clusterBI⌝ -∗
    (∃ n : Loc, membership.rcVersionChangedAddr c ↦□ n ∗ (⌜n = null⌝ ∨ isNotifier n)) -∗
    roLensA RO (fun r => iprop(srvRestOwnAt secured M d.γB c r ∗ clusterBeOnU c d.be U)) -∗
    rwLens RW iprop(srvClusterRW d.γB ∗ clusterBeOnU c d.be U) -∗
    -- (I-L; D67 lead 24) the write right's saves update `Pr` (`True` at `Pr := True`, vacuous at `RW := False`)
    □ (RW -∗ RW ∗ □ ∀ (S : GoString → Prop) (bk bk' : GMap GoString backend.BktData), backend.rbUpdS Pr S bk bk') -∗
    apply.isClusterRest c (fun _ => Pk) f (srvBkTie d) RO RW (fun _ => Pr))

instance clusterApplyRest_persistent (c : Loc) : Persistent (clusterApplyRest (GF := GF) c) := by
  unfold clusterApplyRest; infer_instance

instance authApplyOk_persistent (stl : Loc) (RD : IProp GF) :
    Persistent (authApplyOk (GF := GF) stl RD) := by
  unfold authApplyOk; infer_instance


/-- **The auth store `ast`'s `Recover` on a new backend** (persistent; D22 J1a, 2026-10-26: the
body of S8d's named premise `srvAuthRecoverOk`, moved beside the stores' apply contracts and given by
`auth.NewAuthStore.spec`, the trust boundary, in its mode `off`, until its deletion, 2026-12-10): for any later backend `dn` with its
contract, an open share, a pooled reader's resource and the caller's thread token
(`backend.bkRPool`, `threadTok`), and **the idle part of its auth buckets** at `authBoot`/empty
(`rbOwnIn dn.γB auth.authBkts r`, what `Recover`'s read transaction sees: the Go basis),
`Recover(ab)` moves the store's user's half `authBeOn ast oldbe` to the new backend, all else given
back. (2026-11-02, the backend-auth-split stage: until then the reader's token and open share
`mvcc.bkRTx` and the writer's half `rbOwn`, with `authRoles` empty too; `NewAuthStore.spec`'s last
two bullets say why.) (The auth-on snapshot plan's P2, 2026-11-03: the auth buckets in the new
backend's table, a premise; without it the triple was false at other parameters, unreachable with
the server's: review R1's F5.) -/
def authRecoverOk (ast : Loc) : IProp GF :=
  iprop(□ (∀ (oldbe abl lg : Loc) (dn : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp)
          (r : GMap GoString backend.BktData),
        {{ authBeOn ast oldbe ∗ ⌜lg ≠ null⌝ ∗
            structFieldRef go_etcd_io.etcd.server.v3.storage.schema.authBackend go!"be" abl ↦□
              (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
                #dn.be : GoInterface) ∗
            structFieldRef go_etcd_io.etcd.server.v3.storage.schema.authBackend go!"lg" abl ↦□ lg ∗
            backend.isBackend dn.γB dn.P W Pk dn.be ∗ backend.bOpen dn.γB qo ∗
            backend.bkRPool dn.γB dn.P dn.be ∗ threadTok ∗ backend.rbOwnIn dn.γB auth.authBkts r ∗
            ⌜(r.lookup go!"auth").getD ∅ = authBoot ∧ (r.lookup go!"authUsers").getD ∅ = ∅⌝ ∗
            -- (the auth-on snapshot plan's P2, review R1's F5) the auth buckets in the new
            -- backend's table, as `NewAuthStore`'s axiom takes them
            ⌜dn.P.has mvcc.authBI ∧ dn.P.has mvcc.authUsersBI ∧ dn.P.has mvcc.authRolesBI⌝ }}
          (App (Val (ast @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.auth.authStore.ty @!!
            go!"Recover")) (Val #(authBkIface abl)))
        {{ RET #(); authBeOn ast dn.be ∗ backend.bOpen dn.γB qo ∗ backend.bkRPool dn.γB dn.P dn.be ∗
            threadTok ∗ backend.rbOwnIn dn.γB auth.authBkts r }}))

instance authRecoverOk_persistent (ast : Loc) : Persistent (authRecoverOk (GF := GF) ast) := by
  unfold authRecoverOk; infer_instance

/-- **A closer of the auth store `ast`, from `K` to `K'`** (persistent; the restart plan's R2b-3d stage 5b, 2026-11-05;
#102 item 6, 2026-12-22: until then `K` given back, `Close` changing nothing the proof sees): `ast.Close()` takes `K`,
returns `nil` and gives `K'`. With auth on, `authStore.Close`'s proof under the store's invariant
(`authCloser_of_inv`): `K'` holds that the store is closed (no check reads the backend any more) and the backend's
currency, with which the backend's readers come home. With auth off both are the token provider's admin share. -/
def authCloser (ast : Loc) (K K' : IProp GF) : IProp GF :=
  iprop(□ {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ K }}
    (App (Val (ast @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.auth.authStore.ty @!!
      go!"Close")) (Val #()))
    {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ K' }})

instance authCloser_persistent (ast : Loc) (K K' : IProp GF) :
    Persistent (authCloser (GF := GF) ast K K') := by
  unfold authCloser; infer_instance

/-- **The disabled auth store `ast`'s `Close`** (persistent; R2b-3d stage 5b, 2026-11-05, the user's
decision; `auth.NewAuthStore.spec`'s, the trust boundary, until its deletion, 2026-12-10): a closer at no resource
(`authCloser ast True True`). -/
def authCloseOk (ast : Loc) : IProp GF := authCloser ast iprop(True) iprop(True)

instance authCloseOk_persistent (ast : Loc) : Persistent (authCloseOk (GF := GF) ast) := by
  unfold authCloseOk; infer_instance

-- `lessorLookupOk` deleted (prove-ps2-newlessor5, 2026-11-21): `isApplyLessor`'s `Lookup` clause is gone.

/-- **The removal fact of the member's snapshot directory** (restart S6a, 2026-11-13, decided by
etcd-grove-81 (b′); `snapDirInvH`'s `Rm`): a `.snap.db` file of index `j` may be gone once the
member-level removal counter `γm` is past `j` (at least `j + 1`). The apply thread holds the
counter's authority at most its ghost applied index plus one (`srvSnapOwn`; restart S6's CP2 route
(C), 2026-11-13: the ghost index `g`, until then Go's applied index `ai ≤ g`): `applySnapshot(i)` raises it
to `i + 1` when it takes the file out (`snapDir_take`, sealed with the counter: `snapRmM_take`; its own `Release` then removes the files below
`i`), and `snapshot`'s `Release` at the applied index `ai` raises it to `ai`. The counter is the
member's, not an incarnation's: the directory's invariant is allocated once, at the first start, and
a restarted incarnation's apply thread reuses it (`srvDiskImage` carries it), while a stopped
incarnation's snapshot handler may still write to it. Supersedes J1a's `srvSnapRm γt γr`
(`snapTakenLb γt j ∨ monoNatLbOwn γr.applied (j + 1)`, over an incarnation's names). -/
def snapRmM (γm : GName) (j : w64) : IProp GF := monoNatLbOwn γm (uint.nat j + 1)

instance snapRmM_persistent (γm : GName) (j : w64) : Persistent (snapRmM (GF := GF) γm j) := by
  unfold snapRmM; infer_instance

/-- (wal-link L2, T1) **The take's premises at the removal fact `snapRmM γm`**: the counter's
authority at `c ≤ i` refutes `snapRmM γm i`, and raising it to `i + 1` makes it (`snapDir_take`,
`rafthttp/Net.lean`, the sealed take; until then this file's `snapDir_take`, handing out `fileHolds`). -/
theorem snapRmM_take (γm : GName) (i : w64) (c : Nat) (hc : c ≤ uint.nat i) :
    ⊢ (monoNatAuthOwn (GF := GF) γm 1 c -∗ snapRmM γm i -∗ False) ∗
      (monoNatAuthOwn γm 1 c ==∗ monoNatAuthOwn γm 1 (uint.nat i + 1) ∗ □ snapRmM γm i) := by
  isplitl
  · iintro Hγm Hr
    iunfold snapRmM at Hr
    ihave %Hv := monoNatLbOwn_valid γm 1 c (uint.nat i + 1) $$ Hγm Hr
    exfalso; omega
  · iintro Hγm
    imod (mono_nat_own_update (uint.nat i + 1) (by omega)) $$ Hγm with ⟨Hγm, #Htk⟩
    imodintro
    iframe Hγm
    iunfold snapRmM
    iexact Htk

/-- (restart S6a) **The removal facts below `ai`, from the counter's authority** (`snapshot`'s
`Release` at the applied index `ai`): the counter, at most `g + 1` for the ghost index `g ≥ ai`
(restart S6's CP2 route (C), 2026-11-13; until then `g = ai`), raised to at least `ai`, stays at most
`g + 1` and is past every `j < ai`. -/
theorem snapRm_raise (γm : GName) (ai g : w64) (c : Nat) (hc : c ≤ uint.nat g + 1)
    (hag : uint.nat ai ≤ uint.nat g) :
    ⊢ monoNatAuthOwn (GF := GF) γm 1 c ==∗
      ∃ c' : Nat, ⌜c' ≤ uint.nat g + 1⌝ ∗ monoNatAuthOwn γm 1 c' ∗ monoNatLbOwn γm (uint.nat ai) := by
  iintro Hγm
  imod (mono_nat_own_update (max c (uint.nat ai)) (Nat.le_max_left _ _)) $$ Hγm with ⟨Hγm, #Hlb⟩
  imodintro
  iexists max c (uint.nat ai)
  iframe Hγm
  isplitr
  · ipureintro; omega
  · iapply monoNatLbOwn_le (uint.nat ai) (Nat.le_max_right _ _) $$ Hlb

/-- **The snapshot path's persistent bundle** (see the file header) of the server `s` with the
consistent index `ci`, the apply environment `E` and the read names `γr`, the member's removal
counter `γm` (restart S6a; until then the snapshot-taken counter `γt`). -/
def srvSnapRO (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γm : GName) : IProp GF :=
  iprop(□ ∃ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (ss hk lgh stp : Loc) (γd : GName)
      (idm : w64) (al ast lp cl : Loc) (ps : List w64) (dir : w64 → List GoString)
      (d : mvcc.KBReal),
    ⌜E.BkTie = srvBkTie d ∧ storage.dbOpensOk ∧
      storage.openMmapOk cfg ∧
      γr.raft.raft.snapLoc idm = some γd ∧
      (∀ f, dir f ≠ [] ↔ f ∈ ps) ∧
      -- (2026-11-01, J8a-1, item 7) the environment's facts `specSnapM` takes: the snapshot files'
      -- opens, the backend's parameters, the rest buckets' resource at this backend, the receipts'
      -- bound (strict M1: the backend's compaction mode and the store's watch flag gone)
      storage.snapOpensOk ∧ mvcc.bridgeParams d.P ∧ ciKeys d.P ∧
      storage.hooksParams d.P ∧ d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧ mvcc.leaseParams d.P ∧
      -- (2026-11-02, the backend-auth-split stage) the alarm bucket in the table, which the alarm
      -- store's `Recover` takes (`bootOk`'s); (the auth-on snapshot plan's P2/P5, 2026-11-03) and
      -- the auth buckets, which the auth store's `Recover` takes (`authRecoverOk`)
      (d.P.has mvcc.alarmBI ∧
        d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧ d.P.has mvcc.authRolesBI) ∧
      -- (prove-ps2-members, 2026-11-22) and the membership's buckets, which the cluster's `SetBackend`
      -- takes (`bootOk`'s, the user's approval of 2026-11-22)
      (d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI) ∧
      srvRestShape E d.γB cl (srvObjsOn al ast lp cl d.be (membership.memUrls (memBoot γr.raft.raft.boot))) ∧
      -- (#30, 2026-11-22) `OpenSnapshotBackend`'s receipt bound (`backend.New`'s, `2 ^ 60`); it
      -- implies the `wbInit - 6` the walk's write-token stock needs
      receiptBound GF ≤ 2 ^ 60 ∧
      -- (bkarea, 2026-11-22) the data directory shorter than `2^60` bytes, which
      -- `OpenSnapshotBackend`'s `BackendPath()` needs (`filepath.Join`'s premise): at a first start
      -- from `bootCfgFresh`'s `DirFits`, at a restart from the image's WAL area (`srvFiles_dataDir_len`)
      cfg.DataDir'.length < 2 ^ 60 ∧
      -- (#92 (H), 2026-12-11, E 7615873257) the database syncing (`OpenSnapshotBackend`'s open at the configuration's
      -- `UnsafeNoFsync`, which the crash-mode open takes; the producers' `bootCfgOk`)
      cfg.UnsafeNoFsync' = false⌝ ∗
    -- the configuration's fields the snapshot path reads, its feature gate
    -- (premise-fixes-6: until then `cfg.Logger' ≠ null` in the pure part) a zap logger
    srvCfgFieldAddr s go!"Logger" ↦□ cfg.Logger' ∗ zapLoggerOk cfg.Logger' ∗
    srvCfgFieldAddr s go!"DataDir" ↦□ cfg.DataDir' ∗
    srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ cfg.ServerFeatureGate' ∗
    isFeatureGate cfg.ServerFeatureGate' ∗
    -- (sweep repairs 1, B4) `ETCD_VERIFY` off (what `OpenSnapshotBackend` takes)
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗
    srvCfgFieldAddr s go!"QuotaBackendBytes" ↦□ cfg.QuotaBackendBytes' ∗
    srvCfgFieldAddr s go!"WarningApplyDuration" ↦□ cfg.WarningApplyDuration' ∗
    -- the snapshotter, the backend hooks over the consistent index, the storage over the snapshotter
    structFieldRef EtcdServer go!"snapshotter" s ↦□ ss ∗
    -- (restart S6a-2) of the data directory's snapshot directory (`bootOk`'s; wal-link, 2026-11-19:
    -- the snapshotter's `dir` field, until then the equation `snapDBPath ss = snapDBPathOf
    -- cfg.DataDir`): what the stop hands to the image (`srvDiskImage`), so that a restarted
    -- incarnation's snapshotter, at the same data directory, finds this directory's invariant
    snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
    structFieldRef EtcdServer go!"beHooks" s ↦□ hk ∗
    storage.isBackendHooks hk
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
    rnStorageAddr (srvRAddr s) ↦□ (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.storage.ty) #stp : GoInterface) ∗
    -- the member's snapshot directory, at raft's names for the member (D22 J2), its images'
    -- certificate the cluster's auth mode's (the auth-on pair's F8, `srvNet`'s)
    srvMemberIDAddr s ↦□ idm ∗
    snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γr.raft.raft)
      (snapRmM γm) ∗
    -- the stores and their contracts on whichever backend
    srvAlarmStoreAddr s ↦□ al ∗ srvAuthStoreAddr s ↦□ auth.authIface ast ∗
    srvLessorAddr s ↦□ lease.lessorIface lp ∗ srvClusterAddr s ↦□ cl ∗
    isAlarmStore al CorruptionCheck.noSpaceOnly ∗ alarmApplyOk al CorruptionCheck.noSpaceOnly ∗ authApplyOkM E.authMode ast E.RD ∗
    □ (⌜E.authMode = auth.AuthMode.off⌝ → authRecoverOk ast) ∗
    -- (the auth-on snapshot plan's decision 8) with auth on, the store's invariant and snapshot
    -- clause at the server's `E.RD` (`authSnapKitM`)
    authSnapKitM E.authMode ast E.RD ∗
    lessorApplyOk lp ∗ lease.lessorCfg lp ∗
    -- (#90 pg57 (3), ledger 2026-12-11 pg57) the lessor's minimum TTL, the environment's (`isApplyLessor`'s `mt`)
    lease.lF go!"minLeaseTTL" lp ↦□ E.mt ∗
    membership.isRaftCluster cl ∗ clusterApplyOk cl ∗
    (∃ n : Loc, membership.rcVersionChangedAddr cl ↦□ n) ∗
    -- the Key bucket's size bound of every backend at the boot parameters
    □ (∀ (γB : backend.BNames) (b : Loc), mvcc.keySized γB d.P b) ∗
    -- (2026-11-01, J8a-1, item 7) the lessor's invariant, the KV the store's handle (strict M1:
    -- `□ isMvcc`, as the reader's view; until then the watchable store)
    lease.lessorInv lp (mvccLeases E.γ) ∗
    -- (the lease-grant plan's D2, 2026-11-02) its mode: (the lease-expiry plan's X2, 2026-11-04)
    -- monotone exactly in the lease mode `mono` of a mode `m` whose grant flag is the KV names'
    -- (`KVNames.lg`); so revocable (what `Recover` takes) in a cluster that grants none. (Until
    -- then `lessorModeIs (mvcc.api.mvccLeases E.γ) γr.kv.lg`: false of the revocable mode.) (X7 option (iii),
    -- 2026-11-04: the mode is the environment's `E.lm`, the KV names' `γr.kv.lm`.)
    -- Recover keeps the original lessor, including the grant guard chosen at startup.
    (⌜E.lm = γr.kv.lm⌝ ∗ lease.lessorModeIs (mvccLeases E.γ) (decide (E.lm = .mono)) ∗
      lease.lessorGuard (mvccLeases E.γ) (srvGrantGuard γr.kv.lg γr.kv.au)) ∗
    (srvKVAddr s ↦□ E.kv ∗ □ isMvcc E.kv E.γ) ∗
    -- (J8a-3, 2026-11-01) **the configuration's rebuild**: the whole struct read-only at `cfg` but
    -- for the two fields `start` writes (`SnapshotCount`, `SnapshotCatchUpEntries`), from those
    -- read-only (`isServerRunC`'s `"#Hsncfg"`, which `start` persists): `applySnapshot.specSnapM`'s
    -- `srvCfgAddr s ↦□ cfg'` (its struct copy `OpenSnapshotBackend(s.Cfg, …)`)
    □ (∀ (sc scu : w64), srvCfgFieldAddr s go!"SnapshotCount" ↦□ sc -∗
      srvCfgFieldAddr s go!"SnapshotCatchUpEntries" ↦□ scu -∗
      srvCfgAddr s ↦□ ({ cfg with SnapshotCount' := sc, SnapshotCatchUpEntries' := scu } :
        go_etcd_io.etcd.server.v3.config.ServerConfig)) ∗
    -- (premise-fixes-6) the cluster's logger, a zap logger (`bootOk`'s `Hclg`): what
    -- `RaftCluster.Recover` logs through
    (∃ lgc : Loc, membership.rcLgAddr cl ↦□ lgc ∗ zapLoggerOk lgc) ∗
    -- (wal-link L3, 2026-11-19: until then `storage.storageSnap stp ss` in the pure part) the storage over
    -- the snapshotter `ss`, as the WAL contract's
    (□ (⌜E.lm ≠ .none⌝ -∗ srvRevokeReg E d)) ∗
    (∃ h : WalH GF, isWalStorage (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.storage.ty) #stp) h ss))

instance srvSnapRO_persistent (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γm : GName) :
    Persistent (srvSnapRO (GF := GF) s ci E γr γm) := by
  unfold srvSnapRO; infer_instance

/-- (2026-11-01, J8a-1, item 7) **The auth store's contract mode off, from auth off**: `authOn` is the
mode's `isOn`, which only `.off` is not (`specSnapM`'s `hoff` from the run's `authOn = false`). -/
theorem authMode_off_of (E : apply.AEnv GF) (h : E.authOn = false) : E.authMode = auth.AuthMode.off :=
  E.authOff h

/-- (2026-11-01, J8a-1, item 5) **The bundle at the next backend**: `srvSnapRO` at the environment
`E'` a snapshot install moves to (`beSucc`: the store's handle and names, the auth store's reader
resource and mode kept), from the new backend's facts `srvSnapApplied` gives (`E'` on `d'`, at the
boot parameters, the rest buckets' resource at it) and the stores' addresses, which name the
bundle's. (Strict M1, 2026-11-06: the backends `mvcc.KBReal`s, named by the environments' ties.) -/
theorem srvSnapRO_succ {γ γ' : ApplyNames} {E E' : apply.AEnv GF} (s ci : Loc) (γr : ReadNames)
    (γt : GName) (d d' : mvcc.KBReal) (al ast lp cl : Loc)
    (hb : beSucc γ E γ' E') (hkb : E.BkTie = srvBkTie d) (hkb' : E'.BkTie = srvBkTie d')
    (hP : d'.P = d.P)
    (hRO : srvRestShape E' d'.γB cl (srvObjsOn al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)))) :
    (□ (⌜E'.lm ≠ .none⌝ -∗ srvRevokeReg E' d')) ∗ srvSnapRO s ci E γr γt ∗ srvAlarmStoreAddr s ↦□ al ∗ srvAuthStoreAddr s ↦□ auth.authIface ast ∗
      srvLessorAddr s ↦□ lease.lessorIface lp ∗ srvClusterAddr s ↦□ cl ⊢
    srvSnapRO s ci E' γr γt := by
  obtain ⟨-, b, P, f, c, RO, RW, γl, γk, γo, PB, rfl⟩ := hb
  iintro ⟨#HregNew, #H, #Hal, #Hau, #Hle, #Hcl⟩
  iunfold srvSnapRO at H
  icases H with ⟨%cfg, %ss, %hk, %lgh, %stp, %γd, %idm, %al0, %ast0, %lp0, %cl0, %ps, %dir, %d0,
    %Hp, #H1, #Hzl, #H2, #H3, #H4, #Hvo, #H5, #H6, #H7, #H8, #H9, #H10, #H11, #H12, #H13, #H14, #H15, #H16, #H17,
    #H18, #H19, #H20, #H21, #H22, #H23, #H24, #Hmtc, #H26, #H27, #H28, #H30, #H31, #H32, #H33, #H34, #H35, -, #H36⟩
  icombine Hal H14 gives %e1
  icombine Hau H15 gives %e2
  icombine Hle H16 gives %e3
  icombine Hcl H17 gives %e4
  simp only [auth.authIface, lease.lessorIface, interface_mkOk_inj] at e2 e3
  obtain ⟨hkb0, hdbo, hmm, hsl, hdir, hsop, hbr, hci, hhk, hwf, hlim, hlp, halbi, hmbP,
    -, hrb, hdd, hnf⟩ := Hp
  rw [hkb] at hkb0
  obtain rfl := srvBkTie_inj d d0 hkb0
  have e2' : ast = ast0 := by
    simp only [intoVal_eq_iff, true_and] at e2; first | exact e2 | exact e2.symm
  have e3' : lp = lp0 := by
    simp only [intoVal_eq_iff, true_and] at e3; first | exact e3 | exact e3.symm
  subst al0 cl0 ast0 lp0
  iunfold srvSnapRO
  imodintro
  iexists cfg, ss, hk, lgh, stp, γd, idm, al, ast, lp, cl, ps, dir, d'
  isplitr
  · ipureintro
    refine ⟨hkb', hdbo, hmm, hsl, hdir, hsop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hRO, hrb, hdd, hnf⟩ <;> rw [hP] <;> assumption
  have e5 : (E.onBe b P f c RO RW γl γk γo PB).authMode = E.authMode := rfl
  have e6 : (E.onBe b P f c RO RW γl γk γo PB).RD = E.RD := rfl
  have e7 : (E.onBe b P f c RO RW γl γk γo PB).γ = E.γ := rfl
  have e8 : (E.onBe b P f c RO RW γl γk γo PB).kv = E.kv := rfl
  have e9 : (E.onBe b P f c RO RW γl γk γo PB).lm = E.lm := rfl
  have e10 : (E.onBe b P f c RO RW γl γk γo PB).mt = E.mt := rfl
  iframe HregNew
  rw [e5, e6, e7, e8, e9, e10, hP]
  iframe #

-- MERGE-TODO(close): `lean`'s `srvKVCloser`/`srvKVCloserW` (the KV's closer: `mvcc.wsCloser`, or the
-- watchable store's `stopCloser`/`wsWaiter` in compaction mode, over `E.γ.kb`/`E.s`; R-D1 made its
-- `Close` give back the loops' readers and the compaction job's budget) are dropped: over the API
-- the KV's close right is mvcc's open token `mvccOpen E.γ`, the apply thread's `apply.cmpOwn`
-- (`KV.Restore.contract` takes and gives it back, `KV.Close.contract` takes it), and `KV.Close`
-- gives nothing back. What shutdown regains (the plan's risk 1) waits on the user's decision.

/-- **The server's backend's stop channels, at its own resources** (2026-11-04, the restart plan's
R2b-3d stage 3; until then `backend.isStopChansE`, at some resources): the lock's resource
`mvcc.api.mvccW d.gx` (the store's write invariant at its registration name; the mvcc merge,
2026-11-06: until then `mvcc.lateWD d`, `bootstrap`'s `lateWB` or a walked backend's, F2's) and the
batch lock's client resource at the apply thread's names `γA` (`batchLockInv γA (metaTMR cl γA.ph d.γB d.P)`;
keepfix (c): at the server's cluster `cl`, the resource `srvBeHooked` names; until then `metaTM d.γB d.P`),
what `NewServer` and the snapshot walk open it with. `Cleanup`'s `backend.Close` gives the stopped
lock's view at them (`bStopView`), which the apply thread's halves observe (the stop image). -/
def srvStopChans (cl : Cluster) (γA : ApplyNames) (d : mvcc.KBReal)
    -- (D1b, 2026-12-14; ledger) the batch-lock data family, at `True`/`True` (default `metaTMR cl`)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ cl) : IProp GF :=
  -- (D11 (b) layer 2) the backend at its hooks' held resources (`newPostKM`'s), for the stop commit's request
  iprop(backend.isBackendS d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (TMs γA.ph d.γB d.P iprop(True) (fun _ => iprop(True))))
      (batchLockInv γA (TMs γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) iprop(True) d.be ∗
    backend.isStopChans d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γA (TMs γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) d.be)

instance srvStopChans_persistent (cl : Cluster) (γA : ApplyNames) (d : mvcc.KBReal) (TMs : TMFam GF) :
    Persistent (srvStopChans (GF := GF) cl γA d TMs) := by
  unfold srvStopChans; infer_instance

/-- **The snapshot path's own resources at the current backend** (D22 J1b, 2026-10-31; spatial):
what `applySnapshot.specSnapM` takes of the backend `E` is on (`E.BkTie = srvBkTie d`) and gives
back at the new one (`srvSnapApplied`): the backend's stop channels and the apply thread's share of
its open token (`srvOpenQ`: the constructors' half, a quarter in the mode `on`, P5) (W7: the old
backend's `Close` goroutine takes them), the alarm store's field (until 2026-11-01, J8a-5, also its
`Get` under a resource `Tal`, `zal`: `specSnapM` now gets `Get` with no alarm from `Recover`'s
`alarmEmpty`); and the backend file's directory entry at the configuration's data directory
(`backend.bPath d.γB.db (backendPathOf dd)`, the claim on its name, naming the backend's file:
`OpenSnapshotBackend`'s rename target, one for every install; S5, until then the opaque `pathOwn`), and
(2026-11-04, the restart plan's R2b-3d) the backend's file there. (Until strict M1, 2026-11-06,
also the KV's closer, `srvKVCloserW`, for `store.Restore`: over the API, `Restore` takes mvcc's
open token, the apply thread's `apply.cmpOwn`.) -/
def srvSnapRes (s : Loc) (E : apply.AEnv GF) (γA : ApplyNames) (cl : Cluster)
    -- (2026-12-14, ledger "Amendment D1 applyAll.specSnapM") the stop channels' batch-lock family (default `metaTMR cl`)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ cl) : IProp GF :=
  iprop(∃ (d : mvcc.KBReal) (al : Loc) (dd : GoString),
    ⌜E.BkTie = srvBkTie d⌝ ∗
    -- (2026-11-04, the restart plan's R2b-3d stage 3) at the server's own resources (`srvStopChans`)
    srvStopChans cl γA d TMs ∗ backend.bOpen d.γB (srvOpenQ E.authMode) ∗
    srvAlarmStoreAddr s ↦□ al ∗
    -- MERGE-TODO(close): `lean`'s `srvKVCloserW s E` was here (see above)
    srvCfgFieldAddr s go!"DataDir" ↦□ dd ∗ backend.bPath d.γB.db (config.backendPathOf dd) ∗
    -- (2026-11-04, the restart plan's R2b-3d) the backend's file is there (the stop image's)
    srvDfOff E.γbe ∗ backend.bFile d.γB (config.backendPathOf dd))

/-- **What `NewServer` hands the snapshot path** (see the file header): the bundle at a fresh
removal counter (restart S6a; until then the snapshot-taken counter), its authority at `0` (until J8a-6, 2026-11-01, the reader-slot stock);
(D22 J1b) the backend's own resources (`srvSnapRes`). -/
def srvSnapBoot (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames) : IProp GF :=
  iprop(∃ γm : GName, srvSnapRO s ci E γr γm ∗ monoNatAuthOwn γm 1 0 ∗ srvSnapRes s E γA γr.raft.raft.cl)

/-- **The apply thread's snapshot resources at the applied index `ai`** (D22 J1b, 2026-10-31;
`notes/snapshot-sj-plan.md`, J1b; spatial): the persistent bundle at the member's removal counter
`γm`, the counter's authority at most `ai + 1` (restart S6a; until then the snapshot-taken counter
`γt` at most `ai`: `specSnapM`'s `hnt`) and the backend's own resources. (Restart S6, CP2 route (C),
2026-11-13, decided by etcd-grove-81) Its users take `ai` the apply thread's **ghost** applied index
`g` (`srvAppliedOwn`), not Go's `ep.appliedi ≤ g`: inside a restart window the two differ, and a
restart gets the bound from the stop's image at the ghost index (`c ≤ i + 1`, `i = |A| = g₀`); every
raise stays below it (`applySnapshot(j)` at `j > g`, `snapshot`'s `Release(ai')` at `ai' ≤ g'`)
(`srvSnapRes`; until J8a-6, 2026-11-01, also the reader-slot stock for the installs'
`AddPeer`s). `run`'s loop invariant holds it (`applyRes`), at the current backend's environment
`E`; `applyAll` passes it through a batch. The transport's live state is `srvApRes`'s (J-T). -/
def srvSnapOwn (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames) (ai : w64)
    -- (2026-12-14, ledger "Amendment D1 applyAll.specSnapM") the stop channels' batch-lock family (default `metaTMR cl`)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) :
    IProp GF :=
  iprop(∃ (γm : GName) (c : Nat), srvSnapRO s ci E γr γm ∗ ⌜c ≤ uint.nat ai + 1⌝ ∗
    monoNatAuthOwn γm 1 c ∗ srvSnapRes s E γA γr.raft.raft.cl TMs)

/-- The resources hold at any larger applied index. -/
theorem srvSnapOwn_mono (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames)
    (ai ai' : w64) (h : uint.Z ai ≤ uint.Z ai') :
    srvSnapOwn (GF := GF) s ci E γr γA ai ⊢ srvSnapOwn s ci E γr γA ai' := by
  iintro H
  iunfold srvSnapOwn at H
  icases H with ⟨%γm, %c, #Hro, %Hc, Ha, Hres⟩
  iunfold srvSnapOwn
  iexists γm, c
  iframe Hro Ha Hres
  ipureintro
  have : uint.nat ai ≤ uint.nat ai' := by word
  omega

/-- **`run`'s start from `NewServer`'s**: the boot resources give the apply thread's at any
applied index (the counter at `0`), and the persistent bundle. -/
theorem srvSnapOwn_of_boot (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames)
    (ai : w64) :
    srvSnapBoot (GF := GF) s ci E γr γA ⊢
      srvSnapOwn s ci E γr γA ai ∗ ∃ γm : GName, srvSnapRO s ci E γr γm := by
  iintro H
  iunfold srvSnapBoot at H
  icases H with ⟨%γm, #Hro, Ha, Hres⟩
  isplitl [Ha Hres]
  · iunfold srvSnapOwn
    iexists γm, 0
    iframe Hro Ha Hres
    ipureintro; exact Nat.zero_le _
  · iexists γm; iexact Hro

/-- (Restart S6, CP2) **The persistent bundle of the apply thread's resources** (`start`'s, for
`run`, from `isServerBuiltC`'s restart point since CP2). -/
theorem srvSnapOwn_ro (s ci : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γA : ApplyNames)
    (ai : w64) :
    srvSnapOwn (GF := GF) s ci E γr γA ai ⊢
      srvSnapOwn s ci E γr γA ai ∗ ∃ γm : GName, srvSnapRO s ci E γr γm := by
  iintro H
  iunfold srvSnapOwn at H
  icases H with ⟨%γm, %c, #Hro, %Hc, Ha, Hres⟩
  isplitl [Ha Hres]
  · iunfold srvSnapOwn
    iexists γm, c
    iframe Hro Ha Hres
    ipureintro; exact Hc
  · iexists γm; iexact Hro

/-- **What `applySnapshot` gives back after a non-empty snapshot** (`applySnapshot.spec`'s second
part, S8d): `applyAll`'s post shape at the snapshot's backend `d'` (`beSucc`: the protocol's names
`γ'` and the environment `E'` at it, the server's view `isServer` there, the apply thread's
resources with the applied index at the snapshot's `sv.Metadata'.Index'` and the KV at the image's
model `kvModel γr.kv A'`, its compaction revision the model's, the rest buckets at the snapshot's
entries `A'`), and what the next snapshot takes again at the new backend: its stop channels and the
constructors' half of its open token (W7), the removal counter past the snapshot's index (restart
S6a: at the index plus one; until then the snapshot-taken counter at the index), the
backend's path `bp` (2026-10-31, `os.Rename` restated: until then the snapshot file's) with the
backend's file there (`bFile`, the restart plan's R2d) and the transport's live state (W8: with
every other member re-added, `L`). The new backend at the old one's parameters (`d'.P = d.P`); the new applier's chain at the alarm set of the
snapshot's log (`kvChainAt_alarmChain`); the KV's handle at `E'`, the
store's (`isMvcc`); `ep.confState` the snapshot's (`csOptA`, what `applyAll.specSnap` reads the
voters off). (Strict M1, 2026-11-06: moved here from `SnapApplyDefs.lean`, beside the snapshot
path's other resources; the KV at the image's model in place of the restored log `[[], []] ++ R`
and the records `r`; the backend named by the tie, `E'.BkTie = srvBkTie d'`, in place of
`E'.γ.kb = some d'`; without the KV's closer `srvKVCloserW`, whose part over the API is mvcc's open
token, the apply thread's `cmpOwn`; the KV `□ isMvcc` in place of `txn.isKV`. The mvcc merge,
2026-11-06: `lean`'s stop channels at the server's resources, `srvStopChans`, the backend's file
`bFile`, the rest resource by the auth mode.) The mode-indexed form is `SnapApplyDefs`'
`srvSnapAppliedM`. -/
def srvSnapApplied (s ep : Loc) (sv : SnapshotM) (γ : ApplyNames) (ci : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (d : mvcc.KBReal) (A' : List EntryModel)
    (ss : Loc) (bp : GoString) (γm : GName) (γn : NetNames GF) (t : Loc) (c : TrN GF) (rs : trIds)
    (idm : w64) (lp al ast cl : Loc) : IProp GF :=
  iprop(∃ (γ' : ApplyNames) (TM' : MetaCI → IProp GF) (E' : apply.AEnv GF) (b' : GoInterface)
      (st' : ApplyState) (d' : mvcc.KBReal) (x' : apply.ApplyKV) (cs' : Loc) (L : List w64),
    ⌜beSucc γ E γ' E' ∧ E'.BkTie = srvBkTie d' ∧ d'.P = d.P ∧
      srvRestShape E' d'.γB cl (srvObjsOn al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot))) ∧
      loopOkL γ' st' sv.Metadata'.Index' ∧ ciEff γ' st'.k = sv.Metadata'.Index' ∧
      x'.log = kvModel γr.kv A' ∧ x'.crev = crevOf γr.kv A' ∧
      x'.chain = apply.alarmChain E.authOn (alarmHas (kvAlarms γr.kv.c0 A') alarmTyNoSpace) false ∧
      (∀ f, (netRh γn).member f → f ≠ idm → f ∈ L) ∧
      -- (I-L; D67 lead 10) `ci.be = s.be` at the new backend (`ci.SetBackend(newbe)`, `s.be = newbe`)
      b' = srvBeIface d'.be⌝ ∗
    isServer s γ' ci TM' E' ρ γr ∗
    epAppliedIAddr ep ↦ sv.Metadata'.Index' ∗ epAppliedTAddr ep ↦ sv.Metadata'.Term' ∗
    epDiskSnapAddr ep ↦ sv.Metadata'.Index' ∗ epMemSnapAddr ep ↦ sv.Metadata'.Index' ∗
    epConfState ep cs' ∗ csOptA cs' DFrac.discard sv.Metadata'.ConfState' ∗
    applyThread γ' st' ∗ applyBackend γ' ci b' ∗ srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗
    srvApplyKV s E' ρ.wait γ ρ.lw x' ∗ srvRest E' γr k0 A' ∗
    -- MERGE-TODO(close): `lean`'s `srvKVCloserW s E'` was here (the KV's closer; over the API, the
    -- apply thread's `mvccOpen E'.γ` in `srvApplyKV`)
    srvStopChans γr.raft.raft.cl γ' d' ∗ backend.bOpen d'.γB (1 : Qp).half ∗
    monoNatAuthOwn γm 1 (uint.nat sv.Metadata'.Index' + 1) ∗
    backend.bPath d'.γB.db bp ∗ backend.bFile d'.γB bp ∗
    trLive γn t c L ∗
    (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ isMvcc kv E'.γ ∗ ⌜kv = E'.kv⌝))

end defs

end EtcdGrove
end Perennial
