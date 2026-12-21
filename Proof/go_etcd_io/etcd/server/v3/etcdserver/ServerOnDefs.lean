/-
**The server's mode-indexed read-side vocabulary** (strict M1, 2026-11-06: split off `ServerOn`,
unchanged, so that the read side, `ReadOn`, does not import the built part and the boot, `InvBuild`,
`BuildGap`, `BuildAlloc`): the applied index's invariant in the auth mode `on`
(`kvLogAtM`, `kvLogsOkM`, `appliedPubM`, `kvLogsPubM`, `srvAppliedBodyM`, `srvAppliedInvM`, with
`kvLogsPubM_ok` and `appliedLogAt_kvLogAtM`, from `AppliedOn`), the server's uber-applier's auth
layer and contracts (`srvUberBase`, `srvUberOn`) and the KV invariants of the mode
(`srvKVInvsU`), and the certificates' invariant of the mode (`kvCertInv`). `ServerOn` imports it; its text and the names are `ServerOn`'s.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashSample
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTags
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVApplyOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModelM
public import Proof.go_etcd_io.etcd.server.v3.auth.Boot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.BaseAuth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StoreLatest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthReqDerive
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyFnKVL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyFnAdminL

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section appliedM
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The KV log `L` applied through the index `i` is the mode's KV model of a committed raft
log** (persistent; `kvLogAt` at `false`). -/
def kvLogAtM (γr : ReadNames) (i : w64) (L : mvcc.Log) : IProp GF :=
  iprop(∃ A : List EntryModel, srvRLogLb γr.raft A ∗
    ⌜uint.Z i = uint.Z γr.raft.ai0 + A.length ∧ L = kvModel γr.kv A⌝)

instance kvLogAtM_persistent (γr : ReadNames) (i : w64) (L : mvcc.Log) :
    Persistent (kvLogAtM (GF := GF) γr i L) := by
  unfold kvLogAtM; infer_instance

/-- **The applied logs are the mode's KV models of committed raft logs** (`kvLogsOk` at
`false`). -/
def kvLogsOkM (γr : ReadNames) (M : GMap w64 mvcc.Log) : IProp GF :=
  iprop(∃ Lb : List EntryModel, srvRLogLb γr.raft Lb ∗
    ⌜∀ k L, M.lookup k = some L → ∃ A, A <+: Lb ∧
      uint.Z k = uint.Z γr.raft.ai0 + A.length ∧ L = kvModel γr.kv A⌝)

instance kvLogsOkM_persistent (γr : ReadNames) (M : GMap w64 mvcc.Log) :
    Persistent (kvLogsOkM (GF := GF) γr M) := by
  unfold kvLogsOkM; infer_instance

instance kvLogsOkM_timeless (γr : ReadNames) (M : GMap w64 mvcc.Log) :
    Timeless (kvLogsOkM (GF := GF) γr M) := by
  unfold kvLogsOkM; infer_instance

/-- The store and any nonzero share of the apply thread's compaction
right agree. This includes the eighth retained by a shared writer. -/
theorem srvApi.compactFloor_of_share
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hp : mvcc.api.persistent.law (GF := GF))
    (kv : GoInterface) (γ : mvcc.api.MvccName) (Nx : mvcc.Log → IProp GF) (Cp : Int → IProp GF)
    (γs : srvApi.KVSNames) (q : Qp) (c : Int) :
    srvApi.kvStoreInvG kv γ Nx Cp γs ⊢ ghostVar γs.cr q c ={⊤}=∗
      ghostVar γs.cr q c ∗ mvcc.api.compactFloor γ c := by
  haveI := fun σ => hp.2.2.2.2.2.1 γ σ
  iintro Hk Hw
  iunfold srvApi.kvStoreInvG at Hk
  icases Hk with ⟨-, #Hi⟩
  iinv Hi with ⟨%σ, >Hs, Hst, >Hcr, Hsl, Hnl, Hnx, Hnx', Hrc, Hco⟩ Hclose
  icombine Hcr Hw gives %Heq
  icases mvcc.api.compactFloor_publish γ σ $$ Hs with ⟨Hs, #Hfl⟩
  imod Hclose $$ [Hs Hst Hcr Hsl Hnl Hnx Hnx' Hrc Hco] with -
  · inext; iexists σ; iframe
  imodintro
  iframe Hw
  rw [← Heq.2]
  iexact Hfl

/-- **The auth state and compact revision at the log applied through `i` is published** (persistent; the auth plan's
E3u, 2026-10-27): in the mode `on`, a committed raft log `A` through `i` whose model's auth state is
published (`authPubAt`); `True` at `false`. The applied index's invariant holds it of the current
applied index, so a linearizable reader, which waits for the applied index to reach its read index
before its auth check, gets a lower bound of the published index without a write of its own. -/
def appliedPubM (E : apply.AEnv GF) (γr : ReadNames) (i : w64) : IProp GF :=
  iprop(∃ A : List EntryModel, srvRLogLb γr.raft A ∗
      ⌜uint.Z i = uint.Z γr.raft.ai0 + A.length⌝ ∗
      mvcc.api.compactFloor E.γ (crevOf γr.kv A) ∗
      authPubAt E.authMode (kvRaftOfOn γr.kv.c0 γr.kv.ch0 (srvAuthSt0, γr.kv.log0, []) A).1)

instance appliedPubM_persistent (E : apply.AEnv GF) (γr : ReadNames) (i : w64) :
    Persistent (appliedPubM (GF := GF) E γr i) := by
  unfold appliedPubM <;> infer_instance

instance appliedPubM_timeless (E : apply.AEnv GF) (γr : ReadNames) (i : w64) :
    Timeless (appliedPubM (GF := GF) E γr i) := by
  unfold appliedPubM <;> infer_instance

/-- **The applied logs, and in the mode `on` the auth state at the current one published**
(`kvLogsOk` at `false`, by definition; `kvLogsOkM` and `appliedPubM` of the current applied
index `a`, `kvLogsPubM_iff`). -/
def kvLogsPubM (E : apply.AEnv GF) (γr : ReadNames) (M : GMap w64 mvcc.Log) (a : w64) :
    IProp GF :=
  iprop(kvLogsOkM γr M ∗ appliedPubM E γr a)

instance kvLogsPubM_persistent (E : apply.AEnv GF) (γr : ReadNames)
    (M : GMap w64 mvcc.Log) (a : w64) : Persistent (kvLogsPubM (GF := GF) E γr M a) := by
  unfold kvLogsPubM <;> infer_instance

instance kvLogsPubM_timeless (E : apply.AEnv GF) (γr : ReadNames)
    (M : GMap w64 mvcc.Log) (a : w64) : Timeless (kvLogsPubM (GF := GF) E γr M a) := by
  unfold kvLogsPubM <;> infer_instance

theorem kvLogsPubM_iff (E : apply.AEnv GF) (γr : ReadNames) (M : GMap w64 mvcc.Log)
    (a : w64) :
    kvLogsPubM (GF := GF) E γr M a ⊣⊢ kvLogsOkM γr M ∗ appliedPubM E γr a := by
  exact .rfl

/-- `kvLogsPubM` at a new current applied index `a'`, with the auth state there published (E3u;
`setAppliedIndex`). -/
theorem kvLogsPubM_move (E : apply.AEnv GF) (γr : ReadNames) (M : GMap w64 mvcc.Log)
    (a a' : w64) :
    kvLogsPubM (GF := GF) E γr M a ∗ appliedPubM E γr a' ⊢ kvLogsPubM E γr M a' := by
  iintro ⟨H, #Hp⟩
  icases (kvLogsPubM_iff E γr M a).1 $$ H with ⟨#Hk, -⟩
  iapply (kvLogsPubM_iff E γr M a').2
  iframe Hk Hp

/-- The auth state at the start published, at the applied index `0` (E3u; the start's raft log
empty). -/
theorem appliedPubM_zero (E : apply.AEnv GF) (γr : ReadNames)
    (hai : γr.raft.ai0 = W64 0) :
    srvRLogLb (GF := GF) γr.raft [] ⊢ mvcc.api.compactFloor E.γ (-1) -∗
      authPubAt E.authMode srvAuthSt0 -∗ appliedPubM E γr (W64 0) := by
  iintro #HL #Hf #Hp
  unfold appliedPubM
  iexists []
  iframe HL
  isplitr
  · ipureintro; rw [hai]; simp
  isplitr
  · iExactEq Hf; rfl
  simp only [kvRaftOfOn_nil]
  iexact Hp

/-- **The applied index's invariant's body in the mode `on`** (`srvAppliedBody` at `false`): its
applied logs the mode's KV models and, with auth on, the auth state at the current one published
(`kvLogsPubM`, E3u); (#90 S7b, pg34) T3′'s claim floor (`appliedFloor`, which names its writers). -/
def srvAppliedBodyM (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(∃ (v a : w64) (L : mvcc.Log) (M : GMap w64 mvcc.Log) (p : Bool),
    sync.atomic.ownUint64 (srvAppliedIndexAddr s) (DFrac.own 1) v ∗
    monoNatAuthOwn γr.applied (1 : Qp).half (uint.nat a) ∗
    ghostMapAuth γr.logs 1 M ∗ ghostVar γr.pend (1 : Qp).half p ∗
    ⌜uint.Z v ≤ uint.Z a ∧ appliedKeysOk M a p ∧ appliedMonoMap M⌝ ∗
    appliedLogAt γr a L ∗ srvApi.kvLogLb E.γs L ∗ kvLogsPubM E γr M a ∗ appliedFloor E γr a p)

/-- **The applied index's invariant in the mode `on`** (`srvAppliedInv` at `false`). -/
def srvAppliedInvM (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  inv srvN (srvAppliedBodyM s E γr)

instance srvAppliedInvM_persistent (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (srvAppliedInvM s E γr) := by
  unfold srvAppliedInvM; infer_instance

end appliedM

section appliedLemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- The applied logs of `kvLogsPubM` (E3u). -/
theorem kvLogsPubM_ok (E : apply.AEnv GF) (γr : ReadNames) (M : GMap w64 mvcc.Log)
    (a : w64) : kvLogsPubM (GF := GF) E γr M a ⊢ kvLogsOkM γr M := by
  iintro H
  icases (kvLogsPubM_iff E γr M a).1 $$ H with ⟨H, -⟩
  iexact H

/-- **An applied log is the mode's KV model of the committed raft log through its index**
(`appliedLogAt_kvLogAt`'s counterpart). -/
theorem appliedLogAt_kvLogAtM (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (i : w64) (L1 : mvcc.Log) :
    ⊢ srvAppliedInvM (GF := GF) s E γr -∗ appliedLogAt γr i L1 ={⊤}=∗ kvLogAtM γr i L1 := by
  iintro #Hinv #H1
  iunfold srvAppliedInvM at Hinv
  iinv Hinv with Hi Hclose
  iunfold srvAppliedBodyM at Hi
  icases Hi with ⟨%vat, %v, %L, %M, %p, Hat, >Hauth, >HM, >Hp, >%HMk, >#HL, >#Hc, >#Hkl, >Hfl⟩
  ihave %Hm1 : iprop(⌜M.lookup i = some L1⌝) $$ [HM]
  · iunfold appliedLogAt at H1
    iapply ghost_map_lookup $$ HM H1
  imod Hclose $$ [Hat Hauth HM Hp Hfl] with -
  · inext
    iunfold srvAppliedBodyM
    iexists vat, v, L, M, p
    iframe Hat Hauth HM Hp HL Hc Hkl Hfl
    ipureintro; exact HMk
  imodintro
  ihave #Hkl := kvLogsPubM_ok E γr M v $$ Hkl
  iunfold kvLogsOkM at Hkl
  icases Hkl with ⟨%Lb, #Hlb, %Hm⟩
  obtain ⟨A, hA, h1, h2⟩ := Hm i L1 Hm1
  iunfold kvLogAtM
  iexists A
  isplitr
  · iapply srvRLogLb_mono γr.raft A Lb hA $$ Hlb
  ipureintro; exact ⟨h1, h2⟩

end appliedLemmas

section uber
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The server's uber-applier's base applier's auth layer** (the auth plan's E3k; persistent):
its store and lessor the server's `authStore` and `lessor` fields' (`apply.uberBaseAuth`), what the
apply thread's latest-state KV triples come from (`apply.uberKVL_of_base`); with the store's
checks at the latest state in the environment's mode (`authStoreLatestM`, E3l: with auth on, of the
store's invariant), its range check at a reader's lower bound (`authStoreLbM`, E3s) and publication
(`authPublishM`, E3t), and (E3zb) with auth on, its request side bound to the request context's token
(`isReqAuthBound`, of the store's invariant: the header a request is stamped with names its
context's principal). -/
def srvUberBase (s : Loc) (ua : GoInterface) (E : apply.AEnv GF) (Ch : apply.KChan GF) : IProp GF :=
  iprop(∃ au le : GoInterface, srvAuthStoreAddr s ↦□ au ∗ srvLessorAddr s ↦□ le ∗
    apply.uberBaseAuth ua E Ch au le ∗ authStoreLbM E.authMode au E.RD ∗
    ∃ stl : Loc, ⌜au = auth.authIface stl⌝ ∗ authPublishM E.authMode stl ∗
      authStoreLatestM E.authMode au E.RD stl ∗
      □ (⌜E.authMode.isOn = true⌝ → auth.tpReady E.authMode -∗ isReqAuthBound au E.RD E.authMode))

instance srvUberBase_persistent (s : Loc) (ua : GoInterface) (E : apply.AEnv GF) (Ch : apply.KChan GF) :
    Persistent (srvUberBase s ua E Ch) := by
  unfold srvUberBase; infer_instance

/-- (step 6 of the auth-mode merge, 2026-10-30) **The server's uber-applier's latest-state `Apply`
contracts, with auth on** (persistent): for every environment with auth on and every uber-applier
the server holds (`applySnapshot` replaces it) with its base applier's auth layer (`srvUberBase`),
its KV contract (`apply.uberKVC`; until auth-lease S3c, 2026-11-15, given that the lessor finds no
lease, `srvLessorNil`, which the KV triples no longer read since S2), and its admin contract
(`apply.uberAdmC`) at every admin row's store, backend and write token. Whoever constructs the
uber-applier establishes its contract: `NewServer` with auth on (`uberKitM`); `applyEntryNormal`
reads it (`srvKVInvsM_uberOn`). (Strict M1, 2026-11-06: the admin contract at the environment's
batch lock invariant, one for every backend of the epoch, `⌜E.Pk = fun _ => Pk⌝`, as
`srvAuthApplyResB`'s.) -/
def srvUberOn (s : Loc) : IProp GF :=
  iprop(□ ∀ (E : apply.AEnv GF) (γa : auth.AuthNames) (ua : GoInterface) (γA : ApplyNames) (lw : GName), ⌜E.authMode = .on γa⌝ →
    srvUberBase s ua E (srvApi.srvChan γA lw) -∗
    (∀ γc : auth.AuthBkNames, ∃ stl : Loc, srvAuthStoreAddr s ↦□ auth.authIface stl ∗
        apply.uberKVC ua E (srvApi.srvChan γA lw) (.quota .backend) (auth.latestResC stl (.on γa) γc)) ∗
    (∀ (G : Prop) (stl bel : Loc) (T : auth.AuthBkNames) (Pk Wb : IProp GF), ⌜E.Pk = fun _ => Pk⌝ -∗
        □ (apply.bkWTFor E -∗ Wb) -∗
        srvAuthStoreAddr s ↦□ auth.authIface stl -∗
        apply.isAuthStepsX (auth.authIface stl) Pk E.f (.on γa) (auth.tieRes stl (.on γa))
          (adminW stl bel (.on γa) Pk E.f (auth.authWTok T) Wb) Wb E.RD G -∗
        apply.uberAdmC ua E (srvApi.srvChan γA lw) (adminWC stl bel γa Pk E.f T Wb)
          (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h))
          (auth.latestResC stl (.on γa) T) G))

instance srvUberOn_persistent (s : Loc) : Persistent (srvUberOn (GF := GF) s) := by
  unfold srvUberOn; infer_instance

/-- A revocable server publishes its lease journal to readers. -/
def srvJournal (E : apply.AEnv GF) (r : ReadNames) : IProp GF :=
  iprop(□ (⌜r.kv.lm = .revocable⌝ -∗
    ⌜E.lpRow ≠ none ∨ E.rawTag ≠ none⌝ ∗ leaseTags.monitor (mvcc.api.mvccLeases E.γ) r))

instance srvJournal_persistent (E : apply.AEnv GF) (r : ReadNames) :
    Persistent (srvJournal E r) := by unfold srvJournal; infer_instance

/-- **The apply thread's KV invariants in the auth mode `on`**: `srvKVInvsOff`, or at `on = true`
`srvKVInvs` from `srvAuthSt0` (the mode's KV and certificates' invariants, and the auth history's
tie to the log, `authHistTie`) with (step 6 of the auth-mode merge, 2026-10-30) the server's
uber-applier contracts (`srvUberOn s`). -/
def srvKVInvsU (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(srvKVInvs E γr ∗ srvUberOn s ∗ srvJournal E γr)

instance srvKVInvsM_persistent (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (srvKVInvsU (GF := GF) s E γr) := by
  unfold srvKVInvsU <;> infer_instance


/-- **A committed raft prefix's model has short keys, at the server's KV invariants in either auth
mode** (R8, 2026-11-07: `kvInv_keysA`/`kvInvOn_keysA`; what the restore's witness needs), and (#92
watchdist G1, 2026-12-10) writes each key at most once a revision. -/
theorem srvKVInvsM_keysA (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (A : List EntryModel) :
    ⊢ srvKVInvsU (GF := GF) s E γr -∗ srvRLogLb γr.raft A ={⊤}=∗
      ⌜mvcc.LogPutsLe etcdKeyMax (kvModel γr.kv A) ∧
        txn.NoDupKeysPerRev (kvModel γr.kv A)⌝ := by
  iintro #Hk #HA
  iunfold srvKVInvsU at Hk
  icases Hk with ⟨#Hk, -⟩
  iunfold srvKVInvs at Hk
  icases Hk with ⟨#HkI, -, #HrI, -⟩
  iapply (kvInvOn_keysA γr A) $$ HkI HrI HA

/-- `srvKVInvsU`'s KV invariants. -/
theorem srvKVInvsM_true (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvKVInvsU (GF := GF) s E γr ⊢ srvKVInvs E γr := by
  unfold srvKVInvsU; iintro ⟨#H, -⟩; iexact H

/-- **`srvKVInvs`'s rows** (auth-lease S3a, Draft rev 5 §3): with auth on, the model's lease mode the
environment's and the raft prefix empty. -/
theorem srvKVInvsM_rows (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvKVInvsU (GF := GF) s E γr ⊢ ⌜on = true → γr.kv.lm = E.lm ∧ γr.raft.pre = []⌝ := by
  unfold srvKVInvsU srvKVInvs
  iintro ⟨⟨-, -, -, -, -, -, -, %h, -⟩, -⟩
  ipureintro; intro _; exact ⟨h.1, h.2.1⟩

/-- `srvKVInvsU`'s uber-applier contracts. -/
theorem srvKVInvsM_uberOn (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvKVInvsU (GF := GF) s E γr ⊢ srvUberOn s := by
  unfold srvKVInvsU; iintro ⟨-, #H, -⟩; iexact H

/-- **The row's KV contract** at an uber-applier of the server (`srvUberBase`). -/
theorem srvUberOn_kv {γA : ApplyNames} {lw : GName} (s : Loc) (E : apply.AEnv GF) (γa : auth.AuthNames) (ua : GoInterface)
    (hM : E.authMode = .on γa) (γc : auth.AuthBkNames) :
    srvUberOn (GF := GF) s ∗ srvUberBase s ua E (srvApi.srvChan γA lw) ⊢
      ∃ stl : Loc, srvAuthStoreAddr s ↦□ auth.authIface stl ∗
        apply.uberKVC ua E (srvApi.srvChan γA lw) (.quota .backend) (auth.latestResC stl (.on γa) γc) := by
  iintro ⟨#H, #Hb⟩
  iunfold srvUberOn at H
  ihave ⟨#Hkv, -⟩ := H $$ %E %γa %ua %γA %lw %hM Hb
  iapply Hkv $$ %γc

/-- **The row's admin contract** at an uber-applier of the server (`srvUberBase`), at an admin
row's store, backend and write token. -/
theorem srvUberOn_adm {γA : ApplyNames} {lw : GName} (s : Loc) (E : apply.AEnv GF) (γa : auth.AuthNames) (ua : GoInterface)
    (stl bel : Loc) (T : auth.AuthBkNames) (Pk Wb : IProp GF) (hM : E.authMode = .on γa)
    (hPk : E.Pk = fun _ => Pk) {G : Prop} :
    srvUberOn (GF := GF) s ∗ srvUberBase s ua E (srvApi.srvChan γA lw) ∗ srvAuthStoreAddr s ↦□ auth.authIface stl ∗
      □ (apply.bkWTFor E -∗ Wb) ∗
      apply.isAuthStepsX (auth.authIface stl) Pk E.f (.on γa) (auth.tieRes stl (.on γa))
        (adminW stl bel (.on γa) Pk E.f (auth.authWTok T) Wb) Wb E.RD G ⊢
      apply.uberAdmC ua E (srvApi.srvChan γA lw) (adminWC stl bel γa Pk E.f T Wb)
        (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h))
        (auth.latestResC stl (.on γa) T) G := by
  iintro ⟨#H, #Hb, #Hf, #Hc, #Hsteps⟩
  iunfold srvUberOn at H
  ihave ⟨-, #Had⟩ := H $$ %E %γa %ua %γA %lw %hM Hb
  iapply Had $$ %G %stl %bel %T %Pk %Wb %hPk Hc Hf Hsteps

end uber

section lpCtx
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (the claim tie's ghost) **What `NewUberApplier`'s wand takes to make the server the uber applier's
`LeasePrimaryApplier`** (`apply.lpOk`; persistent): the package, the server's current backend with its hooks
(`srvBeHooked`, at some installed write protocol: `srvBeHookedAny`, D67 lead 25), the post-lock hook not nil, and the environment's lease-primary resource the server's
(`srvLpFix`); (#90 S7b, pg34, coordinator-E #84 7600057239) an applied index's invariant over `E` (`ApplyLeasePrimary`
raises T3′'s floor in it, `appliedFloor`). -/
def srvLpCtx (s : Loc) (γk : KVNames) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (E : apply.AEnv GF) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvBeHookedAny s γ ci cl E ∗
    ⌜E.f ≠ func.nil ∧ srvLpFix s γk E⌝ ∗ ∃ γr : ReadNames, srvAppliedInvM s E γr)

instance srvLpCtx_persistent (s : Loc) (γk : KVNames) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (E : apply.AEnv GF) :
    Persistent (srvLpCtx (GF := GF) s γk γ ci cl E) := by
  unfold srvLpCtx; infer_instance

end lpCtx

end EtcdGrove
end Perennial
