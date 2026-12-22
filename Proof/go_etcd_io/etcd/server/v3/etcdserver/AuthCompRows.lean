/-
**The server's rows over the auth component** (the auth-component refactor's stage 2, 2026-11-04; the
statements frozen by the user, 2026-11-04, `notes/decisions.md`, "The auth component, stage 2"):
the rows the five merged linked specs (`run`, `start`, `Start`, `applyAll.specBatch`;
`AppliedIndex` is over a model row) are written over, indexed by the slot `C : AuthC` (`AuthComp`)
where today's are indexed by `on : Bool` or split into off/on twins, each with its bridge to
today's rows (under `hC : E.authMode = C.mode` where a row reads the environment's mode).

* model and flag rows stay `Bool`, used at `C.isOn` (`kvInv`, `srvAppliedInvM`, `srvCM`, ...;
  `kvRunM`, new here, joins them);
* resource rows and their containers: `srvApplyKVC`, `srvKVInvsC`, `srvAtomicsC`, `isServerC`,
  `applyBuiltC`, `isServerBuiltC`, `applyStartC`, `isServerRunC`.

Today's rows stay until their last spec moves (stage 3). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthComp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopApi

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The KV names' ties to the environment with auth off** (`srvKVInvsOff`'s): the compaction mode
and retention, and the lease-granting mode, the environment's. Nothing with auth on, where they
have no producer (`kvTieM`, ReqOn, is a different row: the request side's). -/
def kvNameTiesM (E : apply.AEnv GF) (γr : ReadNames) : Prop :=
  True

/-- **The store's witness in the auth mode `on`** (R6, 2026-11-07, the `lean` merge: `srvKVInvsOff`'
`kvNxOff`, `srvKVInvs`'s `kvNxOn` from `srvAuthSt0`). -/
def kvNxM (γr : ReadNames) : mvcc.Log → IProp GF :=
  kvNxOn γr.raft γr.kv

/-- **The apply thread's KV ghost state at `A`** (a model row): `kvRun` off (the auth state `st`
unused), `kvRunAtOn` at `st` on. -/
def kvRunM (γr : ReadNames) (ai₀ c₀ : w64) (A : List EntryModel) (x : apply.ApplyKV)
    (st : auth.AuthState) : IProp GF :=
  kvRunAtOn γr ai₀ c₀ A x st

/-- **The apply thread's applier state** at `x` and the model's auth state `st` (`srvApplyKV`
off, `srvApplyKVOn` on: `srvApplyKVM`'s, with the auth part the component's). -/
def srvApplyKVC (C : AuthC) (s : Loc) (E : apply.AEnv GF) (γw : GName) (γA : ApplyNames) (lw : GName)
    (x : apply.ApplyKV) (st : auth.AuthState) (B : IProp GF := srvBeOwn s E lw)
    (Ch : apply.KChan GF := srvApi.srvChan γA lw) : IProp GF :=
  iprop(∃ ua : GoInterface, srvUberApplyAddr s ↦ ua ∗ apply.applierFor ua E Ch ∗
    srvApplyKVW E Ch ua x ∗
    B ∗ revAuth E x.log ∗ acRes C s E Ch ua st ∗
    (∃ (w : GoInterface) (RD : IProp GF), srvWAddr s ↦□ w ∗
      waitOk w RD (fun ot id => waitRegdOpt γw id ot) (fun ot id => waitGoneOpt γw id ot) ∗ RD) ∗
    -- (the lease-expiry merge) the lessor's range deleter (`srvApplyKV`'s, `srvApplyKVOn`'s)
    (∃ rd : GoFunc, lease.rdOwn (mvcc.api.mvccLeases E.γ) rd ∗ mvcc.api.mvccDeleter rd E.γ))

/-- **The apply thread's KV invariants** (`srvKVInvsU`'s): the mode's KV and certificates'
invariants from `srvAuthSt0`, the raft log's, the KV names' ties (off's, `kvNameTiesM`), the modes
the component needs (`acModesOk`: on, compaction off), and the component's
invariants (`acInv`). (R6, 2026-11-07, the `lean` merge: `lean`'s tie `E.γ.cok = γr.kv.cok` and
mvcc's permit invariant `crevPermIs` replaced, as in `srvKVInvsOff`/`srvKVInvs`, by the store
invariant at the chain's witness and permit, `envWitOk`, the permit `kvCpOk` and the witness the
mode's model's, `kvNxM`; `acModesOk` at the KV names' compaction mode, `srvKVInvs`'s.) -/
def srvKVInvsC (C : AuthC) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(kvInv γr.raft γr.kv ∗ kvCertInv γr.raft γr.kv ∗
    srvRaftLogInv γr.raft ∗ □ srvApi.kvStoreInvG E.kv E.γ E.Nx E.Cp E.γs ∗
    ⌜envWitOk E ∧ E.Cp = kvCpAt γr⌝ ∗ ⌜E.Nx = kvNxM γr⌝ ∗
    ⌜kvNameTiesM E γr⌝ ∗ ⌜acModesOk C γr.kv.lg⌝ ∗
    -- (auth-lease S3a) on, `srvKVInvs`'s lease-mode and empty-prefix rows
    ⌜γr.kv.lm = E.lm ∧ γr.raft.pre = [] ∧ γr.kv.cret = E.cret⌝ ∗ acInv C s E γr ∗
    -- (auth-lease S4 item 7b F4) the lessor-window tie (`srvKVInvsOff`'s, `srvKVInvs`'s)
    srvApi.winTieRes E (clusterNoSnap γr.raft.raft.cl → E.lg = false) ∗
    -- (D11 (β′), ledger amendment 2) the admin gate the KV names' auth flag (`srvKVInvs`'s; I-L)
    ⌜E.adminGate → γr.kv.au = true⌝ ∗ srvJournal E γr)

instance srvKVInvsC_persistent (C : AuthC) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (srvKVInvsC (GF := GF) C s E γr) := by
  unfold srvKVInvsC; infer_instance

/-- **The server's atomics** (`srvAtomicsM`'s). -/
def srvAtomicsC (C : AuthC) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(srvAppliedInvM s E γr ∗
    inv srvN (∃ v : w64, sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) v) ∗
    srvKVInvsC C s E γr)

instance srvAtomicsC_persistent (C : AuthC) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (srvAtomicsC (GF := GF) C s E γr) := by
  unfold srvAtomicsC; infer_instance

/-- **The apply thread's view of the server** (`isServerM`'s). -/
def isServerC (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    -- (D1b, 2026-12-14; ledger) the batch-lock data family (`srvFieldsAtM`'s)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    -- (ledger "Amendment D1 held family, layer 2") the hook lock's held family (`srvBeHooked`'s; default the lock's)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) : IProp GF :=
  iprop(⌜ρ.rd = γr⌝ ∗ isServerCI s γ ci γr.raft.raft.cl TRow.triv Lk CIP ∗
    srvLatePub ρ.lw γr E ∗ (∃ v : SrvFields, srvFieldsAtM s γ ci γr.raft.raft.cl TM E ρ v (PrW := PrW) (HkS := HkS) (TMs := TMs) (TMh := TMh)) ∗
    srvAtomicsC C s E γr ∗ srvGenAt s E ρ ∗ srvRaftNode s ρ.raft ∗
    ⌜threadBound GF ≤ backend.rdPoolN⌝ ∗
    -- (no-mode N3 m5a) `isServerM`'s: auth on
    ⌜E.authMode.isOn = true⌝ ∗ srvLeaseSite s E)

instance isServerC_persistent (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Lk : TLink GF) (PrW : GMap GoString backend.BktData → IProp GF)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    [∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] (TMs : TMFam GF) (TMh : ApplyNames → TMFam GF) :
    Persistent (isServerC C s γ ci TM E ρ γr Lk PrW CIP HkS TMs TMh) := by
  unfold isServerC; infer_instance

/-- **The apply thread's resources when `start` begins** (`applyBuilt` off, `applyBuiltOn` on,
with `kvRunOn []`'s auth state named: `srvAuthSt0`). -/
def applyBuiltC (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (γr : ReadNames) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (lw : GName) : IProp GF :=
  iprop(∃ (st₀ : ApplyState) (a t : w64) (f : Bool),
    -- (AR-9, 2026-12-02) loaded (`loopOkL`: a first start's `bootstrapBackend` loads the index)
    applyThread γ st₀ ∗ ⌜loopOkL γ st₀ ai₀ ∧ c₀ = ciEff γ st₀.k⌝ ∗ applyBackend γ ci b ∗ ⌜srvBeTie E b⌝ ∗
    ciApplying ci a t ∗
    -- (keepfix (c)) the apply thread's mirror of the raft term field: 0 on a first start (`applyBuilt`'s)
    ciRaftTerm γ.ci (W64 0) ∗
    srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvBeOwn s E lw ∗
    (∃ ua : GoInterface, srvUberApplyAddr s ↦ ua ∗ acRes C s E (srvApi.srvChan γ lw) ua srvAuthSt0 ∗
      apply.applierFor ua E (srvApi.srvChan γ lw) ∗ srvApplyKVW E (srvApi.srvChan γ lw) ua x₀) ∗
    revAuth E x₀.log ∗
    -- (the lease-expiry merge) the lessor's range deleter (`applyBuilt`'s, `applyBuiltOn`'s)
    (∃ rd : GoFunc, lease.rdOwn (mvcc.api.mvccLeases E.γ) rd ∗ mvcc.api.mvccDeleter rd E.γ) ∗
    srvAppliedOwn γr ai₀ ∗ appliedLogAt γr ai₀ x₀.log ∗ kvRunM γr ai₀ c₀ [] x₀ srvAuthSt0 ∗
    srvRestM E γr γr.raft.raft.boot.length [] ∗ srvApRes s γr γr.raft.raft.boot.length [] ∗ srvForceSnapAddr s ↦ f ∗ acTok γr.raft C (ciEff γ st₀.k))

/-- **`Hsnap`'s restart form** (R2d'a A9; `rnSnapOnce`'s, `InvRunRes.lean:334`): `run`'s one call of
the raft storage's `Snapshot()` (`server.go:760` at `673da07c8`) answers a snapshot at index `i` and
term `t` whose conf state is read-only and reports the voters after the ghost log `A₀` (`epCsAt γ A₀`:
at a restart the WAL snapshot's `ConfState`, `bootstrap.go:449-478`; nothing at `A₀ = []`), with a
lower bound of the storage's snapshot (`memSnapLb γs 0`, the writers' handle; a first start's from
`memSnapNone`) and the storage's invariant. -/
def rnSnapOnceR (rg : GName) (cl : Cluster) (nk : GName) (ms : Loc) (γs : MemStorNames) (i t : w64)
    (γ : ServerRaftNames) (k0 : Nat) (A₀ : List EntryModel) (applied : GName) (n : NodeH) (boot : Nat) : IProp GF :=
  iprop(∀ Φ : val → IProp GF,
    ▷ (∀ (sn pm cs : Loc) (sv : SnapshotM),
      ⌜sv.Metadata'.Index' = i ∧ sv.Metadata'.Term' = t ∧ pm ≠ null ∧ cs ≠ null ∧ boot ≤ uint.nat i⌝ -∗
      ownSnapM sn DFrac.discard sv -∗
      sn.[go_etcd_io.raft.v3.raftpb.Snapshot, go!"Metadata"] ↦□ pm -∗
      pm.[go_etcd_io.raft.v3.raftpb.SnapshotMetadata, go!"ConfState"] ↦□ cs -∗
      epCsOk cs -∗ epCsAt γ k0 A₀ cs -∗ (|==> memSnapLb γs 0) -∗
      (letI : MemStorReg GF := ⟨rg⟩; srvAttachedMem ms γs cl nk applied n boot) -∗
      monoNatAuthOwn applied 1 0 -∗
      Φ (PairV #sn #(GoInterface.nil))) -∗
    WP (App (Val (ms @!! go.GoType.PointerType go_etcd_io.raft.v3.MemoryStorage.ty @!! go!"Snapshot"))
      (Val #())) {{ Φ }})

/-- **`applyBuiltC`'s restart form** (restart S4, 2026-11-12): the apply thread's resources when
`start` begins at Go's index `ai` (the storage snapshot's, `|P|`), with the backend's ghost log `A₀`:
the ghost rows at `A₀` (the applied index `g₀ = ai₀ + |A₀|`, the consistent index `ciEff` at `g₀`,
`kvRunM`, `srvRest`, `srvApRes`), Go's at `ai` (`loopOk`), the auth state `sa₀` the one after `A₀`.
`srvRestartAtR` less what `start` adds (the wait group's reader, `srvApplyKVC`'s assembly, the
snapshot path's `srvSnapOwn`). A first start's `applyBuiltC` is its instance `A₀ = []`
(`applyBuiltR_first`). -/
def applyBuiltR (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (γr : ReadNames) (k0 : Nat) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV)
    (A₀ : List EntryModel) (ai : w64) (rt₀ : w64) (lw : GName)
    (qo : Option Qp := none)
    -- (ledger "Amendment D1 start at the families") the applier's channel and backend row
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn) : IProp GF :=
  iprop(∃ (st₀ : ApplyState) (a t : w64) (f : Bool) (g₀ : w64) (sa₀ : auth.AuthState),
    applyThreadOpt γ qo st₀ ∗
    ⌜loopOk γ st₀ ai ∧ g₀ = ciEff γ st₀.k ∧ uint.Z g₀ = uint.Z ai₀ + A₀.length⌝ ∗
    applyBackend γ ci b ∗ ⌜srvBeTie E b⌝ ∗ ciApplying ci a t ∗
    -- I-L. Keep the exact term of the restored HardState until run starts.
    ciRaftTerm γ.ci rt₀ ∗
    srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗
    mvcc.api.mvccReaders E.γ 1 ∗ be s E lw ∗
    (∃ ua : GoInterface, srvUberApplyAddr s ↦ ua ∗ acRes C s E (Chan γ lw) ua sa₀ ∗
      apply.applierFor ua E (Chan γ lw) ∗ srvApplyKVW E (Chan γ lw) ua x₀) ∗
    revAuth E x₀.log ∗
    (∃ rd : GoFunc, lease.rdOwn (mvcc.api.mvccLeases E.γ) rd ∗ mvcc.api.mvccDeleter rd E.γ) ∗
    srvAppliedOwn γr g₀ ∗ appliedLogAt γr g₀ x₀.log ∗ kvRunM γr ai₀ c₀ A₀ x₀ sa₀ ∗
    srvRestM E γr k0 A₀ ∗ srvApRes s γr k0 A₀ ∗ srvForceSnapAddr s ↦ f ∗ acTok γr.raft C (ciEff γ st₀.k) ∗
    -- (AR-9, 2026-12-02) the consistent index's load supply, beside `loopOk`: a restart whose backend
    -- `recoverSnapshot` made from the WAL's snapshot starts unloaded
    ciLoadSup γr.raft.raft.cl γ st₀)

/-- **The built restart form** (restart S4, 2026-11-12; `/shared/tmp/restart-s4/plan.md` §1.3, D1):
`isServerBuiltC`'s start conjuncts at the restart point. `P`, the log raft handed before this
incarnation (in Go `A₀`'s prefix up to the WAL snapshot's index `σ.b`), is pinned by the loop's and
the apply side's tokens at it (the raft loop's `cum` authority) and by the storage snapshot's index
`|P|` (`rnSnapOnceR`, whose conf state reports the voters after the backend's log `γn.a0`); its last
term is the snapshot's (`at₀`, Go's `appliedt`); the apply thread's resources are at `γn.a0`, Go's
index `|P|` (`applyBuiltR`). (Restart S6, CP2 review finding 1, 2026-11-13) The snapshot path's
resources at the ghost index `ai₀ + |γn.a0|` (`srvSnapOwn`: the member's removal counter at most
`ai₀ + |γn.a0| + 1`; route (C), decided by etcd-grove-81: the ghost index, which the stop's image
bounds, `c ≤ i + 1` with `i = |A|`; first written at Go's index `|P|`, which the image does not bound), in
place of `isServerBuiltC`'s first-start row `Hsnapb` (`srvSnapBoot`, the counter at `0`), which a
restart cannot give: the counter's authority is the stopped incarnation's (its invariant is the
member's snapshot directory's, which the restart reuses), and a mono-nat authority does not go down.
A first start is the instance `P = []`, `γn.a0 = []`, the counter at `0` (`srvBuiltRestartR_first`). -/
def srvBuiltRestartR (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (γr : ReadNames) (k0 : Nat) (γn : RNNames GF) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (lw : GName) :
    IProp GF :=
  iprop(∃ P : List EntryModel, ⌜P <+: γn.a0 ∧ lastTermIs P at₀⌝ ∗
    (∃ ms : Loc, rnRaftStorageAddr (srvRAddr s) ↦□ ms ∗
      rnSnapOnceR γn.node.reg γn.node.cl γn.key ms γn.γs (W64 P.length) at₀ γr.raft γn.k0 γn.a0 γr.cursor γn.nl γn.snap0) ∗
    rnLoopTok γn P ∗ rnApplyTok γn P ∗
    applyBuiltR C s γ ci b E γr k0 ai₀ c₀ x₀ γn.a0 (W64 P.length) γn.t0 lw ∗
    srvSnapOwn s ci E γr γ (ai₀ + W64 γn.a0.length))

set_option linter.unusedVariables false in
/-- **`start`'s construction premise less the stop's slot** (restart S6, CP2 review finding 3g,
2026-11-13: `isServerBuiltC`'s rows, defined once, so that the restart's built part, `srvBuiltR`, is
this at `.off` and not a copy that could drift): the model rows at `C.isOn`, the KV invariants and
the apply thread's resources the component's, at the restart point (`HBr`, which since CP2 also holds
the snapshot path's resources, `srvSnapOwn` at the ghost index `ai₀ + |γn.a0|`, in place of the first-start row
`Hsnapb`). (`N`, unused, as before.) -/
def srvBuiltRC (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    IProp GF :=
  iprop("#Hci" ∷ isServerCI s γ ci γr.raft.raft.cl TRow.triv (srvLink γr.raft.raft ρ.lw) ∗
    "#Hlp" ∷ srvLatePub ρ.lw γr E ∗
    "#Hfb" ∷ (∃ v : SrvFields, srvFieldsBuilt s γ ci γr.raft.raft.cl TM E γr.kv γr.raft.raft ρ.lw v) ∗
    "#Hreqb" ∷ (∃ v : ReqFields, srvReqBuiltM s E ρ v) ∗
    "#Hrdb" ∷ (∃ v : ReadFields, srvReadBuilt s E v) ∗
    "#Hrunb" ∷ (∃ v : RunFields, srvRunBuilt s v) ∗
    -- (M2, S4) the compactor's run, once (`start` spends it)
    "Hcrun" ∷ (∃ c : GoInterface, srvCompactorAddr s ↦□ c ∗ compactorRun s E c) ∗
    "#Hsab" ∷ srvApplyAllBuilt s γr ∗
    "#Hai" ∷ srvAppliedInvM s E γr ∗
    "#Hkvi" ∷ srvKVInvsC C s E γr ∗
    "#Hti" ∷ inv srvN (∃ t : w64, sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) t) ∗
    "#Hci'" ∷ srvCommittedInv s γr ∗
    "#Hrn" ∷ isRaftNode Er γn (srvRAddr s) ∗
    -- (restart S4, 2026-11-12: R2d'a A6's `γn.a0 = []`, a first start, dropped; the restart point's
    -- conjuncts are `HBr`'s)
    "%HEr" ∷ ⌜Er.C = srvCM ρ E ai₀ c₀ x₀ ∧ Er.γr = γr ∧
      (uint.Z c₀ ≤ uint.Z ai₀ ∧ γn.pre = [] ∧ ai₀ = W64 0)⌝ ∗
    -- (2026-10-30, the repair) the apply side's half of the node's running token
    "Hrunh" ∷ (letI := srvStor (GF := GF) γn.node; nodeRunning γn.nl γn.node.cl srvClusterN (1 : Qp).half) ∗
    -- (2026-10-31) the WAL's open token: the apply side's half (its disk snapshot's `SaveSnap`, which
    -- `run` gives the raft loop with `raftNode.stop`) and the loop's (`raftNode.start`'s); the disk
    -- cooperating (`storage.diskOk`, `NewServer`'s premise)
    -- (G2 keep mode, 2026-12-02) the loop's share `LW` (`isServerRunC`'s)
    "Hwth" ∷ rnWalTokA γn (srvRAddr s) (1 : Qp).half ∗ "Hwtl" ∷ LW ∗
    "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
    -- (2026-11-02, the lease-grant plan's D2) in a cluster that grants leases, the open
    -- cases (`srvGrantOpen`, `NewServer`'s precondition); (2026-11-04, the lease-expiry plan's
    -- Part C) as the lease subsystem's sealed premise at some mode (`lease.runCfg`)
    "%Hslg" ∷ ⌜∃ m : lease.Mode, lease.runCfg (GF := GF) γr.kv.lm m⌝ ∗
    "%Hρrd" ∷ ⌜ρ.rd = γr⌝ ∗
    -- (J8b, 2026-11-01) the server's member id is the raft node's (`applyAll.specSnapM`'s member id
    -- against the snapshot payload's `nodeSnapLocal … γn.id`)
    "#Hmid" ∷ srvMemberIDAddr s ↦□ γn.id ∗
    -- (2026-11-02, the cluster-rows stage) the member id a voter (the monitors' permission,
    -- `srvMonitorPermitM_of`: its attribute requests name it)
    "%Hmidc" ∷ ⌜γn.id ∈ γr.raft.raft.cfg⌝ ∗
    -- (J8b, 2026-11-01) the meta reads of the backends a snapshot opens (`bootOk`'s `#HmetaSnap`)
    "#HmetaSnap" ∷ srvMetaSnap γr.raft.raft.cl γ ∗
    -- (restart S4, 2026-11-12) the restart point: the storage's snapshot, the loop's and the apply
    -- side's tokens at `P`, the apply thread's resources at `γn.a0` (until then `Hsnap` (`rnSnapOnce`
    -- at `ai₀`), `Hloop`/`Happly` at `[]` and `Happ` (`applyBuiltC`), a first start's)
    "HBr" ∷ srvBuiltRestartR C s γ ci b E γr k0 γn ai₀ at₀ c₀ x₀ ρ.lw ∗
    "Hsend" ∷ Er.S ∗
    "Hrdone" ∷ rnWorkerStartTok Er.keep γn (srvRAddr s) ∗
    "#HNR" ∷ □ (|==> idCred ρ.ids 1) ∗
    "#Hcv" ∷ clusterVersionOk s ∗
    "#Hcci" ∷ context.isClosedchanInit ∗
    "#Hwci" ∷ waitClosecInit ∗
    -- (the backend-auth-split stage, 2026-11-02) within the backend's pool of readers (`2 ^ 28`;
    -- until then `2 ^ 31`, `GoAttach`'s)
    "%Hbound" ∷ ⌜threadBound GF ≤ backend.rdPoolN⌝ ∗
    -- (revoke-open, 2026-11-06) what `NewServer` built for the revocation
    "#Hrvkb" ∷ srvRevokeBuilt s E ∗
    "Hw" ∷ (∃ w : GoInterface, srvWAddr s ↦ w) ∗
    "Haw" ∷ (∃ aw : GoInterface, srvApplyWaitAddr s ↦ aw) ∗
    -- (auth-schema-fix S1 option A) the right to fire the token provider's readiness
    "Htpp" ∷ srvTpPend s E.authMode ∗
    "Hdone" ∷ (∃ c : Loc, srvDoneAddr s ↦ c) ∗
    "Hstop" ∷ (∃ c : Loc, srvStopAddr s ↦ c) ∗
    "Hstopping" ∷ (∃ c : Loc, srvStoppingAddr s ↦ c) ∗
    "Hctx" ∷ (∃ c : GoInterface, srvCtxAddr s ↦ c) ∗
    "Hcancel" ∷ (∃ c : GoFunc, srvCancelAddr s ↦ c) ∗
    "Hread" ∷ (∃ r : Loc, srvReadAddr s ↦ r) ∗
    "Hlc" ∷ ((∃ n : Loc, srvLeaderChangedAddr s ↦ n) ∗ srvLeaseStartOwn s) ∗
    "Hsc" ∷ (∃ n : w64, srvSnapCountAddr s ↦ n) ∗
    -- (auth-lease S4, 2026-11-16, L1 option 1) in the cluster's no-snapshot mode at least the
    -- receipts' bound (`isServerApplyAll`'s, `compactRaftLog` at index `1`)
    "Hscu" ∷ (∃ n : w64, srvSnapCatchUpAddr s ↦ n ∗
      ⌜clusterNoSnap γr.raft.raft.cl → receiptBound GF ≤ uint.Z n⌝) ∗
    "Hwg" ∷ srvWgAddr s ↦ (zero_val sync.WaitGroup) ∗
    "HwgMu" ∷ srvWgMuAddr s ↦ (zero_val sync.RWMutex) ∗
    "Hcomm" ∷ (∃ c : w64, srvCommittedOwn γr c) ∗
    "Hnot" ∷ (∃ x : Loc × NeedNames, ghostVar γr.notifier 1 x) ∗
    "Hlr" ∷ srvLgReader s ∗
    "Hlrl" ∷ srvLgReader s ∗
    "Hfcr" ∷ (∃ n : Loc, srvFirstCommitAddr s ↦□ n ∗ notifyReader n) ∗
    "HWB" ∷ srvWTBudget E ∗
    -- (2026-10-26, D22 J1a, until restart S6's CP2 also `"Hsnapb" ∷ srvSnapBoot s ci E γr γ`, what the
    -- snapshot path takes of the construction: since CP2 inside `HBr`, at the restart point)
    "Hwtok" ∷ idWaitTok ρ.ids)

/-- **`start`'s construction premise** (`srvBuiltRC`'s rows and the stop's slot). Implied by
`isServerBuilt` off and `isServerBuiltOn` on with the stop's slot (`isServerBuiltM_C`, a first start
at `P = []`), and strictly weaker since S4 (until then equivalent). -/
def isServerBuiltC (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    IProp GF :=
  iprop(srvBuiltRC C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW ∗
    -- (2026-11-05, the restart plan's R2c-3) what `NewServer` kept for the stop, which `start`
    -- hands `run` (`srvStop.slot`)
    "Hskeep" ∷ srvStop.slot s E γn Er)

/-- **The apply thread's resources when `run` starts** (R2d'a A9): the apply thread's resources when `run` starts at Go's
index `ai` (`ep.appliedi`'s first value, the WAL snapshot's index), with the backend's ghost log
`A₀`: the ghost rows at `A₀` (the applied index `g₀ = ai₀ + |A₀|`, `kvRunM`, `srvRest`, `srvApRes`,
the consistent index `ciEff` at `g₀`, `bootstrap.go:255-273`), Go's at `ai` (`loopOk`, the snapshot
resources). The auth state `sa₀` is the one after `A₀` (`kvRunM`'s, with auth on the state
`A₀`'s admin entries leave, which Go's auth store recovers from the backend at the consistent
index), existential so that an auth-on restart whose log changed auth meets it; a first start's is
`srvAuthSt0`. (keepfix (c) step 1) The raft term's mirror starts at the restored term `rt₀`. -/
def srvRestartAtR (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (γr : ReadNames) (k0 : Nat) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (γw : GName)
    (A₀ : List EntryModel) (ai : w64) (rt₀ : w64) (lw : GName) : IProp GF :=
  iprop(∃ (st₀ : ApplyState) (a t : w64) (f : Bool) (g₀ : w64) (sa₀ : auth.AuthState),
    applyThread γ st₀ ∗
    ⌜loopOk γ st₀ ai ∧ g₀ = ciEff γ st₀.k ∧ uint.Z g₀ = uint.Z ai₀ + A₀.length⌝ ∗
    applyBackend γ ci b ∗ ⌜srvBeTie E b⌝ ∗ ciApplying ci a t ∗
    ciRaftTerm γ.ci rt₀ ∗
    srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗
    srvWgReader s ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvApplyKVC C s E γw γ lw x₀ sa₀ ∗
    srvAppliedOwn γr g₀ ∗ appliedLogAt γr g₀ x₀.log ∗ kvRunM γr ai₀ c₀ A₀ x₀ sa₀ ∗
    srvRestM E γr k0 A₀ ∗ srvApRes s γr k0 A₀ ∗ srvForceSnapAddr s ↦ f ∗ acTok γr.raft C (ciEff γ st₀.k) ∗
    -- (restart S6, CP2 route (C), 2026-11-13) at the ghost index `g₀` (until then Go's `ai`)
    srvSnapOwn s ci E γr γ g₀ ∗
    -- (AR-9, 2026-12-02) the consistent index's load supply (`applyBuiltR`'s)
    ciLoadSup γr.raft.raft.cl γ st₀)

/-- **`isServerRunC`'s restart conjuncts** (R2d'a A9, Q24 (c), in the hub since swap batch 5,
2026-11-07; restart S4, 2026-11-12, at any WAL snapshot index, `/shared/tmp/restart-s4/plan.md` §1.1,
D1): the server's names start at index `0` (`γn.pre = []`, `ai₀ = 0`: `rnEnvOk` unchanged, the
ghost log counted from raft's first entry); `P`, the log raft handed before this incarnation (in Go `A₀`'s prefix up to the WAL
snapshot's index `σ.b`, `P = []` at a first start or `σ.b = 0`), is Go's start: the storage's
snapshot at index `|P|` with term `at₀`, `P`'s last term (`ep.appliedi`, `appliedt`, `server.go:808-814`
at `673da07c8`), the loop's and the apply side's tokens at `P`; the backend's ghost log `A₀`
(`γn.a0`) is replayed through the window `(|P|, |A₀|]`.
- pure: `γn.a0 = A₀`, `P <+: A₀`, `lastTermIs P at₀`, `A₀`'s entries normal or conf changes, and room
  past it (`ai₀ + |A₀| + 1 < 2^64`); the last two are R2d'a's restart-only premises 6 and 7, which
  `start` derives from row 8 in `isRaftNode` (Q38 (a), `srvRunRows_of_rn`);
- `rnSnapOnceR` at index `|P|`, the conf state at `A₀`;
- `srvRestartAtR` at `A₀`, Go's index `|P|`;
- `rnLoopTok γn P`, `rnApplyTok γn P` (until S4 `isServerRunC`'s, at `[]`).
At `A₀ = P = []` they are a first start's (`srvRunRestartR_first`). -/
def srvRunRestartR (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (Er : RNEnv GF) (γn : RNNames GF)
    (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (γw : GName) : IProp GF :=
  iprop(∃ (A₀ P : List EntryModel),
    ⌜Er.C = srvCM ρ E ai₀ c₀ x₀ ∧ Er.γr = γr ∧
      (uint.Z c₀ ≤ uint.Z ai₀ ∧ γn.pre = [] ∧ ai₀ = W64 0) ∧
      γn.a0 = A₀ ∧ P <+: A₀ ∧ lastTermIs P at₀ ∧
      (∀ m ∈ A₀, m.typ = W32 0 ∨ m.typ = W32 1) ∧
      uint.Z ai₀ + A₀.length + 1 < 2 ^ 64 ∧
      -- (auth-lease S4, 2026-11-16) in the cluster's no-snapshot mode a first start
      -- (`rnRestartOk_mode`)
      (clusterNoSnap γn.node.cl → A₀ = [])⌝ ∗
    (∃ ms : Loc, rnRaftStorageAddr (srvRAddr s) ↦□ ms ∗
      rnSnapOnceR γn.node.reg γn.node.cl γn.key ms γn.γs (W64 P.length) at₀ γr.raft γn.k0 A₀ γr.cursor γn.nl γn.snap0) ∗
    srvRestartAtR C s γ ci b E γr k0 ai₀ c₀ x₀ γw A₀ (W64 P.length) γn.t0 ρ.lw ∗
    rnLoopTok γn P ∗ rnApplyTok γn P)

/-- **What `run` needs**, at a first start or a restart (R2d'a swap batch 5, 2026-11-07: the start's
conjuncts are `HRr ∷ srvRunRestartR`, the backend's ghost log `A₀ = γn.a0`; restart S4, 2026-11-12:
at any WAL snapshot index, with Go's start log `P` and the tokens at it in `HRr`; until then `InvRun.lean`'s `isServerRun` off and `RunOn.lean`'s `isServerRunOn` on, both deleted
2026-11-07). The stop
requests' `SP` and the done channel's `DQ`, and (R2c-4) the stop's slot, `srvStop.slot`. -/
def isServerRunC (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (Er : RNEnv GF) (γn : RNNames GF)
    (γg : GoNames) (γcx : context.ContextNames) (γd : ChanNames) (v : RunFields)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV)
    (SP : IProp GF := iprop(False)) (DQ : IProp GF := iprop(True))
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) : IProp GF :=
  iprop("#Hsrv" ∷ isServerC C s γ ci TM E ρ γr ∗
    "#Hsa" ∷ isServerApplyAll s γr ∗
    -- (J8b, 2026-11-01) the server's member id is the raft node's (`isServerBuilt`'s)
    "#Hmid" ∷ srvMemberIDAddr s ↦□ γn.id ∗
    -- (J8b, 2026-11-01) the meta reads of the backends a snapshot opens (`bootOk`'s `#HmetaSnap`)
    "#HmetaSnap" ∷ srvMetaSnap γr.raft.raft.cl γ ∗
    "#Hrn" ∷ isRaftNode Er γn (srvRAddr s) ∗
    -- (R2d'a A9, swap batch 5, 2026-11-07; until then `%HEr` with `γn.a0 = []`, `Hsnap` (`rnSnapOnce`)
    -- and `Hstart` (`applyStartC`), a first start's, which give it: `srvRunRestartR_first`) a start
    -- or a restart (S4: at any WAL snapshot index, Go's start log `P`): the backend's ghost log
    -- `A₀ = γn.a0`, the storage's snapshot's conf state at it, the apply thread's ghost rows at it
    "HRr" ∷ srvRunRestartR C s γ ci b E ρ γr k0 Er γn ai₀ at₀ c₀ x₀ ρ.wait ∗
    -- (2026-10-30, the repair) the apply side's half of the node's running token
    "Hrunh" ∷ (letI := srvStor (GF := GF) γn.node; nodeRunning γn.nl γn.node.cl srvClusterN (1 : Qp).half) ∗
    -- (2026-10-31) the WAL's open token: the apply side's half (its disk snapshot's `SaveSnap`, which
    -- `run` gives the raft loop with `raftNode.stop`) and the loop's (`raftNode.start`'s); the disk
    -- cooperating (`storage.diskOk`, `NewServer`'s premise)
    -- (G2 keep mode, 2026-12-02) the loop's share `LW`: `rnWalTokL` (default), or in keep mode
    -- `rnWalTokLK` (`run.spec`'s `rnWalTokLM K`), the stop's claim then coming with the stop request
    "Hwth" ∷ rnWalTokA γn (srvRAddr s) (1 : Qp).half ∗ "Hwtl" ∷ LW ∗
    "%Hdisk" ∷ ⌜storage.diskOk⌝ ∗
    -- (2026-11-02, the lease-grant plan's D2) in a cluster that grants leases, the open
    -- cases (`srvGrantOpen`, `NewServer`'s precondition); (2026-11-04, the lease-expiry plan's
    -- Part C) as the lease subsystem's sealed premise at some mode (`lease.runCfg`)
    "%Hslg" ∷ ⌜∃ m : lease.Mode, lease.runCfg (GF := GF) γr.kv.lm m⌝ ∗
    -- (2026-10-31, #11) the KV the snapshot commits (`start`'s `srvReadBuilt`)
    "#Hkvf" ∷ (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E.γ ∗ ⌜kv = E.kv⌝) ∗
    "#Hrf" ∷ srvRunFieldsAt s γr γg γcx v SP ∗
    -- (revoke-open, 2026-11-06) the revocation's bundle (`run`'s expiry arm, revocable mode)
    "#Hrvk" ∷ srvRevokeCtx s E ρ γr γg ∗
    -- (restart S4, 2026-11-12: the loop's and the apply side's tokens moved into `HRr`, at `P`)
    "Hsend" ∷ Er.S ∗ "Hrdone" ∷ rnWorkerStartTok Er.keep γn (srvRAddr s) ∗
    "Hcomm" ∷ (∃ c : w64, srvCommittedOwn γr c) ∗
    "Hdc" ∷ ownBroadcastChan v.done γd DQ .Pending ∗
    "Hclose" ∷ token γg.close ∗
    "Hlr" ∷ srvLgReader s ∗
    -- (2026-10-19, D21 M3) with its counter, the apply thread's tokens taken through `ai₀`
    -- (H2, 2026-11-05) and its register at `GoAttach`'s receipts' name (`start` set it)
    "#HWB" ∷ (∃ γp : WTNames, srvWTPool E γp ∗ srvWTAt γp.cnt ai₀ ∗
      dghostVar γp.reg DFrac.discard (some γg.run)) ∗
    -- (2026-10-26, D22 J1a) what the snapshot path takes of the construction (`SnapRO.lean`): its
    -- persistent bundle; (D22 J1b, 2026-10-31) the counter's authority and the stocks in `applyStart`
    "#Hsnapb" ∷ (∃ γt : GName, srvSnapRO s ci E γr γt) ∗
    -- (J8a-3, 2026-11-01) the two configuration fields `start` writes, read-only from then on:
    -- with `srvSnapRO`'s rebuild, the whole configuration read-only (`specSnapM`'s `srvCfgAddr s ↦□`)
    "#Hsncfg" ∷ (∃ sc scu : w64, srvCfgFieldAddr s go!"SnapshotCount" ↦□ sc ∗
      srvCfgFieldAddr s go!"SnapshotCatchUpEntries" ↦□ scu) ∗
    -- (R2c-4) the stop's slot (`srvStop.slot`), from `start`'s construction premise, for the
    -- deferred shutdown
    "Hskeep" ∷ srvStop.slot s E γn Er)

end defs

section bridges
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-! ### Bridges to today's rows (stage 3 deletes today's rows, then these) -/

theorem kvRunM_nil_on (γr : ReadNames) (ai₀ c₀ : w64) (x : apply.ApplyKV) :
    kvRunOn (GF := GF) γr ai₀ c₀ [] x ⊣⊢ kvRunM γr ai₀ c₀ [] x srvAuthSt0 := by
  constructor
  · exact kvRunOn_nil_at γr ai₀ c₀ x
  · unfold kvRunM kvRunOn kvRunAtOn
    iintro ⟨H, %h⟩
    isplitl
    · iexists srvAuthSt0; iexact H
    · ipureintro; exact h

theorem srvApplyKVM_C (C : AuthC) (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV)
    (st : auth.AuthState) (B : IProp GF := srvBeOwn s E lw) (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    srvApplyKVM (GF := GF) s E γw γA lw x st B Ch ⊣⊢ srvApplyKVC C s E γw γA lw x st B Ch := by
  refine (srvApplyKVM_open s E γw x st B Ch).trans ?_
  unfold srvApplyKVC
  exact exists_congr fun ua => sep_congr .rfl <| sep_congr .rfl <| sep_congr .rfl <| sep_congr .rfl <|
    sep_congr .rfl <| sep_congr (acRes_any (Ch := Ch) C s E ua st).symm .rfl

theorem srvKVInvsM_C (C : AuthC) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvKVInvsU (GF := GF) s E γr ⊣⊢ srvKVInvsC C s E γr := by
  dsimp only [srvKVInvsU, srvKVInvsC, srvKVInvs, kvNameTiesM, acModesOk, kvNxM]
  constructor
  · iintro ⟨⟨#H1, #H2, #H3, #Htie, #Hs, %Hc, %HNx, %Hm, #Hw, %Hg⟩, #Hu, #Hj⟩
    iframe H1 H2 H3 Hs
    isplitr
    · ipureintro; exact Hc
    isplitr
    · ipureintro; exact HNx
    isplitr
    · ipureintro; trivial
    isplitr
    · ipureintro; cases C <;> trivial
    isplitr
    · ipureintro; exact Hm
    isplitl []
    · iapply (acInv_eq C s E γr).2
      iframe Htie Hu
    iframe Hw Hj; ipureintro; exact Hg
  · iintro ⟨#H1, #H2, #H3, #Hs, %Hc, %HNx, -, -, %Hlp, #Hi, #Hw, %Hg, #Hj⟩
    ihave ⟨#Htie, #Hu⟩ := (acInv_eq C s E γr).1 $$ Hi
    iframe H1 H2 H3 Hs Htie Hu Hj
    isplitr
    · ipureintro; exact Hc
    isplitr
    · ipureintro; exact HNx
    isplitl []
    · ipureintro; exact Hlp
    iframe Hw; ipureintro; exact Hg

theorem srvAtomicsM_C (C : AuthC) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvAtomicsM (GF := GF) s E γr ⊣⊢ srvAtomicsC C s E γr := by
  unfold srvAtomicsM srvAtomicsC
  constructor
  · iintro ⟨#Ha, #Ht, #Hk⟩
    iframe Ha Ht
    iapply (srvKVInvsM_C C s E γr).1 $$ Hk
  · iintro ⟨#Ha, #Ht, #Hk⟩
    iframe Ha Ht
    iapply (srvKVInvsM_C C s E γr).2 $$ Hk

theorem isServerM_C (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] :
    isServerM (GF := GF) s γ ci TM E ρ γr (Lk := Lk) (PrW := PrW) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ⊣⊢
      isServerC C s γ ci TM E ρ γr Lk PrW CIP HkS TMs TMh := by
  unfold isServerM isServerC
  constructor
  · iintro ⟨%Hr, #Hci, #Hlp, #Hf, #Ha, #Hg, #Hn, %Hb, %Hon, #Hsite⟩
    iframe Hci Hlp Hf Hg Hn Hsite
    isplitr
    · ipureintro; exact Hr
    isplitr
    · iapply (srvAtomicsM_C C s E γr).1 $$ Ha
    ipureintro; exact ⟨Hb, Hon⟩
  · iintro ⟨%Hr, #Hci, #Hlp, #Hf, #Ha, #Hg, #Hn, %Hb, %Hon, #Hsite⟩
    iframe Hci Hlp Hf Hg Hn Hsite
    isplitr
    · ipureintro; exact Hr
    isplitr
    · iapply (srvAtomicsM_C C s E γr).2 $$ Ha
    ipureintro; exact ⟨Hb, Hon⟩

/-- `applyBuiltOn` is the on component's (`kvRunOn []` at `srvAuthSt0`). -/
theorem applyBuiltOn_C (γa : auth.AuthNames) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (b : GoInterface) (E : apply.AEnv GF) (γr : ReadNames) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV)
    (hC : E.authMode = (AuthC.on γa).mode) :
    applyBuiltOn (GF := GF) s γ ci b E γr ai₀ c₀ x₀ lw ⊣⊢
      applyBuiltC (.on γa) s γ ci b E γr ai₀ c₀ x₀ lw := by
  have hT : ∀ k, srvTokRights γr.raft E k = acTok (GF := GF) γr.raft (.on γa) k :=
    fun k => srvTokRights_eq γr.raft (.on γa) E k hC
  unfold applyBuiltOn applyBuiltC
  simp only [← hT, ← kvAuthM_eq]
  dsimp only [AuthC.isOn, kvAuthM]
  constructor
  · iintro ⟨%st₀, %a, %t, %f, Hth, %Hok, Hbe, %Hbt, Hca, Hrt, Hlg, Hbm, Hrdk, Hbo, ⟨%ua, Hua, Hub, Hfor, Hakv⟩, Hra,
      Har, Hrdat, Hao, Hal, Hkr, Hrest, Hap, Hfs, Htok⟩
    iexists st₀, a, t, f
    iframe Hth Hbe Hca Hrt Hlg Hbm Hrdk Hbo Hra Hrdat Hao Hal Hrest Hap Hfs Htok
    isplitr
    · ipureintro; exact Hok
    isplitr
    · ipureintro; exact Hbt
    isplitl [Hua Hub Har Hfor Hakv]
    · iexists ua; iframe Hua Hub Har Hfor Hakv
    iapply (kvRunM_nil_on γr ai₀ c₀ x₀).1 $$ Hkr
  · iintro ⟨%st₀, %a, %t, %f, Hth, %Hok, Hbe, %Hbt, Hca, Hrt, Hlg, Hbm, Hrdk, Hbo, ⟨%ua, Hua, ⟨Hub, Har⟩, Hfor, Hakv⟩,
      Hra, Hrdat, Hao, Hal, Hkr, Hrest, Hap, Hfs, Htok⟩
    iexists st₀, a, t, f
    iframe Hth Hbe Hca Hrt Hlg Hbm Hrdk Hbo Hra Har Hrdat Hao Hal Hrest Hap Hfs Htok
    isplitr
    · ipureintro; exact Hok
    isplitr
    · ipureintro; exact Hbt
    isplitl [Hua Hub Hfor Hakv]
    · iexists ua; iframe Hua Hub Hfor Hakv
    iapply (kvRunM_nil_on γr ai₀ c₀ x₀).2 $$ Hkr

/-- **A first start's `Hsnap` gives the restart form at `A₀ = []`**. -/
theorem rnSnapOnceR_first (rg : GName) (cl : Cluster) (nk : GName) (ms : Loc) (γs : MemStorNames)
    (i t : w64) (γ : ServerRaftNames) (k0 : Nat) (applied : GName) (n : NodeH) (boot : Nat) :
    rnSnapOnce (GF := GF) rg cl nk ms γs i t applied n boot ⊢ rnSnapOnceR rg cl nk ms γs i t γ k0 [] applied n boot := by
  iintro H
  iunfold rnSnapOnceR
  iintro %Φ HΦ
  iunfold rnSnapOnce at H
  iapply H
  inext
  iintro %sn %pm %cs %sv %h Hsn Hpm Hcs  #Hok Hnone Hinv Hcursor
  ihave #Hca : epCsAt γ k0 [] cs $$ []
  · iunfold epCsAt; ileft; ipureintro; rfl
  ihave Hlb : iprop(|==> memSnapLb γs 0) $$ [Hnone]
  · iapply (memSnapNone_open_empty (GF := GF) γs) $$ Hnone
  iapply HΦ $$ %sn %pm %cs %sv %h Hsn Hpm Hcs Hok Hca Hlb Hinv Hcursor

/-- **A first start's `applyBuiltC` is the restart form at `A₀ = []`** (Go's index `ai₀`; restart S4). -/
theorem applyBuiltR_first (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (γr : ReadNames) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (hc : c₀ = ai₀) :
    applyBuiltC (GF := GF) C s γ ci b E γr ai₀ c₀ x₀ lw ⊢
      applyBuiltR C s γ ci b E γr (γr.raft.raft.boot.length) ai₀ c₀ x₀ [] ai₀ (W64 0) lw := by
  iintro H
  iunfold applyBuiltC at H
  icases H with ⟨%st₀, %a, %t, %f, Hth, %Hok, Hbe, %Hbt, Hca, Hrt, Hlg, Hbm, Hrdk, Hbo, Hua, Hra, Hrd, Hao,
    Hal, Hkr, Hrest, Hap, Hfs, Htok⟩
  iunfold applyBuiltR
  iexists st₀, a, t, f, ai₀, srvAuthSt0
  iframe Hth Hbe Hca Hrt Hlg Hbm Hrdk Hbo Hua Hra Hrd Hao Hal Hkr Hrest Hap Hfs Htok
  isplitr
  · ipureintro
    exact ⟨loopOk_of_L Hok.1, by rw [← hc]; exact Hok.2, by simp⟩
  isplitr
  · ipureintro; exact Hbt
  iapply (ciLoadSup_of_loaded _ _ _ Hok.1.2.2)

/-- **A first start's construction conjuncts give the built restart form** at `P = []` (restart S4):
`Hsnap` (`rnSnapOnce` at `ai₀ = 0`), the tokens at `[]` and `applyBuiltC`, with `γn.a0 = []`. -/
theorem srvBuiltRestartR_first (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (b : GoInterface)
    (E : apply.AEnv GF) (γr : ReadNames) (γn : RNNames GF) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV)
    (ha0 : γn.a0 = []) (hai : ai₀ = W64 0) (hc : c₀ = ai₀) (ht0 : γn.t0 = W64 0) :
    (∃ ms : Loc, rnRaftStorageAddr (srvRAddr s) ↦□ ms ∗
        rnSnapOnce (GF := GF) γn.node.reg γn.node.cl γn.key ms γn.γs ai₀ at₀ γr.cursor γn.nl γn.snap0) ∗
      rnLoopTok γn [] ∗ rnApplyTok γn [] ∗ applyBuiltC C s γ ci b E γr ai₀ c₀ x₀ lw ∗
      srvSnapBoot s ci E γr γ ⊢
    srvBuiltRestartR C s γ ci b E γr (γr.raft.raft.boot.length) γn ai₀ at₀ c₀ x₀ lw := by
  iintro ⟨⟨%ms, #Hms, Hsnap⟩, Hloop, Happly, Happ, Hsnapb⟩
  iunfold srvBuiltRestartR
  iexists []
  rw [ha0, ht0]
  rw [show W64 (([] : List EntryModel).length) = ai₀ by rw [hai]; rfl]
  iframe Hloop Happly
  isplitr
  · ipureintro; exact ⟨List.nil_prefix, Or.inl rfl⟩
  isplitl [Hsnap]
  · iexists ms; iframe Hms
    iapply rnSnapOnceR_first $$ Hsnap
  isplitl [Happ]
  · iapply applyBuiltR_first C s γ ci b E γr ai₀ c₀ x₀ hc $$ Happ
  icases srvSnapOwn_of_boot s ci E γr γ (ai₀ + ai₀) $$ Hsnapb
    with ⟨Hso, -⟩
  iexact Hso

/-- **`start`'s construction premise is the component's** (`isServerBuilt` off,
`isServerBuiltOn` on; restart S4, 2026-11-12: one way, a first start's construction gives the restart
form at `P = []`, `srvBuiltRestartR_first`; until then `⊣⊢`). -/
theorem isServerBuiltM_C (γa : auth.AuthNames) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s))
    (hC : E.authMode = (AuthC.on γa).mode) :
    isServerBuiltM (GF := GF) s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW ∗
        srvStop.slot s E γn Er ⊢
      isServerBuiltC (.on γa) s γ ci TM E ρ γr (γr.raft.raft.boot.length) Er γn b ai₀ at₀ c₀ x₀ N LW := by
  have hK := srvKVInvsM_C (GF := GF) (.on γa) s E γr
  have hA := applyBuiltOn_C (GF := GF) (lw := ρ.lw) γa s γ ci b E γr ai₀ c₀ x₀ hC
  try dsimp only [AuthC.isOn] at hK
  unfold isServerBuiltM isServerBuiltOn isServerBuiltC srvBuiltRC
  try simp only [AuthC.isOn]
  iintro ⟨⟨#Hci, #Hlp, #Hfb, #Hreqb, #Hrdb, #Hrunb, Hcrun, #Hsab, #Hai, #Hkvi, #Hti, #Hci', #Hrn, %HEr, Hrunh, Hwth, Hwtl, #Hdisk, #Hslg, #Hρrd, #Hmid, #Hmidc, #HmetaSnap, Hsnap, Hloop, Hsend, Happly, Hrdone, #HNR, #Hcv, #Hcci, #Hwci, #Hbound, #Hrvkb, Hw, Haw, Htpp, Hdone, Hstop, Hstopping, Hctx, Hcancel, Hread, Hlc, Hsc, Hscu, Hwg, HwgMu, Hcomm, Hnot, Happ, Hlr, Hlrl, Hfcr, HWB, Hwtok, Hsnapb⟩, Hsk⟩
  obtain ⟨h1, h2, h3, h4⟩ := HEr
  ihave Happ := hA.1 $$ Happ
  ihave HBr := srvBuiltRestartR_first (.on γa) s γ ci b E γr γn ai₀ at₀ c₀ x₀ h4.1 h3.2.2
    (by have := h3.1; have := h3.2.2; subst ai₀; word) h4.2 $$ [Hsnap Hloop Happly Happ Hsnapb]
  · iframe Hsnap Hloop Happly Happ Hsnapb
  iframe Hsk
  iframe Hci Hlp Hfb Hreqb Hrdb Hrunb Hcrun Hsab Hai Hti Hci' Hrn Hrunh Hwth Hwtl Hdisk Hslg Hρrd Hmid Hmidc HmetaSnap HBr Hsend Hrdone HNR Hcv Hcci Hwci Hbound Hrvkb Hw Haw Htpp Hdone Hstop Hstopping Hctx Hcancel Hread Hlc Hsc Hscu Hwg HwgMu Hcomm Hnot Hlr Hlrl Hfcr HWB Hwtok
  isplitr
  · iapply hK.1 $$ Hkvi
  ipureintro; exact ⟨h1, h2, h3⟩

/-- `isServerBuilt_mid`'s, over the component: the member id field, a voter. -/
theorem isServerBuiltC_mid (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) {k0 : Nat} (Er : RNEnv GF)
    (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    isServerBuiltC (GF := GF) C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW ⊢
      isServerBuiltC C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW ∗
        srvMemberIDAddr s ↦□ γn.id ∗ ⌜γn.id ∈ ρ.raft.raft.cfg⌝ := by
  iintro H
  iunfold isServerBuiltC at H
  icases H with ⟨H, Hskeep⟩
  iunfold srvBuiltRC at H
  iNamed H
  have hm : γn.id ∈ ρ.raft.raft.cfg := by rw [ReqNames.raft, Hρrd]; exact Hmidc
  iframe Hmid
  isplitl
  · iunfold isServerBuiltC
    iframe Hskeep
    iunfold srvBuiltRC
    iframe % # ∗
  ipureintro; exact hm

/-- (lease timing S5 stage B, 2026-12-07) The server's `lead` field's invariant (`srvFieldsBuilt`'s), from the
construction premise: what `Start`'s `leasePrimaryLoop` reads. -/
theorem isServerBuiltC_lead (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) {k0 : Nat} (Er : RNEnv GF)
    (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    isServerBuiltC (GF := GF) C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW ⊢
      isServerBuiltC C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW ∗ srvLeadInv s := by
  iintro H
  iunfold isServerBuiltC at H
  icases H with ⟨H, Hskeep⟩
  iunfold srvBuiltRC at H
  iNamed H
  ihave #Hfb' := Hfb
  icases Hfb' with ⟨%v, Hfb'⟩
  iunfold srvFieldsBuilt at Hfb'
  icases Hfb' with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hli, -⟩
  ihave #Hli := leadCell_read s _ _ $$ Hli
  iframe Hli
  iunfold isServerBuiltC
  iframe Hskeep
  iunfold srvBuiltRC
  iframe % # ∗

/-- (#85 h36, 2026-12-05) The server's `ClusterVersion()` contract with its cluster's `Version()`'s
(`clusterVersionOk`, persistent), from the construction premise: what the started member keeps
(`etcdstart.memberUpL`) for the peer `/version` route. -/
theorem isServerBuiltC_cv (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) {k0 : Nat} (Er : RNEnv GF)
    (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    isServerBuiltC (GF := GF) C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW ⊢
      isServerBuiltC C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW ∗ clusterVersionOk s := by
  iintro H
  iunfold isServerBuiltC at H
  icases H with ⟨H, Hskeep⟩
  iunfold srvBuiltRC at H
  iNamed H
  iframe Hcv
  iunfold isServerBuiltC
  iframe Hskeep
  iunfold srvBuiltRC
  iframe % # ∗

/-- (prove-ps2-srv, 2026-11-22) The raft wrapper's contract (persistent), from the construction
premise (`adjustTicks`'s `advanceTicks`). -/
theorem isServerBuiltC_rn (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) {k0 : Nat} (Er : RNEnv GF)
    (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s)) :
    isServerBuiltC (GF := GF) C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW ⊢
      isServerBuiltC C s γ ci TM E ρ γr k0 Er γn b ai₀ at₀ c₀ x₀ N LW ∗
        isRaftNode Er γn (srvRAddr s) := by
  iintro H
  iunfold isServerBuiltC at H
  icases H with ⟨H, Hskeep⟩
  iunfold srvBuiltRC at H
  iNamed H
  iframe Hrn
  iunfold isServerBuiltC
  iframe Hskeep
  iunfold srvBuiltRC
  iframe % # ∗

/-- **`start`'s construction premise from `NewServer`'s built part**, the component's
(`isServerBuilt_of_gapM` and the bridge). -/
theorem isServerBuiltC_of_gap (γa : auth.AuthNames) (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF)
    (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s))
    (hC : E.authMode = (AuthC.on γa).mode) :
    srvBuiltG s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N LW ∗ srvBuildGap s γn γr.cursor ai₀ at₀ ∗
        srvStop.slot s E γn Er ⊢
      isServerBuiltC (.on γa) s γ ci TM E ρ γr (γr.raft.raft.boot.length) Er γn b ai₀ at₀ c₀ x₀ N LW := by
  iintro ⟨Hb, Hg, Hsk⟩
  iapply (isServerBuiltM_C γa s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW hC)
  iframe Hsk
  iapply isServerBuilt_of_gapM s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW
  iframe Hb Hg

/-! ### The views `start` makes (the auth component's 2c) -/

/-- **The read view's request-side bound** at the store field's value `au`, from the read side. -/
theorem readBound_of_read (C : AuthC) (s : Loc) (E : apply.AEnv GF) (au : GoInterface)
    (hC : E.authMode = C.mode) :
    acRead (GF := GF) C s E ∗ srvAuthStoreAddr s ↦□ au ∗ auth.tpReady E.authMode ⊢
      □ (⌜E.authMode.isOn = true⌝ → isReqAuthBound au E.RD E.authMode) := by
  cases C with
  | off =>
    iintro -
    iintro !> %h
    simp [hC, AuthC.mode, auth.AuthMode.isOn] at h
  | on γa =>
    iintro ⟨#H, #Ha, #Hrdy⟩
    ihave #Hb := acRead_bound (GF := GF) (.on γa) γa rfl s E $$ [H Hrdy]
    · iframe H Hrdy
    iunfold srvAuthBound at Hb
    icases Hb with ⟨%st, #Hst, #HB⟩
    ihave #Hst' : srvAuthStoreAddr s ↦□ st $$ []
    · iexact Hst
    icombine Ha Hst' gives %Heq
    iintro !> %_
    rw [Heq]
    iexact HB

/-- **The read loop's composition** at the mode's model state, from the KV invariants. -/
theorem readCompose_C (C : AuthC) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvKVInvsC (GF := GF) C s E γr ⊢ readCompose γr (kvStM γr.kv.au γr.kv) := by
  iintro #H
  ihave #H' := (srvKVInvsM_C (GF := GF) C s E γr).2 $$ H
  cases hau : γr.kv.au with
  | true => iapply readCompose_on s E γr $$ H'
  | false =>
    rw [kvStM_false]
    ihave #Hkvi := srvKVInvsM_true s E γr $$ H'
    iunfold srvKVInvs at Hkvi
    icases Hkvi with ⟨#HkvI, -⟩
    iunfold readCompose
    iintro !> %gs #Hgs
    iapply kv_read_compose_off γr.raft γr.kv hau gs $$ HkvI Hgs

/-! ### What `applyAll`'s merged-snapshot window takes of the rows (the auth component's 2c) -/

/-- **The applier row lends its core and the component's part** (`srvApplyKV_core` off,
`srvApplyKVOn_coreA` on). -/
theorem srvApplyKVC_coreA (C : AuthC) (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV)
    (st : auth.AuthState) (B : IProp GF := srvBeOwn s E lw) (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    srvApplyKVC (GF := GF) C s E γw γA lw x st B Ch ⊢
      ∃ ua, srvApplyKVCore s E γw γA lw x ua B Ch ∗ acRes C s E Ch ua st ∗
        (srvApplyKVCore s E γw γA lw x ua B Ch -∗ acRes C s E Ch ua st -∗
          srvApplyKVC C s E γw γA lw x st B Ch) := by
  iintro H
  iunfold srvApplyKVC at H
  icases H with ⟨%ua, Hua, #Hap, Hkv, Hbo, Hra, Har, Hw, Hrd⟩
  iexists ua
  isplitl [Hua Hkv Hbo Hra Hw]
  · iunfold srvApplyKVCore
    isplitl [Hua]
    · iexact Hua
    isplitr
    · iexact Hap
    isplitl [Hkv]
    · iexact Hkv
    isplitl [Hbo]
    · iexact Hbo
    isplitl [Hra]
    · iexact Hra
    iexact Hw
  isplitl [Har]
  · iexact Har
  iintro Hc Har
  iunfold srvApplyKVCore at Hc
  icases Hc with ⟨Hua, -, Hkv, Hbo, Hra, Hw⟩
  iunfold srvApplyKVC
  iexists ua
  isplitl [Hua]
  · iexact Hua
  isplitr
  · iexact Hap
  isplitl [Hkv]
  · iexact Hkv
  isplitl [Hbo]
  · iexact Hbo
  isplitl [Hra]
  · iexact Hra
  isplitl [Har]
  · iexact Har
  isplitl [Hw]
  · iexact Hw
  iexact Hrd

/-- **The merged image's certificate** (`merged_image` off, `merged_imageOn` on): the window's
image (`mergedImgM`, R4, 2026-11-07: until then the observation `mergedObsM` and the KV log's
receipt), with the component's buckets at its image (`acImg`, `acBkts`). (N3 m3a-ii, 2026-12-06: the
apply thread's compaction revision the model's, `kvAppliedM`'s, in both modes; until then, with auth on,
a premise `x.crev = -1`.) -/
theorem merged_imageC (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (ai : w64) (A : List EntryModel)
    (x : apply.ApplyKV) (sa : auth.AuthState) (D : backend.Data) (hC : E.authMode = C.mode)
    (hlen : uint.Z ai = A.length) (h0 : γr.kv.c0 = W64 0 ∧ γr.kv.log0 = [[], []])
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] :
    mergedImgM E.authMode E.lg γr ai A x.log x.crev D ∗
      ⌜∃ r, acImg C sa r ∧ ∀ n, acBkts C n → D.lookup n = r.lookup n⌝ ∗
      isServerM s γ ci TM E ρ γr (Lk := Lk) (PrW := PrW) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ∗
      kvAppliedM γr.raft γr.kv A x sa ⊢
      |={⊤}=> kvAppliedM γr.raft γr.kv A x sa ∗
        □ (srvNet (GF := GF) γr.raft.raft).img ai D := by
  cases C with
  | off =>
    iintro ⟨-, -, #Hsrv, -⟩
    iapply (isServerM_off s γ ci TM E ρ γr _ (by simp [hC, AuthC.mode, auth.AuthMode.isOn]) Lk PrW CIP HkS TMs TMh) $$ Hsrv
  | on γa =>
    rw [kvAppliedM_true]
    iintro ⟨#Hmi, %hobs, #Hsrv, Hka⟩
    iapply (merged_imageOn s γ ci TM E ρ γr γa ai A x sa D (by simpa [AuthC.mode] using hC) hlen h0 Lk PrW CIP HkS TMs TMh)
    iframe Hmi Hsrv Hka
    ipureintro
    obtain ⟨r, hQ, hr⟩ := hobs
    exact authBucketsAt_congr sa D r hr hQ

/-- `kvRunM`'s parts: the KV's ghost state at the mode's and the start's indices. -/
theorem kvRunM_split (γr : ReadNames) (ai₀ c₀ : w64) (A : List EntryModel)
    (x : apply.ApplyKV) (st : auth.AuthState) :
    kvRunM (GF := GF) γr ai₀ c₀ A x st =
      iprop(kvAppliedM γr.raft γr.kv A x st ∗ ⌜γr.kv.c0 = c₀ ∧ γr.raft.ai0 = ai₀⌝) := by
  rfl


theorem kvRunM_true (γr : ReadNames) (ai₀ c₀ : w64) (A : List EntryModel) (x : apply.ApplyKV)
    (st : auth.AuthState) : kvRunM (GF := GF) γr ai₀ c₀ A x st = kvRunAtOn γr ai₀ c₀ A x st :=
  rfl

/-- **The server's view's names** (`isServer_lg`'s): the request names' reads the view's, and off
the KV names' lease mode the environment's. -/
theorem isServerC_lm (K : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] :
    isServerC (GF := GF) K s γ ci TM E ρ γr Lk PrW CIP HkS TMs TMh ⊢ ⌜ρ.rd = γr ∧ γr.kv.lm = E.lm⌝ := by
  refine (isServerM_C (GF := GF) K s γ ci TM E ρ γr Lk PrW CIP HkS TMs TMh).2.trans ?_
  -- (auth-lease S3a) `srvKVInvs`'s lease-mode row (no-mode N3 m5a: in either component)
  iintro H
  iunfold isServerM at H
  icases H with ⟨%h, -, -, -, #Hat, -⟩
  iunfold srvAtomicsM at Hat
  icases Hat with ⟨-, -, #HkM⟩
  ihave #Hkvi := srvKVInvsM_true s E γr $$ HkM
  iunfold srvKVInvs at Hkvi
  icases Hkvi with ⟨-, -, -, -, -, -, -, %Hrows, -⟩
  ipureintro; exact ⟨h, Hrows.1⟩

theorem isServerC_lg (K : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) :
    isServerC (GF := GF) K s γ ci TM E ρ γr ⊢ ⌜ρ.rd = γr ∧ (K.isOn = false → γr.kv.lg = E.lg)⌝ := by
  refine (isServerC_lm K s γ ci TM E ρ γr).trans ?_
  iintro %h
  ipureintro
  exact ⟨h.1, fun _ => by simp only [KVNames.lg, apply.AEnv.lg, h.2]⟩

/-- (auth-lease S4, 2026-11-16) **In the cluster's no-snapshot mode the raft node's restart log is
empty** (`rnRestartOk_mode`). -/
theorem isRaftNode_mode (E : RNEnv GF) (γn : RNNames GF) (r : Loc) :
    isRaftNode E γn r ⊢ ⌜clusterNoSnap γn.node.cl → γn.a0 = []⌝ := by
  iintro #Hrn
  iunfold isRaftNode at Hrn
  iNamed Hrn
  iapply rnRestartOk_mode γn $$ Hrok

/-- **Rows 6 and 7 from row 8** (restart S4, Q38 (a)): the raft node's restart log `γn.a0`
(`rnRestartOk`'s `srvRLogLb`, or empty) has normal or v1 conf entries (`srvIdxOkW`) and room past it
(`isCommittedLogLb_length`, with `readyFits` from `rnEnvOk`'s `srvClusterOk`). -/
theorem srvRunRows_of_rn (E : RNEnv GF) (γn : RNNames GF) (r : Loc) :
    isRaftNode E γn r ⊢
      ⌜(∀ m ∈ γn.a0, m.typ = W32 0 ∨ m.typ = W32 1) ∧
        uint.Z (W64 0) + γn.a0.length + 1 < 2 ^ 64⌝ := by
  iintro #Hrn
  iunfold isRaftNode at Hrn
  iNamed Hrn
  iunfold rnRestartOk at Hrok
  icases Hrok with (%h0 | ⟨%hr, #Hlb, -⟩)
  · ipureintro
    rw [h0.1]
    simp
    word
  · iunfold rnEnvOk at Henv
    icases Henv with ⟨-, %Hn, -, #Hinv, -⟩
    iunfold srvRaftLogInv at Hinv
    icases Hinv with ⟨-, #Hcl, -⟩
    iunfold srvClusterOk at Hcl
    icases Hcl with ⟨-, -, -, #Hrf, -⟩
    ihave #Hrf' : (letI := srvStor (GF := GF) γn.node; readyFits γn.node.cl srvClusterN) $$ []
    · rw [← Hn.1]; iexact Hrf
    iunfold srvRLogLb at Hlb
    icases Hlb with ⟨#Hc, %Hidx⟩
    icases (letI := srvStor (GF := GF) γn.node; isCommittedLogLb_length γn.node.cl srvClusterN _) $$ [Hrf' Hc] with %Hlen
    · iframe Hrf' Hc
    ipureintro
    rw [srvLE_length] at Hlen
    simp only [hr.1, List.length_nil, Nat.zero_add] at Hlen
    refine ⟨fun m hm => ?_, (by have h0 : uint.Z (W64 0) = 0 := (by word); omega)⟩
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hm
    rcases (Hidx n m hn).2 with h | ⟨h, -⟩
    · exact .inl h
    · exact .inr h

end bridges

end EtcdGrove
end Perennial
