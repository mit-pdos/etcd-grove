/- Lean-first (no Rocq counterpart).

**`NewServer` at a crash-aware restart: the seams** (theorem A M2, restart walk G3 piece 5, zeldovich-proving-3,
2026-12-11; branch `restartwalk/2026-12-11`). The vocabulary `NewServer.wp_proofRCore` (`NewServerRestartCore.lean`)
is stated in: the plain restart proof `NewServer.wp_proofRG` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/NewServerR.lean`)
with what a crash-aware restart changes taken as hypotheses over an abstract seam record, after the port of d4-hsc
P-NSR's `NewServer.wp_proofRLent` (branch `d4-hsc-nsr/2026-12-11`) with its lend replaced (crash-dev v2, coordinator
2026-12-11: no lend; raft's durability is allocated at `RestartNode` from the WAL keep's open, pre-raft arm):

* `RestartSeam`: the abstract parameters (what the walk's code holds before `bootstrap`, `bootstrap`'s extra post, what
  raft's restart takes and gives, the crash-aware start mode's rows, what is left);
* `bootContractRC`: `bootstrap`'s contract at a crash-aware restart (the record at the backend's crash tag `some i0` and
  the open WAL `h`, beside the seam's `Qb`), which the restart walk (pieces 2-4) proves from `RestartHyps`;
* `restartFactsLaw`: what code makes of `bootstrap`'s extra post: the facts of raft's state the plain restart read off
  the stopped image, raft's restart input `Pr`, the snapshot install's ticket, the snapshot directory, the stop's
  directory row and the rest;
* `NodeStartSpecRK`: `newRaftNode` at a restart (`NodeStartSpecR`, `NodeStart.lean`) with raft's state input abstract
  (`Pr`, in place of the vacancy, `raftState` and the WAL's handover) and an extra output `Qo`; raftcrash's
  `codeR_restart.law` instantiates it at the WAL keep's handed-off open WAL and its pre-raft arm.

Defs tier: definitions only. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerLentDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapOwnL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRO
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NodeStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLentMode
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage

@[expose] public section

set_option linter.unusedSectionVars false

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

/-- **What a crash-aware restart's `NewServer` is generic in** (I-R, I-W, I-B, I-S, I-CU). At the member (piece 6):
- `Pb`: what the walk's code holds beyond the rows every restart's contract takes (the code's handles `CodeW`,
  `CodeD`, `CodeR` at an image: I-W, I-B, I-R);
- `Qb γB i0 h σ Hs i A D`: `bootstrap`'s success post beside `bootOkRK … (some i0) (hw := some h) (γo := some γB)` (the opened backend's names), at the restarted
  records `σ`, history `Hs`, backend index `i`, log `A` and data `D` (the handed-off open WAL `WOh`, the open data
  store's rows: I-W, I-B, I-CU); `Eb`: its error post;
- `Pr h σ S`: raft's restart input at the open WAL `h`, its records `σ` and the raft state `S` (the WAL keep's open,
  pre-raft arm: `raftState` with the I-CU tie, the vacancy, the open WAL; I-R, I-W, I-CU), what `NodeStartSpecRK`'s
  allocation of raft's durability consumes;
- `Qo γrn`: what `NodeStartSpecRK` gives beyond the plain restart's (the keep's names tied to the durability's; I-R);
- `RD`, `Tk`, `Mem`, `Rm`: the crash-aware start mode's rows (`SrvLent`, the shared start-mode record of
  `srvBuiltRCL`/`srvStop.keepL`: the stop image's directory row, the snapshot install's ticket, the member's facts
  of the mode, the snapshot directory's removal facts; I-B, I-S); `Tk γB i J a` is the install ticket as `bootstrap`'s
  facts law hands it, before `NewServer` allocates the server;
- `TkS s c0`: the mode's ticket at the server `s` and raft's restart commit `c0` (ledger 2026-12-12 (a) change 1:
  the start mode indexed by `(s, c0)`, `modeAt`; at the member the data store's `srvLiveTkS s S c0`; I-B, I-S), which
  `NewServer` binds `Tk` to once `s` exists (`bind.law`);
- `Qs i0 h`: what `restartFactsLaw` leaves, in the post;
- `Sd`: (I-S, I-W; member-start lead 22) the seam's WAL durability snapshot hook (`NodeStartSpecRK`'s `sdK`; at the
  member the data store's `bkImage.srvSnapSd γsd γf`), which the node's own snapshots convert to (`rnWalTokA`'s
  `γ.sdo`) and the start mode's local `SaveSnap` evidence is (`modeAt`'s `Own`). -/
structure RestartSeam (GF : BundledGFunctors) where
  Pb : IProp GF
  Qb : backend.BNames → Fs.Ino → WalH GF → StorContents → WalHist → w64 → List EntryModel → backend.Data → IProp GF
  Eb : IProp GF
  Pr : WalH GF → StorContents → RaftState → IProp GF
  Qo : RNNames GF → IProp GF
  RD : IProp GF
  Tk : backend.BNames → Fs.Ino → Fs.Ino → w64 → IProp GF
  TkS : Loc → Nat → backend.BNames → Fs.Ino → Fs.Ino → w64 → IProp GF
  Mem : Loc → ReadNames → w64 → Nat → Prop
  Rm : w64 → IProp GF
  Qs : Fs.Ino → WalH GF → IProp GF
  Sd : w64 → IProp GF
  /-- I-W. The mode's durable WAL commit receipt (`modeAt`'s `Cb`; at the member the generation's WAL bound). -/
  Cb : Nat → IProp GF
  /-- I-W (WAL lead 84). The mode's floor-raise witness (`modeAt`'s `Hn`, `SrvLent.Hn`; at the member `floorNz γf`),
  which a non-empty handed log converts to (`hn.law`). -/
  Hn : IProp GF
  rowOk : Option (w64 → GName → Nat → IProp GF) → ReadNames → Prop := fun _ _ => True
  leaseWal : Bool := false

/-- **The member's restart seams** (I-W, I-B, I-R): one per generation `L` and the stores' names `γw γd γf` that
`codeImg` binds (the WAL keep's, the data store's, its floor), since the start mode's rows are the data store's at its
names (coordinator 2026-12-11). -/
abbrev RestartSeams (GF : BundledGFunctors) : Type _ :=
  GooseLocalGS GF → GName → GName → GName → RestartSeam GF

/-- I-B, I-S. The provider chosen by backend open determines just the file
receipt and its two tickets. All WAL, node and directory parameters stay fixed. -/
def RestartSeam.withTickets (K T : RestartSeam GF) : RestartSeam GF :=
  { K with Qb := T.Qb, Tk := T.Tk, TkS := T.TkS, rowOk := T.rowOk, leaseWal := T.leaseWal }

/-- The crash-aware start mode of a restart's post at the server `s` and raft's restart commit `c0` (`srvBuiltRCL`,
`srvStop.keepL`; I-B, I-S; ledger 2026-12-12 (a) change 1): the seam's rows, the ticket `TkS s c0`, the member's
guarantee only at that server and commit (so that the mode's `memOk` can equate its ticket with the store's at them),
and the local `SaveSnap` evidence the seam's snapshot hook `K.Sd` (member-start lead 22; I-S, I-W). -/
def RestartSeam.modeAt (K : RestartSeam GF) (s : Loc) (c0 : Nat) : SrvLent GF :=
  ⟨K.RD, K.TkS s c0, fun s' γr nid c0' => s' = s ∧ c0' = c0 ∧ K.Mem s' γr nid c0', K.Rm, K.Sd, K.Cb, K.Hn, K.rowOk, K.leaseWal, none⟩

/-- **The ticket's bind at the server** (I-B, I-S; ledger 2026-12-12 (a) change 1, the coordinator's "law turning the
pre-server ticket into `srvLiveTkS srv S c0`"): once `NewServer` has allocated `s` with its data directory field at
`dd`, the facts law's ticket `Tk γB i J a` is the mode's at `(s, c0)`, at every raft restart commit `c0` (at the member,
`srvLiveTk`'s ceiling `x0 ≤ max c0 a` holds at any `c0` once it holds at `a`). A ghost step. -/
abbrev RestartSeam.bind.law (K : RestartSeam GF) (dd : GoString) : Prop :=
  ∀ (s : Loc) (c0 : Nat) (γB : backend.BNames) (i J : Fs.Ino) (a : w64),
    srvCfgFieldAddr s go!"DataDir" ↦□ dd ∗ K.Tk γB i J a ⊢ |==> K.TkS s c0 γB i J a

/-- **The node's durable WAL commit is the mode's commit receipt** (I-W; ledger "The restart mode's commit receipt is
the generation's WAL bound"): what `restartFactsLaw` leaves (`Qs`) and what raft's restart gives (`Qo`) convert the
restarted node's WAL commit bound `rnCommitLb γrn.walK.γc` to the mode's `Cb` (`rnWalTokA`'s conversion, which the
apply thread's `Release` reads). At the member: the WAL keep's pin `walPinF γf (γw, γb)` and its store binding. -/
abbrev RestartSeam.cb.law (K : RestartSeam GF) : Prop :=
  ∀ (i0 : Fs.Ino) (h : WalH GF) (γrn : RNNames GF),
    K.Qs i0 h ∗ K.Qo γrn ⊢ K.Qs i0 h ∗ K.Qo γrn ∗ □ (∀ j : Nat, rnCommitLb γrn.walK.γc j -∗ K.Cb j)

/-- **The node's non-empty handed log is the mode's floor-raise witness** (I-W; WAL lead 84, ledger "The member's start
modes carry `Hn := floorNz γf`"): what `restartFactsLaw` leaves (`Qs`) and what raft's start gives (`Qo`) convert a
non-empty lower bound of the node's committed log to the seam's `Hn` (`rnWalTokA`'s last conjunct, which the snapshot's
removal supply reads). At the member: a restart's boot arm (constant), a first start's live pin at the node's log. -/
abbrev RestartSeam.hn.law (K : RestartSeam GF) : Prop :=
  ∀ (i0 : Fs.Ino) (h : WalH GF) (γrn : RNNames GF),
    K.Qs i0 h ∗ K.Qo γrn ⊢ K.Qs i0 h ∗ K.Qo γrn ∗ □ (∀ l : List LogEntry, walCommitLb γrn.wal l -∗ ⌜l ≠ []⌝ -∗ K.Hn)

/-- **The WAL view raft's restart is at** (I-R, I-W; `NodeStartSpecR`'s): the durable state `S`, the records' hard
state, no snapshot in progress, the committed log up to the records' base. -/
def restartView (γ : SrvRaft) (S : RaftState) (σ : StorContents) (A : List EntryModel) : WalView :=
  ⟨S, σ.hs, none, srvLE ⟨γ, [], W64 0⟩ (A.take σ.b)⟩

/-- **`bootstrap`'s contract at a crash-aware restart** (I-W, I-B, I-R, I-CU; persistent): with the link and row `Lk`,
`Ir` the caller's (`NewServer` passes `srvLink γ ρ.lw`), the seam's `Pb`, the thread token taken and given back; on
success the restarted image at its witnesses `i A D mb u` (whatever the crash left: ledger 2026-12-11 change 3, no
stopped image), its facts, the membership at `i` with the backend's members row `confRowW`, and the record at the backend's crash tag `some i0` and the open WAL `h`, beside the
seam's `Qb`; on an error the seam's `Eb`. `ρo` are the stopped incarnation's request names (the image's KV names). The
restart walk (pieces 2-4) proves it from `RestartHyps`. (I-R; D67 lead 12) At the boot's meta-read mode `rd` (the
apply names' `γA.rd`): `NewServer.specRCore` takes it at `!au`, the server's (`srvEnvOk`'s tie). -/
def bootContractRC (K : RestartSeam GF) (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ρo : ReqNames) (rd : Bool) :
    IProp GF :=
  letI : MemStorReg GF := ⟨γ.reg⟩
  iprop(□ ∀ (Lk : TLink GF) (Ir : backend.BNames → IProp GF),
      ({{ R ∗ K.Pb ∗ threadTok ∗ zapLoggerOk cfg.Logger' ∗
          (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
          ⌜EtcdVerifyOff (GF := GF)⌝ ∗
          bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗ srvTermPos γ.cl ∗
          Lk.B ∗ □ (∀ γB : backend.BNames, Ir γB) }}
        (App (Val (@! bootstrap)) (Val #cfg))
      {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
          R ∗ threadTok ∗ ((⌜err ≠ GoInterface.nil⌝ ∗ K.Eb) ∨ ⌜err = GoInterface.nil⌝ ∗
            ∃ (γB : backend.BNames) (i0 : Fs.Ino) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (i : w64)
              (A : List EntryModel) (D : backend.Data) (mb : Membership) (u : Bool),
              -- (member-start lead 23a, step D) the boot log within the WAL's commit (not the backend's index `i`:
              -- inside the bootstrap batch `i < bootLen`, F12)
              ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ γ.cl.bootLen ≤ σ.commit ∧
                uint.nat i = A.length ∧ imageRestAt ρo.rd.kv γ.boot i A D ∧
                imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
                (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
                  ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
                -- the image's claim key's number the claim of its log (`dbImage`'s; claim tie step 4, A3)
                (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
                  go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A ∧ mvcc.svKeyOk D) ∧
                -- (member-start lead 23a, step D) the boot members' URLs the directory's (the walk's `Hdir`): inside
                -- the bootstrap batch `Members()` gives only the recovered members' records
                (∀ f ∈ γ.vs, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))⌝ ∗
              srvRLogLb ⟨γ, [], W64 0⟩ A ∗
              mvcc.api.mvccImage D (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u ∗
              (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
              -- (ledger 2026-12-11 change 2) the membership at `i` and the backend's stored members' row (`confRowW`:
              -- `i`'s, one conf change ahead, or inside the boot batch the boot prefix's)
              confAt γ.cl (uint.nat i) mb ∗ confRowW γ.cl i D mb ∗
              bootOkRK cfg γ id N dir σ Hs i A D ∅ b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h)
                (γo := some γB) (rd := rd) ∗
              K.Qb γB i0 h σ Hs i A D) }}))

instance bootContractRC_persistent (K : RestartSeam GF) (R : IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat)
    (dir : w64 → List GoString) (ρo : ReqNames) (rd : Bool) :
    Persistent (bootContractRC (GF := GF) K R cfg U γ id N dir ρo rd) := by
  unfold bootContractRC; infer_instance

/-- **Selected-owner `bootstrap` contract at installed `(Pr, LkP, HkOk, qo)`** (I-W, I-B, I-R, I-L, I-CU):
twin of `bootContractRC` taking a link predicate `□ LkP Lk` in the precondition and producing `bootOkRK`
at `(Pr, Hk, HkOk, qo)` with the apply names tied to the directory receipt. -/
def bootContractRCQ (K : RestartSeam GF) (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ρo : ReqNames) (rd : Bool)
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (LkP : TLink GF → IProp GF)
    (HkOk : ApplyNames → backend.BParams → (backend.Data → IProp GF) → Prop)
    (qo : Option Qp) (tickets : ApplyNames → RestartSeam GF := fun _ => K)
    -- (2026-12-14, #92 7694157961; ledger) the boot row's CI and lock-data predicates at the boot cursor `g` and the
    -- final open's provenance tag, and the binder `Sel` of both (with its evidence) at the applied index and names: by
    -- default the plain restart's (`srvCIP`, `metaTMR`, no binder); the saved-CI restart binds `gBoot` once with its
    -- seal (`fun i _ k => ∃ g tag, bootSeal g i ∗ k g tag`), `ciSaved g` and `rtMeta`
    (CIPs : GName → ApplyNames → w64 → w64 → w64 → IProp GF := fun _ γA => srvCIP γ.cl γA.reg γA.dn)
    (TMs : Option Nat → ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI →
      IProp GF := fun _ π γB P Ir' Q' => metaTMR γ.cl π γB P Ir' Q')
    (Sel : w64 → ApplyNames → (GName → Option Nat → IProp GF) → IProp GF := fun _ _ k => k 0 none) :
    IProp GF :=
  letI : MemStorReg GF := ⟨γ.reg⟩
  iprop(□ ∀ (Lk : TLink GF) (Ir : backend.BNames → IProp GF),
      ({{ R ∗ K.Pb ∗ threadTok ∗ zapLoggerOk cfg.Logger' ∗
          (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
          ⌜EtcdVerifyOff (GF := GF)⌝ ∗
          bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗ srvTermPos γ.cl ∗
          Lk.B ∗ □ LkP Lk ∗ □ (∀ γB : backend.BNames, Ir γB) }}
        (App (Val (@! bootstrap)) (Val #cfg))
      {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
          R ∗ threadTok ∗ ((⌜err ≠ GoInterface.nil⌝ ∗ K.Eb) ∨ ⌜err = GoInterface.nil⌝ ∗
            ∃ (γB : backend.BNames) (i0 : Fs.Ino) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (i : w64)
              (A : List EntryModel) (D : backend.Data) (mb : Membership) (u : Bool)
              (Hk : backend.Data → IProp GF) (γA : ApplyNames),
              ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ γ.cl.bootLen ≤ σ.commit ∧
                uint.nat i = A.length ∧ imageRestAt ρo.rd.kv γ.boot i A D ∧
                imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
                (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
                  ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
                (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
                  go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A ∧ mvcc.svKeyOk D) ∧
                (∀ f ∈ γ.vs, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))⌝ ∗
              srvRLogLb ⟨γ, [], W64 0⟩ A ∗
              mvcc.api.mvccImage D (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u ∗
              (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
              confAt γ.cl (uint.nat i) mb ∗ confRowW γ.cl i D mb ∗
              Sel i γA (fun g tag => iprop(
                bootOkRK cfg γ id N dir σ Hs i A D ∅ b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h)
                  (γo := some γB) (rd := rd) (Pr := Pr) (Hk := Hk)
                  (HkOk := fun δ P h => δ = γA ∧ HkOk δ P h) (qo := qo) (CIP := CIPs g) (TM := TMs tag) ∗
                (tickets γA).Qb γB i0 h σ Hs i A D))) }}))

instance bootContractRCQ_persistent (K : RestartSeam GF) (R : IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat)
    (dir : w64 → List GoString) (ρo : ReqNames) (rd : Bool)
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (LkP : TLink GF → IProp GF)
    (HkOk : ApplyNames → backend.BParams → (backend.Data → IProp GF) → Prop)
    (qo : Option Qp) (tickets : ApplyNames → RestartSeam GF)
    (CIPs : GName → ApplyNames → w64 → w64 → w64 → IProp GF)
    (TMs : Option Nat → ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI →
      IProp GF)
    (Sel : w64 → ApplyNames → (GName → Option Nat → IProp GF) → IProp GF) :
    Persistent (bootContractRCQ (GF := GF) K R cfg U γ id N dir ρo rd Pr LkP HkOk qo tickets CIPs TMs Sel) := by
  unfold bootContractRCQ; infer_instance

/-- **What code makes of `bootstrap`'s extra post at a crash-aware restart** (I-R, I-W, I-CU, I-S, I-B;
`NewServer.specRCore`'s pre row `Hfacts`): at the restarted witnesses, from the seam's `Qb`, code's share of the backend path (`bootOkRK`'s crash-mode `Hpath`, returned) and four
credits, an update to:
- raft's state `S` and the facts the plain restart read off the stopped image: the WAL's slot `wal.stopImage` (the
  records holding `S`, the index within them, their snapshot's certificate), the view's facts and the replay's seed
  facts, `S`'s commit certified at its term (`committedAtTerm`);
- raft's restart input `K.Pr h σ S` (the WAL keep's open, pre-raft arm at the open WAL `h`);
- the snapshot install's ticket at the backend's inode and code's directory, at the applied index `i`;
- the member's snapshot directory at the member's images and the start mode's removal facts `K.Rm`;
- the stop image's directory row `K.RD` and the rest `K.Qs i0 h`. -/
def restartFactsLaw (K : RestartSeam GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft)
    (id : w64) : IProp GF :=
  iprop(∀ (i0 : Fs.Ino) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (i : w64) (A : List EntryModel)
      (D : backend.Data) (γB : backend.BNames) (J : Fs.Ino),
    K.Qb γB i0 h σ Hs i A D -∗
    backend.bPathQ γB.db (config.backendPathOf cfg.DataDir') srvRowShare J -∗ £ 4 ={⊤}=∗
    ∃ S : RaftState,
      wal.stopImage γ.cl S σ i ∗
      ⌜ViewOkB (restartView γ S σ A) σ ∧
        (σ.ents.map EntryModel.ofM).Pairwise
          (fun a b => uint.nat a.term ≤ uint.nat b.term ∧ uint.nat a.index < uint.nat b.index) ∧
        PlogWf S.base S.ents ∧ DurAgrees S (A.map EntryModel.toLE)⌝ ∗
      committedAtTerm γ.cl srvClusterN S.term S.commit ∗
      K.Pr h σ S ∗
      backend.bPathQ γB.db (config.backendPathOf cfg.DataDir') srvRowShare J ∗ K.Tk γB i0 J i ∗
      (∃ γd : GName, ⌜γ.snapLoc id = some γd⌝ ∗
        snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ) K.Rm) ∗
      K.RD ∗ K.Qs i0 h)

/-- **`newRaftNode` at a restart, raft's state input abstract** (I-R, I-W, I-CU; restart walk piece 5, 2026-12-11):
`NodeStartSpecR` (`NodeStart.lean`) with its rows of raft's state (the vacancy, `raftState`, the WAL's handover
`rnRestartWal`) replaced by `Pr hw σ S`, and its post extended by `Qo γw`. raftcrash's `codeR_restart.law` instantiates
it at the WAL keep's handed-off open WAL and its open, pre-raft arm (`raftState` with the I-CU tie, the vacancy), from
which `RestartNode`'s allocation of raft's durability takes its inputs (coordinator 2026-12-11: no lend). `NodeStartSpecR`
is its instance at `Pr := vacancy ∗ raftState ∗ rnRestartWal`, `Qo := True`. (member-start lead 19, step F, ledger
2026-12-12: stated at the cluster names `γr` and the member `id` the restart core is at, not for every member: the
core's premise for its own seam, `NewServer.specRCore`.) (member-start lead 21, ledger 2026-12-13: at the WAL
durability's snapshot hook `sdK`, a parameter: the seam's own, `bkImage.srvSnapSd γsd γf` at X04's; the hook's evidence,
`NodeStartSpecR`'s `Hsdr`/`Hwdur`, is the prover's, from `Pr`.) -/
abbrev NodeStartSpecRK (γr : SrvRaft) (id : w64) (sdK : w64 → IProp GF)
    (Pr : WalH GF → StorContents → RaftState → IProp GF)
    (Qo : RNNames GF → IProp GF) : Prop :=
  ∀ (E : RNEnv GF) (b ss wal cl : Loc) (sd : GoString) (dq : DFrac)
    (bv : bootstrappedRaft) (cv : Config) (lok : GoInterfaceOk) (γs : MemStorNames)
    (hw : WalH GF) (pv : List Peer) (ctxs : List (List w8)) (issued : GName)
    (σ : StorContents) (cs : ConfStateM) (S : RaftState) (m : Membership) (A₀ : List EntryModel)
    -- (I-N; member-start lead 12) the boot members the generation recovered (`RNNames.k0`), a label
    (k0 : Nat)
    -- (d6 (3b) step 2) the server's own-snapshot evidence
    (sdO : w64 → IProp GF),
    letI : MemStorReg GF := ⟨γr.reg⟩
    letI := srvStor (GF := GF) γr
    {{ "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        -- the pure premises: the restart's configuration (`rnRestartCfg`), a positive heartbeat, the
        -- WAL read, the receipts' bound (`rnLogFits`), the voters within raft's bounds (the view's
        -- `srvCfgOk`), the backend's consistent index between the records' base and commit, the
        -- bootstrap log within the commit, the records holding `S`, the snapshot record's term the
        -- base's, the backend's conf state the voters' (D4, S6's) within raft's bounds
        "%Hraft" ∷ ⌜rnRestartCfg bv cv lok pv ∧ 0 < sint.Z bv.heartbeat' ∧ wal = hw.w ∧
          receiptBound GF + γr.boot.length ≤ 2 ^ 61 ∧ W64 0 ∉ γr.cfg ∧ GMap.size γr.cfg < 2 ^ 62 ∧
          σ.b ≤ A₀.length ∧ A₀.length ≤ σ.commit ∧ γr.cl.bootLen ≤ σ.commit ∧ StorageHoldsHF S σ ∧
          (∀ m' : SnapshotMetadataM, σ.snap = some (SnapshotM.mk [] m') → m'.Term' = σ.base.term') ∧
          confStateIs cs m ∧
          (cs.Voters'.length + cs.Learners'.length + cs.VotersOutgoing'.length +
            cs.LearnersNext'.length : Int) ≤ 2 ^ 62 ∧
          -- (auth-lease S4, 2026-11-16) outside the cluster's no-snapshot mode (`RestartNode`'s)
          ¬ clusterNoSnap γr.cl ∧
          -- (I-N; member-start lead 23a, step D) the recovered boot members: the first `min |A₀| bootLen` (until then
          -- (lead 13) `γr.boot.length ≤ max k0 A₀.length`, false inside the bootstrap batch)
          k0 = min A₀.length γr.boot.length ∧
          -- (I-N; member-start lead 23a) raft's view the recovered members' ids (`srvMemIds`: the voters past the
          -- bootstrap batch, the boot prefix inside it; the node's `srvCfgOkN` row)
          m = Membership.simple (srvMemIds (W64 0) γr.boot k0 A₀) ∧
          -- (member-start lead 19, F) the member the seam is at
          cv.ID' = id⌝ ∗
        "#Hlgz" ∷ zapLoggerOk bv.lg' ∗
        "Hb" ∷ b ↦{dq} bv ∗ "Hc" ∷ bv.config' ↦ cv ∗ "#Hlok" ∷ isLogger lok ∗
        -- the registered `MemoryStorage` as `bootstrappedWAL.MemoryStorage` rebuilds it
        "#Hreg" ∷ memStorReg bv.storage' γs ∗ "#Hlock" ∷ memStorLock bv.storage' γs ∗
        "Hrest" ∷ memStorRestarted bv.storage' γs σ cs ∗
        -- (out_size C3, 2026-11-12) sized (`bootOkR`'s `Hγsz`): the storage rebuilt from sized WAL
        -- files (`srvFiles`)
        "%Hγsz" ∷ ⌜γs.sz = true⌝ ∗
        "Hpeers" ∷ bv.peers' ↦*{dq} pv ∗ "#Hctx" ∷ peersCtx pv ctxs ∗
        -- the restart image's: the cluster, its receipts' bound, the id vacant, the durable state,
        -- the configuration at the backend's index, the server's raft-log invariant, the backend's
        -- log committed, the records' snapshot certificate
        "#Hclu" ∷ isCluster γr.cl srvClusterN ∗ "#Hrf" ∷ readyFits γr.cl srvClusterN ∗
        -- (restart walk piece 5) raft's state input, abstract (`NodeStartSpecR`'s vacancy and `raftState` here, its
        -- WAL handover `Hwrec`)
        "Hpr" ∷ Pr hw σ S ∗
        -- (ledger 2026-12-11 change 2) raft's view at `A₀`: the backend's conf state `cs` is `m`'s, a membership raft's
        -- restart admits there (`confView`: the cluster's at `A₀`, or boot-pending)
        "#Hconf" ∷ confView γr.cl A₀.length m ∗
        "#Hlinv" ∷ srvRaftLogInv ⟨γr, [], W64 0⟩ ∗ "#HA0" ∷ srvRLogLb ⟨γr, [], W64 0⟩ A₀ ∗
        "#Hcert" ∷ walSnapCert γr.cl σ ∗
        -- the names-only contracts
        -- (premises to axioms, 2026-11-24: `rnLoggerZapOk`, `rnTimeoutDetectorOk` gone, now `newRaftNode`'s callees' trust-boundary specs)
        "#Hrs" ∷ rnRaftStatusOk ∗
        "#Hcl" ∷ rnClusterOk cl ∗
        -- (wal-link L3) the snapshotter (`NewStorage`'s precondition)
        "#Hssi" ∷ snap.isSnapshotter ss sd ∗
        -- the records within the restart's view `⟨S, σ.hs, none, P⟩` and `P` committed: raft's durability is
        -- allocated in `bootstrappedRaft.newRaftNode` from `Pr`
        "%Hwvok" ∷ ⌜ViewOkB ⟨S, σ.hs, none, srvLE ⟨γr, [], W64 0⟩ (A₀.take σ.b)⟩ σ⌝ ∗
        "#HP" ∷ isCommittedLogLb γr.cl (srvLE ⟨γr, [], W64 0⟩ (A₀.take σ.b)) }}
      (App (App (App (Val (b @!! go.GoType.PointerType bootstrappedRaft.ty @!! go!"newRaftNode"))
        (Val #ss)) (Val #wal)) (Val #cl))
    {{ (r : Loc), RET #r;
        ∃ (γw : RNNames GF) (rv : raftNode),
          ⌜γw.node = γr ∧ γw.id = cv.ID' ∧ γw.pre = [] ∧ γw.ms = bv.storage' ∧ γw.γs = γs ∧
            γw.wal.h = hw ∧ γw.walK.sd = sdK ∧ γw.sdo = sdO ∧ γw.ss = ss ∧ γw.a0 = A₀ ∧ γw.t0 = σ.hs.Term' ∧ γw.commit0 = σ.commit ∧
            γw.snap0 = σ.b ∧ γw.k0 = k0 ∧
            rv.lg' = bv.lg' ∧ rv.raftNodeConfig'.raftStorage' = bv.storage' ∧
            rv.raftNodeConfig'.heartbeat' = bv.heartbeat' ∧
            rv.raftNodeConfig'.transport' = GoInterface.nil ∧
            rv.raftNodeConfig'.Node' = rnNodeIface γw⌝ ∗
          isWalStorage rv.raftNodeConfig'.storage' γw.wal.h γw.ss ∗
          walStorRd rv.raftNodeConfig'.storage' γw.wal.h ∗ walStorRd rv.raftNodeConfig'.storage' γw.wal.h ∗
          r ↦ rv ∗ rv.tickMu' ↦ (zero_val sync.RWMutex) ∗
          rnStepIfc γw (rnNodeIface γw) ∗
          -- the tokens at `P` (Q34 (a))
          rnLoopTok γw (A₀.take σ.b) ∗ rnApplyTok γw (A₀.take σ.b) ∗
          (letI := srvStor (GF := GF) γw.node; nodeRunning γw.nl γw.node.cl srvClusterN (1 : Qp).half) ∗
          -- the installer
          (∀ (a s : Loc) (tr : GoInterface), rnEnvOk E γw -∗ srvCommittedInv s E.γr -∗
            srvRdCtxInv E.γr.raft issued -∗
            rnFixed a rv -∗ rnTransportAddr a ↦□ tr -∗ rnLatestTickTsAddr a ↦ rv.latestTickTs' -∗
            rnReplayTermsAddr a ↦ rv.raftNodeConfig'.initialReplayTerms' -∗
            isRNTransport E tr -∗ rv.tickMu' ↦ (zero_val sync.RWMutex) -∗
            -- (srvloops2, 2026-11-21) the bound `tickMu`'s pool of reader slots needs
            ⌜threadBound GF ≤ 2 ^ 29⌝ ={⊤}=∗
            isRaftNode E γw a ∗ rnWorkerStartTok E γw a ∗
            rnNodeAddr a ↦□ rnNodeIface γw ∗ raftPropose E.γr.raft (rnNodeIface γw) ∗
            rnTransportAddr a ↦□ tr) ∗
          b ↦{dq} bv ∗ bv.peers' ↦*{dq} pv ∗
          srvAttachedMem bv.storage' γs γr.cl γw.key E.γr.cursor γw.nl γw.snap0 ∗ memStorMeta bv.storage' γs σ.hs ∗
          -- (restart S6 B2, 2026-11-14) the storage's snapshot not yet opened for writes, the WAL's
          -- (which `run`'s `Snapshot()` answers: `restart_snapOnceR`)
          memSnapNone γs (walSnapCS σ cs) ∗
          rnStopClaim γw ∗
          -- (P5) the crash-aware durability and the apply thread's WAL token; (I-W; v6 §2.2 step 2 phase
          -- 2) with the boot-bit guard, as `NodeStartSpecR`'s; (member-start lead 20, ledger 2026-12-13) not the stop's
          -- token, which nothing reads (the WAL store's handoff keeps it, `storeDurR`)
          rnDurInvK γw.node γw.id γw.walK γw.wal.h ∗ □ γw.walK.bc ∗ token γw.wal.app ∗
          -- (restart walk piece 5) and the seam's extra output
          Qo γw }}

/-- (ledger 2026-12-11, arm 2 resolved; I-R) **`confRowW`'s second arm is its first in the server's cluster**: a
membership one conf change ahead of `i` is recorded over a committed log reaching `i + 1` (`confAt_committed`), and
every committed index's membership is the boot one (`srv_confAt_eq_simple`: the server commits no conf change past
the boot log's), so the backend's stored conf state is the boot membership's, as arm 1 states at `i`. -/
theorem confRowW_arm2_refute (γ : ServerRaftNames) (i : w64) (D : backend.Data) (E : CoPset)
    (hC : ↑srvConfN ⊆ E) (hL : ↑srvLogN ⊆ E) :
    srvRaftLogInv (GF := GF) γ ∗
      (∃ m' : Membership, confAt γ.raft.cl (uint.nat i + 1) m' ∗
        ⌜∀ cs, v3ConfStateIs D cs → confStateIs cs m'⌝) ⊢
      |={E}=> ⌜∀ cs, v3ConfStateIs D cs → confStateIs cs (Membership.simple γ.raft.cfg)⌝ := by
  iintro ⟨#Hinv, %m', #Hm, %Hcs⟩
  ihave Hc := confAt_committed γ.raft.cl (uint.nat i + 1) m' $$ Hm
  icases Hc with ⟨%l, #Hl, %Hk⟩
  imod srv_confAt_eq_simple γ l (uint.nat i + 1) m' Hk E hC hL $$ [$Hinv $Hl $Hm] with %H
  imodintro; ipureintro; rw [← H]; exact Hcs

/-- (I-R; restartwalk 2026-12-12, ledger `2387360563`: `confRowW`'s third arm) **Inside the bootstrap batch, raft's
view at the boot prefix**: at `a < bootLen`, the bootstrap log's first `a` voters are boot-pending (`bootPend`): the
bootstrap log is conf entries (`bootConf_of_types`, from `srvBootLogOk`'s `Type' = 1` over the committed boot log)
and has no voter `0` (`bootVoters_ids`: the voters are `γ.raft.vs`). With the cluster's membership at `a`, the
`confView`'s boot-pending arm. -/
theorem srv_confView_bootPfx (γ : ServerRaftNames) (a : Nat) (M : Membership) (E : CoPset)
    (hE : ↑srvClusterN ⊆ E) (ha : a < γ.raft.cl.bootLen) (h0 : W64 0 ∉ γ.raft.vs) :
    srvRaftLogInv (GF := GF) γ ∗ confAt γ.raft.cl a M ⊢
      |={E}=> confView γ.raft.cl a (bootPfx γ.raft.cl a) := by
  letI := srvStor (GF := GF) γ.raft
  iintro ⟨#Hinv, #HM⟩
  iunfold srvRaftLogInv at Hinv
  icases Hinv with ⟨-, #Hcl, -, -, %Hpre, #Hboot, %Hvs⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨#Hc, -, -, -, -, -, -, -, %Hbl, -⟩
  iunfold srvRLogLb at Hboot
  icases Hboot with ⟨#Hlb, -⟩
  obtain ⟨-, -, Hbo, -⟩ := Hvs
  have Hlen : (srvLE γ (γ.raft.boot.map EntryModel.ofM)).length = γ.raft.cl.bootLen := by
    simp [srvLE, Hpre, Hbl]
  have Hids : BootIds γ.raft.vs (srvLE γ (γ.raft.boot.map EntryModel.ofM)) := by
    obtain ⟨hl, -, hk⟩ := Hbo
    refine ⟨by simp [srvLE, Hpre, hl], fun k e hb => ?_⟩
    simp only [srvLE, Hpre, List.nil_append, List.map_map, List.getElem?_map] at hb
    cases hk' : γ.raft.boot[k]? with
    | none => rw [hk'] at hb; simp at hb
    | some e0 =>
      rw [hk'] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      obtain ⟨-, -, -, m, hm, -, hp⟩ := hk k e0 hk'
      exact ⟨m, hm, hp⟩
  have Htys : ∀ e ∈ srvLE γ (γ.raft.boot.map EntryModel.ofM), e.type = W32 1 := by
    obtain ⟨-, -, hk⟩ := Hbo
    intro e he
    simp only [srvLE, Hpre, List.nil_append, List.map_map, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    obtain ⟨k, hk0, hke⟩ := List.getElem_of_mem he0
    obtain ⟨-, -, ht, -⟩ := hk k e0 (by rw [← hke]; exact List.getElem?_eq_getElem hk0)
    exact ht
  imod bootVoters_ids γ.raft.cl srvClusterN E γ.raft.vs _ hE Hids Hlen $$ Hc Hlb with %Hv
  imod bootConf_of_types γ.raft.cl srvClusterN E _ hE Htys Hlen $$ Hc Hlb with %Hbc
  imodintro
  iunfold confView
  iright
  isplitr
  · ipureintro
    exact ⟨ha, rfl, Hbc, by rw [Hv]; exact h0⟩
  · iexists M; iexact HM

end defs

end EtcdGrove
end Perennial
