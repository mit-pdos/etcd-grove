/- Lean-first (no Rocq counterpart).

**`NewServer` at a lent (crash-mode) restart: the vocabulary** (d4-hsc P-NSR, 2026-12-11; the hSC lead's plan, #92
7615285700). What `NewServer.wp_proofRLent` (`NewServerRLent.lean`, the port of `NewServer.wp_proofRG` to a restart
whose `bootstrap` opens the backend in crash mode and whose raft node is restarted lent, `newRaftNode` at `ln = some l`,
`rnRestartLendK`) is stated in; the restart twin of `NewServerLentDefs.lean`:

* `NSRLentKit`: the abstract parameters of a lent restart (what code lends `bootstrap`, `bootstrap`'s extra post, the
  arm of raft's vacancy, the lender's take-back, the stop image's directory row, the snapshot install's ticket), one
  record so that the hSC lead instantiates it at `compK`'s `.crashed` arm;
* `bootContractRL`: `bootstrap`'s contract at a lent restart, the plain restart proof's combined triple (`Hbc` in
  `NewServer.wp_proofRG`: the restarted image at its witnesses, the image's or a recovered `.snap.db`'s) with the
  record at the backend's crash-mode tag `bootOkRK … (some i0) (hw := some h)` and the kit's `Qb`; the image's own
  antecedents are the instance's (in `K.Pb`), not `NewServer`'s;
* `nsrLendLaw`: what code makes of `bootstrap`'s extra post once it returns: raft's restart lend (`rnRestartLendK`, its
  take-back the loop's view and the kit's `Qa`), the facts of raft's state that the plain restart read off the image
  (`wal.stopImage`, the replay's seed facts, `committedAtTerm`), the snapshot install's ticket, the member's snapshot
  directory and removal counter, the stop image's directory row and the rest `Qs`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerLentDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapOwnL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRO
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn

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

/-- **What a lent restart's `NewServer` is generic in**. Each field is what the component custody's `.crashed` arm
(`compK`) gives:
- `Pb`: what code lends `bootstrap` beyond the rows every restart's contract takes (at `compK`: the dir's rows, code's
  WAL witness and files, the stores' context, the data client's side, the data directories);
- `Qb i0 h σ Hs i A D`: `bootstrap`'s success post beside `bootOkRK … (some i0) (hw := some h)`, at the restarted
  records `σ`, history `Hs`, backend index `i`, log `A` and data `D` (at `bootRestartS`: the WAL store's post, the data
  store's open in flight, the snapshot directory); `Eb`: its error post;
- `x`: the arm raft's vacancy is armed at (`compK` `.crashed`'s `L.Vx n x`);
- `Qa h νk`: the lender's take-back at the durability's names but the loop's view (`compLendR`'s `Qa` less its
  `rnWalViewKF`: code's phase half at `.raft` and the handle back);
- `RD`: the stop image's directory row (`srvStop.keepL`'s; `compK`'s `RDr`);
- `Tk i J ai`: the snapshot install's ticket (`SrvLent.Tk`), at the backend's inode, the directory of code's share of
  its path and the applied index;
- `Qs i0 h`: what `nsrLendLaw` leaves, in the post;
- `Rm`: the snapshot directory's removal facts (`SrvLent.Rm`; #92 P-HSC P1, E notice 7618030231: at `compK`, the data
  store's `dataRmG`). -/
structure NSRLentKit (GF : BundledGFunctors) where
  Pb : IProp GF
  Qb : Fs.Ino → WalH GF → StorContents → WalHist → w64 → List EntryModel → backend.Data → IProp GF
  Eb : IProp GF
  x : CrashNames
  Qa : WalH GF → WalNamesK GF → IProp GF
  RD : IProp GF
  Tk : Fs.Ino → Fs.Ino → w64 → IProp GF
  Qs : Fs.Ino → WalH GF → IProp GF
  Rm : w64 → IProp GF
  -- (integ's `SrvLent`, rmopt #92 7616738695) the mode's member guarantee and floor-raise extra (`SrvLent.Mem`/`.Sv`)
  Mem : Loc → ReadNames → w64 → Nat → Prop
  Sv : w64 → IProp GF

/-- The start mode of a lent restart's post (`srvBuiltRCL`, `srvStop.keepL`): the kit's row, ticket, guarantee, removal
facts and floor-raise extra. -/
def NSRLentKit.lent (K : NSRLentKit GF) : SrvLent GF := ⟨K.RD, K.Tk, K.Mem, K.Rm, K.Sv⟩

/-- **The WAL view raft's lent restart is at** (`NodeStartSpecR`'s): the durable state `S`, the records' hard state,
no snapshot in progress, the committed log up to the records' base. -/
def nsrView (γ : SrvRaft) (S : RaftState) (σ : StorContents) (A : List EntryModel) : WalView :=
  ⟨S, σ.hs, none, srvLE ⟨γ, [], W64 0⟩ (A.take σ.b)⟩

/-- **`bootstrap`'s contract at a lent restart** (persistent; the plain restart proof's combined triple `Hbc`, see the
file header): with the link and row `Lk`, `Ir` the caller's (`NewServer` passes `srvLink γ ρ.lw`), the kit's `Pb`, the
thread token lent and given back; on success the restarted image at its witnesses `i A D mb u` (the image `(A₀, D₀)`'s,
or after the `.snap.db` recovery a longer committed log), its facts, and the record at the backend's crash-mode tag
`some i0` and the open WAL `h`, beside the kit's `Qb`; on an error the kit's `Eb`. `ρo` are the stopped incarnation's
request names (the image's KV names). At `compK`: `bootRestartS` (its pre's rows that are not here are `Pb`), once it
quantifies `Lk`/`Ir` and states the image's facts (the lead's). -/
def bootContractRL (K : NSRLentKit GF) (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ρo : ReqNames)
    (A₀ : List EntryModel) (D₀ : backend.Data) : IProp GF :=
  letI : MemStorReg GF := ⟨γ.reg⟩
  iprop(□ ∀ (Lk : TLink GF) (Ir : backend.BNames → IProp GF),
      ({{ R ∗ K.Pb ∗ threadTok ∗ zapLoggerOk cfg.Logger' ∗
          (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
          ⌜EtcdVerifyOff (GF := GF)⌝ ∗
          bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗ srvTermPos γ.cl ∗
          Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
        (App (Val (@! bootstrap)) (Val #cfg))
      {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
          R ∗ threadTok ∗ ((⌜err ≠ GoInterface.nil⌝ ∗ K.Eb) ∨ ⌜err = GoInterface.nil⌝ ∗
            ∃ (i0 : Fs.Ino) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (i : w64) (A : List EntryModel)
              (D : backend.Data) (mb : Membership) (u : Bool),
              ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ γ.cl.bootLen ≤ uint.nat i ∧
                uint.nat i = A.length ∧ imageRestAt ρo.rd.kv γ.boot i A D ∧
                imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
                (∀ cs, v3ConfStateIs D cs → confStateIs cs mb) ∧
                (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
                  ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
                ((A, D) = (A₀, D₀) ∨ (A₀ <+: A ∧ A₀.length < A.length))⌝ ∗
              srvRLogLb ⟨γ, [], W64 0⟩ A ∗
              mvcc.api.mvccImage D (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u ∗
              (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
              confAt γ.cl (uint.nat i) mb ∗
              bootOkRK cfg γ id N dir σ Hs i A D ∅ b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h) ∗
              K.Qb i0 h σ Hs i A D) }}))

instance bootContractRL_persistent (K : NSRLentKit GF) (R : IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64) (N : Nat)
    (dir : w64 → List GoString) (ρo : ReqNames) (A₀ : List EntryModel) (D₀ : backend.Data) :
    Persistent (bootContractRL (GF := GF) K R cfg U γ id N dir ρo A₀ D₀) := by
  unfold bootContractRL; infer_instance

/-- **What code makes of `bootstrap`'s extra post at a lent restart** (`NewServer.specRLent`'s pre row `Hlend`): at the
restarted witnesses, from the kit's `Qb`, the data directories `bootOkRK`'s `HrDirs` hands back, code's share of the
backend path (`bootOkRK`'s crash-mode `Hpath`, returned) and four credits, an update to:
- raft's state `S` and the facts the plain restart read off the stopped image: the WAL's slot `wal.stopImage` (the
  records holding `S`, the index within them, their snapshot's certificate), the view's facts and the replay's seed
  facts (`rnRestartVac`'s), `S`'s commit certified at its term (`committedAtTerm`, the run's raft-term mirror);
- the vacancy armed at the kit's arm and the log marked with the durable term (`rnRestartVac … (some l)`);
- raft's restart lend at the view `nsrView`, its read-back some `Qr`, its take-back the loop's view and the kit's `Qa`
  (`compLendR`'s shape);
- the snapshot install's ticket at the backend's inode and code's directory, at the applied index `i`;
- the member's snapshot directory at the member's images and removal counter `γt`, its authority at most `i + 1`
  (`srvSnapRO`'s, the restart's `srvSnapOwn`);
- the stop image's directory row `K.RD` and the rest `K.Qs i0 h`. -/
def nsrLendLaw (K : NSRLentKit GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64) :
    IProp GF :=
  iprop(∀ (i0 : Fs.Ino) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (i : w64) (A : List EntryModel)
      (D : backend.Data) (db : backend.DBNames) (J : Fs.Ino),
    K.Qb i0 h σ Hs i A D -∗ srvRestartDirs cfg.DataDir' -∗
    backend.bPathQ db (config.backendPathOf cfg.DataDir') srvRowShare J -∗ £ 4 -∗
    -- (#92 P-HSC P2, E notice 7618030231) the generation's `notCrashed`, lent and returned: the producer opens the
    -- keep slot, whose crashed arm only it refutes
    notCrashed ={⊤}=∗ notCrashed ∗
    ∃ (S : RaftState) (Qr : IProp GF),
      wal.stopImage γ.cl S σ i ∗
      ⌜ViewOkB (nsrView γ S σ A) σ ∧
        (σ.ents.map EntryModel.ofM).Pairwise
          (fun a b => uint.nat a.term ≤ uint.nat b.term ∧ uint.nat a.index < uint.nat b.index) ∧
        PlogWf S.base S.ents ∧ DurAgrees S (A.map EntryModel.toLE)⌝ ∗
      committedAtTerm γ.cl srvClusterN S.term S.commit ∗
      nodeVacantA γ.cl id K.x ∗ □ cmtBefore γ.cl id S.term (A.map EntryModel.toLE) ∗
      rnRestartLendK γ id h σ S (nsrView γ S σ A) K.x (fun _ => iprop(True)) Qr
        (fun νk => iprop(rnWalViewKF νk (nsrView γ S σ A, none) false ∗ K.Qa h νk)) ∗
      backend.bPathQ db (config.backendPathOf cfg.DataDir') srvRowShare J ∗ K.Tk i0 J i ∗
      -- (#92 P-HSC P1, E notice 7618030231) at the kit's removal facts `K.Rm` (`srvSnapROL`'s), as `NSLentKit`'s
      (∃ γd : GName, ⌜γ.snapLoc id = some γd⌝ ∗
        snapDirInvH (config.snapDirOf cfg.DataDir') γd (srvImageM γ) K.Rm) ∗
      K.RD ∗ K.Qs i0 h)

end defs

end EtcdGrove
end Perennial
