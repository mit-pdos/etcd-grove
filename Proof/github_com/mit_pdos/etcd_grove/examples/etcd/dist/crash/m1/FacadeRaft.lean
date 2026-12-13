/- Lean-first (no Rocq counterpart).

**Milestone 1, raft's side of a first start** (etcd-grove-d4 hSC, group "facade", 2026-12-11; obligations row E9 and
realization constraint C1). These are the families `RH`, `PreR` and `CodeR L .fresh` of the realization, through a
**lender invariant** (`raftLendInv`), with:
* `StartNode`'s handover (`raftStartR`: `ImgR.raftStart.spec`'s body);
* its crash (`raftCrashPreR`: `FreshSpecs.raftCrashPre`'s body, one credit; arm `B`'s kit goes to the WAL's lent core);
* the lend `newRaftNode` takes (`codeR_lendR`: `rnFreshLendK`, `InvNodeStart.lean:306`).

Go: `newRaftNode` (`bootstrap.go:670-694` at the fork pin) calls raft's `StartNode` (raft `node.go:271`), which reads
raft's durable state (the initial one: nothing is durable before the first `Ready` is `Save`d, `raft.go:276`). Only
later does it allocate the crash-aware durability (`rnDurInvK`), which takes the state and the created WAL's empty
history. A crash at any point before `EtcdServer.Start` (`server.go:531`; the raft loop that `Save`s starts there)
must give raft's initial state back.
* Before the allocation, the state is the lender's (arm `A`).
* After it, the lender keeps the durability's receipt (arm `B`): the invariant (persistent) and the WAL store's lent
  token, which names the durability. The durability's exclusive kit (its crash token, the stop's token and the loop's
  half of the view at the fresh flag) is the deposit, which the lent WAL store keeps (option (b), ledger W45
  Addendum 11; `WalU.storeKitU`). At a crash the receipt goes to the WAL's lent crash core (`walU_lentCore`), which
  takes the kit from the store and, in its one open of the durability, reads the WAL's history and takes raft's
  initial state out (the hSC lead's credit decision (ii), 2026-12-11).
* Crashed (arm `C`).
The code's token `γB` refutes arm `B` before the give, and `notCrashed` refutes arm `C`. The crash's token `γK`
refutes arm `C`.

Credits: one strips the lender's later here; the lent core's one strips `rnDurInvK`'s. `raftState` is not timeless
(`raftStateU`'s `inv budgetN`, `InvApi.lean:2077`).

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeFresh
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvNodeStart

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- The lender invariant's namespace. -/
abbrev raftLendN : Namespace := nroot .@ "etcdRaftLend"

theorem raftLend_subDiff {A E M : CoPset} (h1 : A ⊆ E) (h2 : ∀ p, p ∈ A → p ∈ M → False) : A ⊆ E \ M := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨h1 p hp, fun hm => h2 p hp hm⟩

theorem raftLendN_rnDurKN : (↑rnDurKN : CoPset) ⊆ ⊤ \ ↑raftLendN :=
  raftLend_subDiff CoPset.subseteq_top
    (fun p h1 h2 => ndot_ne_disjoint nroot (show "rnDurK" ≠ "etcdRaftLend" by decide) p ⟨h1, h2⟩)

theorem raftLendN_cluster : (↑raftLendN : CoPset) ⊆ ⊤ \ ↑srvClusterN :=
  raftLend_subDiff CoPset.subseteq_top (fun p h1 h2 => by
    have h3 := srvClusterN_sub p h2
    unfold srvRaftN at h3
    exact ndot_ne_disjoint nroot (show "etcdRaftLend" ≠ "raft_commit" by decide) p ⟨h1, h3⟩)

section lend
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The lender invariant of raft's state at a first start** (I-R; see the file header). Its arms:
* `A`: raft's initial state, with the WAL's unlent evidence `U γw` (c'', 2026-12-11: they travel together until the
  lend's give, `bootstrap.go:677-681`);
* `B`: after `newRaftNode`'s allocation, the durability's receipt (its invariant, persistent), with the code's token
  `γB` and the WAL's lent token `lentR γw h νk` (the lead's crashRS contract, 2026-12-11: the WAL's history lend closes
  into it; the WAL realizes it as an exclusive token naming the deposit it keeps, ledger W45 Addendum 11, which its lent
  crash core takes);
* `C`: crashed, with the crash's token `γK`.
(WAL lead 11, 2026-12-13; ledger "The fresh handover reads the keep from raft's lender") Arm `B` also keeps the give's
handed facts (persistent): the cluster, `walHandedK νk γw md`, `rk = 0` and the vacancy's arm `νk.x = x`, `x` the arm of
the node's crash token the mark `RH` holds. The fresh handover builds the WAL's keep from them (`walKeep_crashK_img0`'s
`WK` at this νk). (WAL lead 17, 2026-12-13; ledger "W02's `hWh`: P1 fails …", A and D) Arm `B` also records the WAL
store's records the give set at the data store's floor `γf` the lend named (`Bk γw γf νk`, the realization's: W33's
slots, `WalU.freshRecU`), the deposit's snapshot hook at that floor (`νk.sd = SdF γf`), and the lent WAL's metadata at
the member's id (`h.md = walMetaEnc id cid`, the handed mark at it). -/
def raftLendInv (γ : SrvRaft) (id : w64) (γB γK : GName) (U : GName → IProp GF)
    (lentR : GName → WalH GF → WalNamesK GF → IProp GF) (Bk : GName → GName → WalNamesK GF → IProp GF)
    (SdF : GName → w64 → IProp GF) (γw : GName) (x : CrashNames) : IProp GF :=
  letI := srvStor (GF := GF) γ
  inv raftLendN iprop(
    (raftState γ.cl id RaftState.init ∗ U γw) ∨
    (∃ (νk : WalNamesK GF) (h : WalH GF), rnDurInvK γ id νk h ∗ token (GF := GF) γB ∗ lentR γw h νk ∗
      isCluster (GF := GF) γ.cl srvClusterN ∗ walHandedK νk γw h.md ∗ ⌜νk.rk = 0 ∧ νk.x = x⌝ ∗
      (∃ γf, □ Bk γw γf νk ∗ ⌜νk.sd = SdF γf⌝) ∗ ⌜∃ cid, h.md = walMetaEnc id cid⌝) ∨
    (crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) γK))

instance raftLendInv_persistent (γ : SrvRaft) (id : w64) (γB γK : GName) (U : GName → IProp GF)
    (lentR : GName → WalH GF → WalNamesK GF → IProp GF) (Bk : GName → GName → WalNamesK GF → IProp GF)
    (SdF : GName → w64 → IProp GF) (γw : GName) (x : CrashNames) :
    Persistent (raftLendInv (GF := GF) γ id γB γK U lentR Bk SdF γw x) := by
  unfold raftLendInv; infer_instance

/-- **`StartNode`'s handover** (`ImgR.raftStart.spec`'s body; E9). Raft's initial state and the node's crash token
(`memberRaftU`) give three things:
* the lender, holding the state;
* the crash's part (the lender, the node's crash token, the token `γK`);
* the code's part (the lender, the token `γB`). -/
theorem raftStartR (γ : SrvRaft) (id : w64) (E : CoPset) (U : GName → IProp GF)
    (lentR : GName → WalH GF → WalNamesK GF → IProp GF) (Bk : GName → GName → WalNamesK GF → IProp GF)
    (SdF : GName → w64 → IProp GF) (γw : GName) :
    ⊢ memberRaftU (GF := GF) γ.cl id ∗ U γw ={E}=∗ ∃ (γB γK : GName) (x : CrashNames),
      raftLendInv γ id γB γK U lentR Bk SdF γw x ∗ nodeCrashTok γ.cl id x ∗ token (GF := GF) γK ∗ token (GF := GF) γB := by
  iintro ⟨Hr, HU⟩
  iunfold memberRaftU at Hr
  icases Hr with ⟨Hrs, %x, Htok⟩
  imod token_alloc (GF := GF) with ⟨%γB, HB⟩
  imod token_alloc (GF := GF) with ⟨%γK, HK⟩
  ihave Hinv : |={E}=> raftLendInv (GF := GF) γ id γB γK U lentR Bk SdF γw x $$ [Hrs HU]
  · iunfold raftLendInv
    iapply inv_alloc
    inext
    ileft
    iframe Hrs HU
  imod Hinv with #Hinv
  imodintro
  iexists γB, γK, x
  iframe Hinv Htok HK HB

/-- **A first start's raft at a crash before `Start`** (`FreshSpecs.raftCrashPre`'s body; I-R). From the lender and the
crash's part, one credit (the lender's later), the cluster and `crashed`: the vacancy (`nodeCrash`), and either arm
`A`'s raft initial state with the WAL's unlent evidence, or arm `B`'s durability receipt with the WAL's lent token
(the hSC lead's credit decision (ii), 2026-12-11: the WAL's lent crash core `walU_lentCore` takes the deposit from the
store and opens the durability once, reading the WAL's history and taking raft's initial state out). The lender is
closed crashed. -/
theorem raftCrashPreR (γ : SrvRaft) (id : w64) (γB γK : GName) (U : GName → IProp GF)
    (lentR : GName → WalH GF → WalNamesK GF → IProp GF) (Bk : GName → GName → WalNamesK GF → IProp GF)
    (SdF : GName → w64 → IProp GF) (γw : GName) (x : CrashNames) :
    letI := srvStor (GF := GF) γ;
    ⊢ isCluster (GF := GF) γ.cl srvClusterN -∗ crashed (hC := hG.goose_localGS.goose_crashGS) -∗
      raftLendInv γ id γB γK U lentR Bk SdF γw x -∗ nodeCrashTok γ.cl id x -∗ token (GF := GF) γK -∗ £ 1 ={⊤}=∗
      nodeVacant γ.cl id ∗
      ((raftState γ.cl id RaftState.init ∗ U γw) ∨ ∃ (νk : WalNamesK GF) (h : WalH GF), lentR γw h νk ∗
        rnDurInvK γ id νk h) := by
  letI := srvStor (GF := GF) γ
  iintro #Hcl #Hcr #Hinv Htok HK Hl1
  imod nodeCrash γ.cl srvClusterN id x ⊤ CoPset.subseteq_top $$ Hcl Hcr Htok with Hvac
  iunfold raftLendInv at Hinv
  imod inv_acc (show (↑raftLendN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hl1 Hi with Hi
  icases Hi with (⟨Hrs, HU⟩ | ⟨%νk, %h, #Hd, -, HL, -⟩ | ⟨-, HK2⟩)
  · imod Hclose $$ [HK] with -
    · inext; iright; iright; iframe Hcr HK
    imodintro
    iframe Hvac
    ileft; iframe Hrs HU
  · imod Hclose $$ [HK] with -
    · inext; iright; iright; iframe Hcr HK
    imodintro
    iframe Hvac
    iright
    iexists νk, h
    iframe HL Hd
  · iexfalso; iapply token_exclusive $$ HK HK2

/-- **The lender's read** (`rnFreshLendK`'s first part, as an accessor; `CompLendFresh.lean`'s `rnLendRead`, copied: its
module is the slot overlay's). -/
def rnLendReadS (γr : SrvRaft) (id : w64) (Rd : IProp GF) : IProp GF :=
  letI := srvStor (GF := GF) γr
  iprop(Rd -∗ notCrashed -∗ |={⊤ \ ↑srvClusterN, ∅}=> ▷ raftState γr.cl id RaftState.init ∗
    (▷ raftState γr.cl id RaftState.init ={∅, ⊤ \ ↑srvClusterN}=∗ notCrashed ∗ Rd))

/-- **The lender's give** (`rnFreshLendK`'s second part at `Qr := Rd`; `CompLendFresh.lean`'s `rnLendGive`, copied). -/
def rnLendGiveS (γr : SrvRaft) (id : w64) (h : WalH GF) (x : CrashNames) (sd : w64 → IProp GF) (Rd : IProp GF)
    (Qa : WalNamesK GF → IProp GF) : IProp GF :=
  letI := srvStor (GF := GF) γr
  iprop(Rd -∗ |NC={⊤, ∅}=> ▷ raftState γr.cl id RaftState.init ∗ ▷ walHistH h [] true ∗
      ∃ (γw : GName) (md : Robust.WalMeta), ghostVar γw (1 : Qp).half (Robust.WalAbs.made md [] 0) ∗
        ghostVar γw (1 : Qp).half (Robust.WalAbs.made md [] 0) ∗
      ∀ νk : WalNamesK GF, ⌜νk.x = x ∧ νk.sd = sd ∧ νk.ν.h = h⌝ -∗
        ⌜νk.ab = walAbsPartK γw md ∧ νk.rk = 0⌝ -∗ walHandedK νk γw md -∗
        rnDurInvK γr id νk h -∗ rnWalViewKF νk rnViewK0 true -∗ token νk.tk -∗ token νk.ν.stop ={∅, ⊤}=∗ Qa νk)

/-- **The generic lend** (`CompLendFresh.lean`'s `rnFreshLendK_of`, copied): a persistent read accessor and a give
make `rnFreshLendK`, its `Qr` the lender's resources. -/
theorem rnFreshLendK_ofS (γr : SrvRaft) (id : w64) (h : WalH GF) (x : CrashNames) (sd : w64 → IProp GF)
    (Rd : IProp GF) (Qa : WalNamesK GF → IProp GF) :
    ⊢ □ rnLendReadS γr id Rd -∗ rnLendGiveS γr id h x sd Rd Qa -∗ Rd -∗ rnFreshLendK γr id h x sd Rd Qa := by
  iintro #Hrd Hgv Hr
  iunfold rnFreshLendK
  isplitl [Hr]
  · iintro Hnc
    iauintro
    unfold atomic_acc
    iunfold rnLendReadS at Hrd
    imod Hrd $$ Hr Hnc with ⟨Hs, Hcl⟩
    imodintro
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iexists RaftState.init
    iframe Hs
    isplitr
    · ipureintro; rfl
    isplit
    · iintro ⟨Hs, -⟩
      imod Hcl $$ Hs with ⟨Hnc, Hr⟩
      imodintro
      iframe Hr Hnc
    · iintro Hs
      imod Hcl $$ [Hs] with ⟨Hnc, Hr⟩
      · inext; iexact Hs
      imodintro
      iframe Hr Hnc
  · iunfold rnLendGiveS at Hgv
    iexact Hgv

/-- (the WAL group's, K3) **The created WAL's empty history, lent at the durability's allocation** (`walU.histLend.law`
as the lead stated it, 2026-12-11, at a namespace `Nw` of the WAL store, `WalUI.walHistLendU`): the lend opens the
store (`E` to `E \ Nw`) and gives the history under a later; the allocated durability's exclusive kit closes it (the
deposit, which the store keeps: ledger W45 Addendum 11), and the store hands the lent token `lentR γw h νk` back. It takes `notCrashed` (and gives it back): the store's invariant has a
crashed arm (the WAL helper's finding, 2026-12-11, approved by the lead). (WAL lead 17, 2026-12-13) The give also
returns the store's persistent records `Bk γw γf νk` at the floor `γf` the lend names (raft's lender records them in
arm `B`). -/
abbrev walHistLendS.law (lend : GName → WalH GF → IProp GF) (U : GName → IProp GF)
    (lentR : GName → WalH GF → WalNamesK GF → IProp GF) (Bk : GName → GName → WalNamesK GF → IProp GF)
    (γ : SrvRaft) (id : w64) (Nw : Namespace) : Prop :=
  ∀ (γw : GName) (h : WalH GF) (γf : GName) (E : CoPset), ↑Nw ⊆ E →
    letI := srvStor (GF := GF) γ;
    ⊢ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ U γw -∗ lend γw h ={E, E \ ↑Nw}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ▷ walHistH h [] true ∗
      walAbsU (GF := GF) γw (1 : Qp).half (.made h.md [] 0) ∗
      ∀ νk : WalNamesK GF, token (GF := GF) νk.tk -∗ token (GF := GF) νk.ν.stop -∗ rnWalViewKF νk rnViewK0 true
        ={E \ ↑Nw, E}=∗ lentR γw h νk ∗ □ Bk γw γf νk

/-- **The code's lend** (`codeR_lend.law`'s core, for G2's `newRaftNode` at `ln = some l`; constraint C1). The lender
at arm `x` with the code's token `γB` and the WAL's lend give `rnFreshLendK` at that arm `x` and any snapshot hook `sd`,
with `Qr := token γB ∗ lend γw h` and `Qa := □ (U γw -∗ False)` (WAL lead 11: the lent token's split law `hSp` refutes
the unlent evidence, for the fresh handover):
* the read: arm `A`'s state under its later, given back (arm `B` refuted by `γB`, arm `C` by `notCrashed`);
* the give: the WAL's history out (`hHL`), the state out of arm `A`, the allocated durability's exclusive kit into the
  WAL store (the deposit, `hHL`'s close, ledger W45 Addendum 11), and its receipt into arm `B` with `γB`, the cluster and
  the binder's handed facts (`walHandedK`, `rk = 0`, `νk.x = x`). (WAL lead 17, 2026-12-13; ledger "W02's `hWh`: P1
  fails …", A and D) The lend is at the floor `γf`: at the hook `SdF γf`, the store's records `Bk γw γf νk` from the
  give into arm `B` and into the take-back `Qa` (the fresh handover's receipt), and the code's half of the WAL's state at
  the member's id (`walMetaEnc id cid`), so arm `B` records the lent WAL's metadata at it. (WAL lead 23) The take-back
  also keeps the lent token's persistent part `Kp γw h νk` and the handed mark at `h`'s metadata: the node's own WAL rows
  (`codeR_lend.law`'s `Rn`, which `freshSeamW.law` reads at the started node). -/
theorem codeR_lendR (lend : GName → WalH GF → IProp GF) (U : GName → IProp GF) [hUT : ∀ γ, Timeless (U γ)]
    (lentR : GName → WalH GF → WalNamesK GF → IProp GF) (Bk : GName → GName → WalNamesK GF → IProp GF)
    (SdF : GName → w64 → IProp GF) (γ : SrvRaft) (id : w64)
    (Nw : Namespace) (hHL : walHistLendS.law lend U lentR Bk γ id Nw) (hN : (↑raftLendN : CoPset) ⊆ ⊤ \ ↑Nw)
    (hSp : ∀ γw h νk, lentR γw h νk ⊢ lentR γw h νk ∗ □ (U γw -∗ False))
    -- (WAL lead 23, ledger "W02's `freshSeam.law`: the node's WAL rows carried from the give") a persistent part of
    -- the lent token, which the take-back keeps at the deposit `νk` and the lent WAL `h`
    (Kp : GName → WalH GF → WalNamesK GF → IProp GF) (hKp : ∀ γw h νk, lentR γw h νk ⊢ lentR γw h νk ∗ □ Kp γw h νk)
    (γB γK γw : GName) (h : WalH GF) (x : CrashNames) (γf : GName) (cid : w64) :
    ⊢ raftLendInv γ id γB γK U lentR Bk SdF γw x -∗ isCluster (GF := GF) γ.cl srvClusterN -∗ token (GF := GF) γB -∗
      lend γw h -∗ walAbsU (GF := GF) γw (1 : Qp).half (.made (walMetaEnc id cid) [] 0) -∗
      rnFreshLendK γ id h x (SdF γf) iprop(token (GF := GF) γB ∗ lend γw h ∗
        walAbsU (GF := GF) γw (1 : Qp).half (.made (walMetaEnc id cid) [] 0))
        (fun νk => iprop(□ (U γw -∗ False) ∗ □ Bk γw γf νk ∗ □ Kp γw h νk ∗ walHandedK νk γw h.md)) := by
  letI := srvStor (GF := GF) γ
  iintro #Hinv #Hcl HB Hl Hw
  iapply rnFreshLendK_ofS γ id h x (SdF γf) iprop(token (GF := GF) γB ∗ lend γw h ∗
    walAbsU (GF := GF) γw (1 : Qp).half (.made (walMetaEnc id cid) [] 0))
    (fun νk => iprop(□ (U γw -∗ False) ∗ □ Bk γw γf νk ∗ □ Kp γw h νk ∗ walHandedK νk γw h.md))
  · -- the read
    iintro !>
    iunfold rnLendReadS
    iintro ⟨HB, Hl, Hw⟩ Hnc
    iunfold raftLendInv at Hinv
    imod inv_acc raftLendN_cluster $$ Hinv with ⟨Hi, Hclose⟩
    icases Hi with (⟨Hrs, HU⟩ | Hb | Hc)
    · imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ (⊤ \ ↑srvClusterN) \ ↑raftLendN from
        Std.LawfulSet.empty_subset)) with Hmk
      imodintro
      iframe Hrs
      iintro Hrs
      imod Hmk
      imod Hclose $$ [Hrs HU] with -
      · inext; ileft; iframe Hrs HU
      imodintro
      iframe Hnc HB Hl Hw
    · ihave Hf : ▷ (False : IProp GF) $$ [Hb HB]
      · inext
        icases Hb with ⟨%νk, %h', -, HB2, -⟩
        iapply token_exclusive $$ HB HB2
      imod Hf
      iexfalso; iexact Hf
    · ihave Hf : ▷ (False : IProp GF) $$ [Hc Hnc]
      · inext
        icases Hc with ⟨Hcr, -⟩
        iapply notCrashed_crashed $$ Hnc Hcr
      imod Hf
      iexfalso; iexact Hf
  · -- the give
    iunfold rnLendGiveS
    iintro ⟨HB, Hl, Hw⟩ Hnc
    have hNw : (↑Nw : CoPset) ⊆ ⊤ \ ↑raftLendN := raftLend_subDiff CoPset.subseteq_top (fun p h1 h2 =>
      (Iris.Std.LawfulSet.mem_diff.1 (hN p h2)).2 h1)
    iunfold raftLendInv at Hinv
    imod inv_acc (show (↑raftLendN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨Hi, Hclose⟩
    icases Hi with (⟨Hrs, HU⟩ | Hb | Hc)
    · imod HU
      imod hHL γw h γf (⊤ \ ↑raftLendN) hNw $$ Hnc HU Hl with ⟨Hnc, Hhist, Hws, Hwc⟩
      -- (ruling (C)) the store's half and the code's agree; both go to the handed allocation
      ihave %hwe := walAbsU_agree γw _ _ _ _ $$ Hw Hws
      have hmd : walMetaEnc id cid = h.md := by injection hwe
      imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ (⊤ \ ↑raftLendN) \ ↑Nw from
        Std.LawfulSet.empty_subset)) with Hmk
      imodintro
      iframe Hnc Hrs Hhist
      iexists γw, walMetaEnc id cid
      iunfold walAbsU at Hw Hws
      rw [← hwe]
      iframe Hw Hws
      iintro %νk %hνk %hab #Hhd #Hd Hvw Htk Hst
      imod Hmk
      imod Hwc $$ %νk Htk Hst Hvw with ⟨HL, #HBk⟩
      icases (hSp γw h νk) $$ HL with ⟨HL, #HnU⟩
      icases (hKp γw h νk) $$ HL with ⟨HL, #HKp⟩
      imod Hclose $$ [HB HL] with -
      · inext; iright; ileft; iexists νk, h; iframe Hd HB HL Hcl
        isplitr
        · rw [← hmd]; iexact Hhd
        isplitr
        · ipureintro; exact ⟨hab.2, hνk.1⟩
        isplitr
        · iexists γf; iframe HBk; ipureintro; exact hνk.2.1
        ipureintro; exact ⟨cid, hmd.symm⟩
      imodintro
      isplitr
      · imodintro; iexact HnU
      isplitr
      · imodintro; iexact HBk
      isplitr
      · imodintro; iexact HKp
      rw [← hmd]; iexact Hhd
    · ihave Hf : ▷ (False : IProp GF) $$ [Hb HB]
      · inext
        icases Hb with ⟨%νk, %h', -, HB2, -⟩
        iapply token_exclusive $$ HB HB2
      imod Hf
      iexfalso; iexact Hf
    · ihave Hf : ▷ (False : IProp GF) $$ [Hc Hnc]
      · inext
        icases Hc with ⟨Hcr, -⟩
        iapply notCrashed_crashed $$ Hnc Hcr
      imod Hf
      iexfalso; iexact Hf
  · iframe HB Hl Hw

end lend

end Skel
end etcd_dist
end EtcdGrove
end Perennial
