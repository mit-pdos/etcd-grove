/- Lean-first (no Rocq counterpart).

**Milestone 1, raft's side of a first start** (etcd-grove-d4 hSC, group "facade", 2026-12-11; obligations row E9 and
realization constraint C1). These are the families `RH`, `PreR` and `CodeR L .fresh` of the realization, through a
**lender invariant** (`raftLendInv`), with:
* `StartNode`'s handover (`raftStartR`: `ImgR.raftStart.spec`'s body);
* its crash (`raftCrashPreR`: `FreshSpecs.raftCrashPre`'s body, in the `£ 2` form the lead agreed);
* the lend `newRaftNode` takes (`codeR_lendR`: `rnFreshLendK`, `InvNodeStart.lean:306`).

Go: `newRaftNode` (`bootstrap.go:670-694` at the fork pin) calls raft's `StartNode` (raft `node.go:271`), which reads
raft's durable state (the initial one: nothing is durable before the first `Ready` is `Save`d, `raft.go:276`). Only
later does it allocate the crash-aware durability (`rnDurInvK`), which takes the state and the created WAL's empty
history. A crash at any point before `EtcdServer.Start` (`server.go:531`; the raft loop that `Save`s starts there)
must give raft's initial state back.
* Before the allocation, the state is the lender's (arm `A`).
* After it, the lender keeps the durability's crash kit (arm `B`): the invariant, its crash token, the stop's token
  and the loop's half of the view at the fresh flag. `rnDurK_crash_freshS` (a copy of `rnDurK_crash_fresh`,
  `D/crash/MemberFirstFT.lean:41`) turns the kit into raft's initial state at a crash.
* Crashed (arm `C`).
The code's token `γB` refutes arm `B` before the give, and `notCrashed` refutes arm `C`. The crash's token `γK`
refutes arm `C`.

Why two credits: one strips the lender's later, the other `rnDurInvK`'s. `raftState` is not timeless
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
* `B`: after `newRaftNode`'s allocation, the durability's crash kit, with the code's token `γB` and the WAL's lent
  token `lentR γw` (the lead's crashRS contract, 2026-12-11: the WAL's history lend closes into it; the WAL realizes it
  as an exclusive token, which its lent crash core takes);
* `C`: crashed, with the crash's token `γK`. -/
def raftLendInv (γ : SrvRaft) (id : w64) (γB γK : GName) (U : GName → IProp GF) (lentR : GName → WalH GF → IProp GF)
    (γw : GName) : IProp GF :=
  letI := srvStor (GF := GF) γ
  inv raftLendN iprop(
    (raftState γ.cl id RaftState.init ∗ U γw) ∨
    (∃ (νk : WalNamesK GF) (h : WalH GF), rnDurInvK γ id νk h ∗ token (GF := GF) νk.tk ∗
      token (GF := GF) νk.ν.stop ∗ rnWalViewKF νk rnViewK0 true ∗ token (GF := GF) γB ∗ lentR γw h) ∨
    (crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) γK))

instance raftLendInv_persistent (γ : SrvRaft) (id : w64) (γB γK : GName) (U : GName → IProp GF)
    (lentR : GName → WalH GF → IProp GF) (γw : GName) :
    Persistent (raftLendInv (GF := GF) γ id γB γK U lentR γw) := by
  unfold raftLendInv; infer_instance

/-- **`StartNode`'s handover** (`ImgR.raftStart.spec`'s body; E9). Raft's initial state and the node's crash token
(`memberRaftU`) give three things:
* the lender, holding the state;
* the crash's part (the lender, the node's crash token, the token `γK`);
* the code's part (the lender, the token `γB`). -/
theorem raftStartR (γ : SrvRaft) (id : w64) (E : CoPset) (U : GName → IProp GF) (lentR : GName → WalH GF → IProp GF)
    (γw : GName) :
    ⊢ memberRaftU (GF := GF) γ.cl id ∗ U γw ={E}=∗ ∃ (γB γK : GName) (x : CrashNames),
      raftLendInv γ id γB γK U lentR γw ∗ nodeCrashTok γ.cl id x ∗ token (GF := GF) γK ∗ token (GF := GF) γB := by
  iintro ⟨Hr, HU⟩
  iunfold memberRaftU at Hr
  icases Hr with ⟨Hrs, %x, Htok⟩
  imod token_alloc (GF := GF) with ⟨%γB, HB⟩
  imod token_alloc (GF := GF) with ⟨%γK, HK⟩
  ihave Hinv : |={E}=> raftLendInv (GF := GF) γ id γB γK U lentR γw $$ [Hrs HU]
  · iunfold raftLendInv
    iapply inv_alloc
    inext
    ileft
    iframe Hrs HU
  imod Hinv with #Hinv
  imodintro
  iexists γB, γK, x
  iframe Hinv Htok HK HB

/-- **Raft's durability at a crash at the fresh flag** (a copy of `rnDurK_crash_fresh`,
`D/crash/MemberFirstFT.lean:41`, whose module is the slot overlay's): the invariant, one credit, `crashed`, the
durability's crash token and the stop's token, with the loop's half of the view at the fresh flag, give raft's initial
state, and the stop's token back (used only to refute the taken arm; the WAL's lent crash core takes it with the
invariant to read the body's empty history, the lead's crashRS contract of 2026-12-11). The invariant is closed at its
crashed side. -/
theorem rnDurK_crash_freshS (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (E : CoPset)
    (hE : ↑rnDurKN ⊆ E) :
    letI := srvStor (GF := GF) γn;
    ⊢ rnDurInvK γn id νk h -∗ £ 1 -∗ crashed -∗ token νk.tk -∗ token νk.ν.stop -∗
      rnWalViewKF νk rnViewK0 true ={E}=∗ raftState γn.cl id RaftState.init ∗ token νk.ν.stop ∗
        ghostVar νk.ν.view (1 : Qp).half (rnViewK0, true) := by
  letI := srvStor (GF := GF) γn
  iintro #Hinv Hlc #Hcr Htk Hst Hvw
  iunfold rnDurInvK at Hinv
  icases Hinv with ⟨-, #Hinv⟩
  imod inv_acc (E := E) hE $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  icases Hi with (Hb | ⟨Hst', -, -, -⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Hst Hst'
  iunfold rnDurBodyK at Hb
  icases Hb with ⟨%vk, %σ, %Hs, %n, %fv, Hv0, Hcm, Htn, Hr, %Hhh, #Hsc, #Hsy, #Hhc, #Hlb, #Hbr, %Hp, Hraft⟩
  iunfold rnWalViewKF at Hvw
  icases Hvw with ⟨Hv, -⟩
  icombine Hv Hv0 gives %Hag
  have hvk : rnViewK0 = vk := (Prod.mk.inj Hag.2).1
  have hfv : true = fv := (Prod.mk.inj Hag.2).2
  subst hfv
  obtain ⟨hHs, -⟩ := Hhh rfl
  subst hHs hvk
  icases Hraft with (⟨HrS, -⟩ | ⟨-, Htk'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htk Htk'
  imod Hclose $$ [Hv0 Hcm Htn Hr Htk] with -
  · inext; ileft; iunfold rnDurBodyK
    iexists rnViewK0, σ, [], n, true
    iframe Hv0 Hcm Htn Hr Hsc Hsy Hhc Hlb Hbr
    isplitr
    · ipureintro; exact Hhh
    isplitr
    · ipureintro; exact Hp
    iright; iframe Hcr Htk
  imodintro
  have e : durOf rnViewK0 = RaftState.init := rfl
  irevert HrS
  rw [e]
  iintro HrS
  iframe HrS Hst Hv

/-- **A first start's raft at a crash before `Start`** (`FreshSpecs.raftCrashPre`'s body, `£ 2` form; I-R). From the
lender and the crash's part, two credits, the cluster and `crashed`: raft's initial state (arm `A`'s, or out of the
durability by `rnDurK_crash_freshS` in arm `B`; the lender is closed crashed), the vacancy (`nodeCrash`), and in arm
`B` the WAL's lent token with the durability invariant and the stop's token (for the WAL's lent crash core, which reads
the body's empty history). -/
theorem raftCrashPreR (γ : SrvRaft) (id : w64) (γB γK : GName) (U : GName → IProp GF)
    (lentR : GName → WalH GF → IProp GF) (γw : GName) (x : CrashNames) :
    letI := srvStor (GF := GF) γ;
    ⊢ isCluster (GF := GF) γ.cl srvClusterN -∗ crashed (hC := hG.goose_localGS.goose_crashGS) -∗
      raftLendInv γ id γB γK U lentR γw -∗ nodeCrashTok γ.cl id x -∗ token (GF := GF) γK -∗ £ 2 ={⊤}=∗
      raftState γ.cl id RaftState.init ∗ nodeVacant γ.cl id ∗
      (U γw ∨ ∃ (νk : WalNamesK GF) (h : WalH GF), lentR γw h ∗ rnDurInvK γ id νk h ∗ token (GF := GF) νk.ν.stop ∗
        ghostVar νk.ν.view (1 : Qp).half (rnViewK0, true)) := by
  letI := srvStor (GF := GF) γ
  iintro #Hcl #Hcr #Hinv Htok HK Hlc
  imod nodeCrash γ.cl srvClusterN id x ⊤ CoPset.subseteq_top $$ Hcl Hcr Htok with Hvac
  icases (lc_split (n := 1) (m := 1)).1 $$ Hlc with ⟨Hl1, Hl2⟩
  iunfold raftLendInv at Hinv
  imod inv_acc (show (↑raftLendN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hl1 Hi with Hi
  icases Hi with (⟨Hrs, HU⟩ | ⟨%νk, %h, #Hd, Htk, Hst, Hvw, -, HL⟩ | ⟨-, HK2⟩)
  · imod Hclose $$ [HK] with -
    · inext; iright; iright; iframe Hcr HK
    imodintro
    iframe Hrs Hvac
    ileft; iexact HU
  · imod rnDurK_crash_freshS γ id νk h (⊤ \ ↑raftLendN) raftLendN_rnDurKN $$ Hd Hl2 Hcr Htk Hst Hvw with ⟨Hrs, Hst, Hv⟩
    imod Hclose $$ [HK] with -
    · inext; iright; iright; iframe Hcr HK
    imodintro
    iframe Hrs Hvac
    iright
    iexists νk, h
    iframe HL Hd Hst Hv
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
      ∀ νk : WalNamesK GF, ⌜νk.x = x ∧ νk.sd = sd ∧ νk.ν.h = h⌝ -∗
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
store (`E` to `E \ Nw`) and gives the history under a later; the allocated durability (persistent) closes it, and
the store hands the lent token `lentR γw` back. It takes `notCrashed` (and gives it back): the store's invariant has a
crashed arm (the WAL helper's finding, 2026-12-11, approved by the lead). -/
abbrev walHistLendS.law (lend : GName → WalH GF → IProp GF) (U : GName → IProp GF) (lentR : GName → WalH GF → IProp GF)
    (γ : SrvRaft) (id : w64) (Nw : Namespace) : Prop :=
  ∀ (γw : GName) (h : WalH GF) (E : CoPset), ↑Nw ⊆ E →
    letI := srvStor (GF := GF) γ;
    ⊢ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ U γw -∗ lend γw h ={E, E \ ↑Nw}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ▷ walHistH h [] true ∗
      ∀ νk : WalNamesK GF, ▷ rnDurInvK γ id νk h ={E \ ↑Nw, E}=∗ lentR γw h

/-- **The code's lend** (`codeR_lend.law`'s core, for G2's `newRaftNode` at `ln = some l`; constraint C1). The lender
with the code's token `γB` and the WAL's lend give `rnFreshLendK` at any arm `x` and snapshot hook `sd`, with
`Qr := token γB ∗ lend γw h` and `Qa := True`:
* the read: arm `A`'s state under its later, given back (arm `B` refuted by `γB`, arm `C` by `notCrashed`);
* the give: the WAL's history out (`hHL`), the state out of arm `A`, and the allocated durability's crash kit into arm
  `B` with `γB`. -/
theorem codeR_lendR (lend : GName → WalH GF → IProp GF) (U : GName → IProp GF) [hUT : ∀ γ, Timeless (U γ)]
    (lentR : GName → WalH GF → IProp GF) (γ : SrvRaft) (id : w64)
    (Nw : Namespace) (hHL : walHistLendS.law lend U lentR γ id Nw) (hN : (↑raftLendN : CoPset) ⊆ ⊤ \ ↑Nw)
    (γB γK γw : GName) (h : WalH GF) (x : CrashNames) (sd : w64 → IProp GF) :
    ⊢ raftLendInv γ id γB γK U lentR γw -∗ token (GF := GF) γB -∗ lend γw h -∗
      rnFreshLendK γ id h x sd iprop(token (GF := GF) γB ∗ lend γw h) (fun _ => iprop(True)) := by
  letI := srvStor (GF := GF) γ
  iintro #Hinv HB Hl
  iapply rnFreshLendK_ofS γ id h x sd iprop(token (GF := GF) γB ∗ lend γw h) (fun _ => iprop(True))
  · -- the read
    iintro !>
    iunfold rnLendReadS
    iintro ⟨HB, Hl⟩ Hnc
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
      iframe Hnc HB Hl
    · ihave Hf : ▷ (False : IProp GF) $$ [Hb HB]
      · inext
        icases Hb with ⟨%νk, %h', -, -, -, -, HB2, -⟩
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
    iintro ⟨HB, Hl⟩ Hnc
    have hNw : (↑Nw : CoPset) ⊆ ⊤ \ ↑raftLendN := raftLend_subDiff CoPset.subseteq_top (fun p h1 h2 =>
      (Iris.Std.LawfulSet.mem_diff.1 (hN p h2)).2 h1)
    iunfold raftLendInv at Hinv
    imod inv_acc (show (↑raftLendN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨Hi, Hclose⟩
    icases Hi with (⟨Hrs, HU⟩ | Hb | Hc)
    · imod HU
      imod hHL γw h (⊤ \ ↑raftLendN) hNw $$ Hnc HU Hl with ⟨Hnc, Hhist, Hwc⟩
      imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ (⊤ \ ↑raftLendN) \ ↑Nw from
        Std.LawfulSet.empty_subset)) with Hmk
      imodintro
      iframe Hnc Hrs Hhist
      iintro %νk %hνk #Hd Hvw Htk Hst
      imod Hmk
      imod Hwc $$ %νk [] with HL
      · inext; iexact Hd
      imod Hclose $$ [Hd Hvw Htk Hst HB HL] with -
      · inext; iright; ileft; iexists νk, h; iframe Hd Hvw Htk Hst HB HL
      imodintro
      itrivial
    · ihave Hf : ▷ (False : IProp GF) $$ [Hb HB]
      · inext
        icases Hb with ⟨%νk, %h', -, -, -, -, HB2, -⟩
        iapply token_exclusive $$ HB HB2
      imod Hf
      iexfalso; iexact Hf
    · ihave Hf : ▷ (False : IProp GF) $$ [Hc Hnc]
      · inext
        icases Hc with ⟨Hcr, -⟩
        iapply notCrashed_crashed $$ Hnc Hcr
      imod Hf
      iexfalso; iexact Hf
  · iframe HB Hl

end lend

end Skel
end etcd_dist
end EtcdGrove
end Perennial
