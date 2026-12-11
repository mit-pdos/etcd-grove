/- Lean-first (no Rocq counterpart). (Adapted to `robust-4b`'s `γhw2` and P7 from `d4-hsc-lend` `22a74a1e61`.)

**The lent first start of raft's node over the component custody** (hSC, `newRaftNode` at `ln = some l`,
`bootstrap.go:647` at the etcd fork `94728676f`). `bootstrappedRaft.newRaftNode.spec` at a lent first start takes the
lend `rnFreshLendK` (`InvNodeStart.lean`): `StartNode`'s atomic read of raft's state at `init`, then the allocation's
update (raft's state and the WAL's empty history out, the crash-aware durability in, for the lender's `Qa`).

* **The generic lend** (`rnLendRead`, `rnLendGive`, `rnFreshLendK_of`): a lender whose read is an accessor (raft's
  state at `init` under a later, given back unchanged at abort and commit alike) and whose second part is the lend's
  own builds `rnFreshLendK` with `Qr` its own resources (the read changes nothing, so it hands them on whole).
* **Its instance at the component lender** (`compLend`): the member invariant `memberInvR (compX …)` (raft's state
  in its not-born arm, `compX.unborn`), the run's keep slot `s0SrvK … n` at arm (iii′) (finding 9 (a)'s receipt
  `n.γrl`, whole and `false`), and the WAL store (its lifecycle half refutes a born member invariant; it takes the
  slot's half of the not-born mark back at `newRaftNode`, as `compWalLifeU` says). The allocation's write: the
  receipt set `true`, a half into each of `compX.unborn` and the slot's arm (i), whose other rows are arm (iii′)'s
  (`walHdlS`, `srvWalKeep`, the arm's crash token) and the allocation's (`rnDurInvK`, its two tokens). The caller gets
  back the loop's half of the view (`rnWalViewKF … rnViewK0 true`) and its phase witness.
* **The phase witness** (`s0At3.law`, proved at code's half `s0PhL` by `s0_at3`): code must know the slot is at arm
  (iii′) at the lend's arm `x` and handle `h`. S0's slot had no such witness (D7, #92 7606781355): its arms (i) and
  (iii′) share every exclusive resource code could hold before `newRaftNode`. (#92 7607355847, P7) The slot now keeps
  a phase with code's half (`S0Witness.lean`); the lend consumes code's half at `.fresh x` and gives it back at
  `.raft` (`s0SW'`, the custody's `run` writer).
* **P7's providers at a first start**: `s0SW_fresh` (the custody's writer at the fresh phase) and `s0_btfSlotAcc`
  (`bootFirstS`'s slot accessor at `Create`'s end, P2).
* **The snapshot map** (`compX_takeSnapMap`): `compX.unborn`'s `ghostMapAuth γd 1 ∅` out, `dataPin g.γps γk` in its
  place, at the step that sets the snapshot directory's pin (both unset halves `dataPinNone`: they refute an earlier
  take, which `dataPin`, persistent, cannot), with code's half of the WAL store's state at a fresh phase refuting a born
  member. The crash then gets the authority from the data body (`dataUnbornOut`), so the taker must put it there.

Defs tier: definitions and lemmas (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.S0Witness
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvNodeStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFCreateC

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs WalFresh WalMeta walStore walStoreN walRepR)

/-! ## Masks -/

theorem lend_subDiff {A E M : CoPset} (h1 : A ⊆ E) (h2 : ∀ p, p ∈ A → p ∈ M → False) : A ⊆ E \ M := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨h1 p hp, fun hm => h2 p hp hm⟩

theorem lend_nrootDisj (a b : String) (h : a ≠ b) :
    ∀ p, p ∈ (↑(nroot.@a) : CoPset) → p ∈ (↑(nroot.@b) : CoPset) → False :=
  fun p h1 h2 => ndot_ne_disjoint nroot h p ⟨h1, h2⟩

theorem lend_nrootDisjCluster (a : String) (h : a ≠ "raft_commit") :
    ∀ p, p ∈ (↑(nroot.@a) : CoPset) → p ∈ (↑srvClusterN : CoPset) → False := by
  intro p h1 h2
  have h3 := srvClusterN_sub p h2
  unfold srvRaftN at h3
  exact ndot_ne_disjoint nroot h p ⟨h1, h3⟩

theorem lendMask_memberRead : (↑memberN : CoPset) ⊆ ⊤ \ ↑srvClusterN :=
  lend_subDiff CoPset.subseteq_top (lend_nrootDisjCluster "etcdMemberPhase" (by decide))

theorem lendMask_slotRead : (↑s0SlotN : CoPset) ⊆ (⊤ \ ↑srvClusterN) \ ↑memberN :=
  lend_subDiff (lend_subDiff CoPset.subseteq_top (lend_nrootDisjCluster "etcdS0Slot" (by decide)))
    (lend_nrootDisj "etcdS0Slot" "etcdMemberPhase" (by decide))

theorem lendMask_storeRead : (↑walStoreN : CoPset) ⊆ ((⊤ \ ↑srvClusterN) \ ↑memberN) \ ↑s0SlotN :=
  lend_subDiff (lend_subDiff (lend_subDiff CoPset.subseteq_top
      (lend_nrootDisjCluster "robustWalStore" (by decide)))
    (lend_nrootDisj "robustWalStore" "etcdMemberPhase" (by decide)))
    (lend_nrootDisj "robustWalStore" "etcdS0Slot" (by decide))

theorem lendMask_memberGive : (↑memberN : CoPset) ⊆ ⊤ \ ↑s0SlotN :=
  lend_subDiff CoPset.subseteq_top (lend_nrootDisj "etcdMemberPhase" "etcdS0Slot" (by decide))

theorem lendMask_storeGive : (↑walStoreN : CoPset) ⊆ (⊤ \ ↑s0SlotN) \ ↑memberN :=
  lend_subDiff (lend_subDiff CoPset.subseteq_top (lend_nrootDisj "robustWalStore" "etcdS0Slot" (by decide)))
    (lend_nrootDisj "robustWalStore" "etcdMemberPhase" (by decide))

theorem lendMask_storeMember (E : CoPset) (hE : (↑walStoreN : CoPset) ⊆ E) :
    (↑walStoreN : CoPset) ⊆ E \ ↑memberN :=
  lend_subDiff hE (lend_nrootDisj "robustWalStore" "etcdMemberPhase" (by decide))

section pureW
variable [GooseExts]

/-- A WAL state at a fresh phase is not born (`fresh?` is `none` on every born state). -/
theorem lend_walAbs_fresh_not_born {w : WalAbs} {k : WalFresh} (hk : w.fresh? = some k) : ¬ w.born := by
  cases w with
  | none => simp [WalAbs.born]
  | made md H m =>
    rintro ⟨c, hc, -⟩
    cases H with
    | nil => simp at hc
    | cons c0 H =>
      cases m with
      | zero => simp at hc
      | succ m => simp [WalAbs.fresh?] at hk

end pureW

section tl
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]

instance walSaved_timeless (γw : GName) (md : WalMeta) :
    Timeless (Perennial.EtcdGrove.Robust.walSaved (GF := GF) γw md) := by
  unfold Perennial.EtcdGrove.Robust.walSaved; infer_instance

end tl

/-! ## The generic lend -/

section gen
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The lender's read** (`rnFreshLendK`'s first part, as an accessor): from its resources `Rd` and `notCrashed`, raft's
durable state at `init` under a later, at the AU's mask; given back (later or not: the AU's abort returns it under one),
the lender closes with `Rd` and `notCrashed` unchanged. The read moves nothing, so the commit's `Qr` is `Rd` itself. -/
def rnLendRead (γr : SrvRaft) (id : w64) (Rd : IProp GF) : IProp GF :=
  letI := srvStor (GF := GF) γr
  iprop(Rd -∗ notCrashed -∗ |={⊤ \ ↑srvClusterN, ∅}=> ▷ raftState γr.cl id RaftState.init ∗
    (▷ raftState γr.cl id RaftState.init ={∅, ⊤ \ ↑srvClusterN}=∗ notCrashed ∗ Rd))

/-- **The lender's give** (`rnFreshLendK`'s second part at `Qr := Rd`): raft's state and the WAL's empty history out,
the allocated durability in, for `Qa`. -/
def rnLendGive (γr : SrvRaft) (id : w64) (h : WalH GF) (x : CrashNames) (sd : w64 → IProp GF) (Rd : IProp GF)
    (Qa : WalNamesK GF → IProp GF) : IProp GF :=
  letI := srvStor (GF := GF) γr
  iprop(Rd -∗ |NC={⊤, ∅}=> ▷ raftState γr.cl id RaftState.init ∗ ▷ walHistH h [] true ∗
      ∀ νk : WalNamesK GF, ⌜νk.x = x ∧ νk.sd = sd ∧ νk.ν.h = h⌝ -∗
        rnDurInvK γr id νk h -∗ rnWalViewKF νk rnViewK0 true -∗ token νk.tk -∗ token νk.ν.stop ={∅, ⊤}=∗ Qa νk)

/-- **The generic lend**: a persistent read accessor and a give make `rnFreshLendK`, its `Qr` the lender's resources. -/
theorem rnFreshLendK_of (γr : SrvRaft) (id : w64) (h : WalH GF) (x : CrashNames) (sd : w64 → IProp GF)
    (Rd : IProp GF) (Qa : WalNamesK GF → IProp GF) :
    ⊢ □ rnLendRead γr id Rd -∗ rnLendGive γr id h x sd Rd Qa -∗ Rd -∗ rnFreshLendK γr id h x sd Rd Qa := by
  iintro #Hrd Hgv Hr
  iunfold rnFreshLendK
  isplitl [Hr]
  · iintro Hnc
    iauintro
    unfold atomic_acc
    iunfold rnLendRead at Hrd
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
  · iunfold rnLendGive at Hgv
    iexact Hgv

end gen

/-! ## The component lender -/

section comp

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- (#92 7607355847, P7) **Code's phase witness at `newRaftNode`'s lend**: code's half of the slot's phase at the fresh
phase's arm `x` (`s0SW`'s fresh form, its creation token given to the slot at `Create`'s end, `s0_btfSlotAcc`), and
`Create`'s shot at the handle `h` (`walCreatedS`'s `walHdlS`, persistent). -/
def s0PhL (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) (x : CrashNames) (h : WalH etcdDistGF) :
    IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.fresh x) ∗ Perennial.EtcdGrove.Robust.walHdlS n.γhw h)

instance s0PhL_timeless (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) (x : CrashNames)
    (h : WalH etcdDistGF) : Timeless (s0PhL L n x h) := by
  unfold s0PhL; infer_instance

/-- **Code's phase witness: the slot is at arm (iii′), at the arm `x` and the handle `h`** (a law on `Ph`, proved at
`s0PhL` by `s0_at3`). (#92 7607355847, P7) Over the slot's content `s0Body` (was: over the crash's arms `s0Arms`,
which carry no phase): it also gives the slot's half of the phase and the creation token, which the lend's write
needs to move the phase to `.raft`. -/
abbrev s0At3.law (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (x : CrashNames) (h : WalH etcdDistGF)
    (Ph : IProp etcdDistGF) : Prop :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  Ph ∗ s0Body C id walA L N n ⊢
    Ph ∗ token (GF := etcdDistGF) (s0CrN n.γs) ∗ ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.fresh x) ∗
      s0Arm3 C id L n x h

/-- (#92 7607355847, P7) **`s0At3.law` at code's half** (`s0PhL`, at a handle of the area `n.a`): the phases agree at
`.fresh x`; arm (iii) is refuted by `Create`'s shot against its quarter of the unshot handle (`walHdl_QS`); arm
(iii′)'s handle is `h` (`walHdl_SS`). -/
theorem s0_at3 (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (x : CrashNames) (h : WalH etcdDistGF)
    (hh : h.toWalA = n.a) :
    s0At3.law C id walA L N n x h (s0PhL L n x h) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  unfold s0At3.law s0PhL s0Body
  iintro ⟨⟨Hph, #Hs⟩, (⟨%x', Hp', Ha⟩ | ⟨Htk, %ph, Hp', Ha⟩)⟩
  · unfold s0ArmU
    icases Ha with ⟨-, Hq, -⟩
    iexfalso
    iapply Perennial.EtcdGrove.Robust.walHdl_QS n.γhw h $$ [Hq]
    iframe Hq Hs
  · icases ghostVar_agree (s0PhN n.γs) _ _ _ _ $$ Hph Hp' with %he
    subst he
    unfold s0ArmAt s0Arm3 compArmCreated
    icases Ha with ⟨%h', Hct, ⟨%ha', #Hs', Hq2, Hwk, Hhist⟩, Hub, Hrl⟩
    ihave %e := Perennial.EtcdGrove.Robust.walHdl_SS n.γhw h h' (by rw [hh, ha']) $$ []
    · iframe Hs Hs'
    subst e
    iframe Hph Hs Htk Hp' Hct Hq2 Hwk Hhist Hub Hrl
    ipureintro; exact ha'

/-- **The content at arm (iii′)**, the creation token the slot's (`s0At3.law`'s output, put back). -/
theorem s0Body_of3 (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (x : CrashNames) (h : WalH etcdDistGF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    token (GF := etcdDistGF) (s0CrN n.γs) ∗ ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.fresh x) ∗
      s0Arm3 C id L n x h ⊢ s0Body C id walA L N n := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨Htk, Hp, Ha⟩
  unfold s0Body
  iright
  iframe Htk
  iexists S0Ph.fresh x
  iframe Hp
  unfold s0ArmAt
  iexists h
  iexact Ha

/-- **The WAL store refutes a born member** while the slot holds its half of the not-born mark: the store's lifecycle
half is its not-born arm (its born arm's `walBornG` against the half), whose `walFresh` half refutes `walSaved`. -/
theorem compStore_notBorn (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) (γwf γtw : GName) (md : WalMeta)
    (E : CoPset) (hE : (↑walStoreN : CoPset) ⊆ E) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w ∗
          compWalLife γwf n.γbn n.γpn n.g.γwt w)) (token (GF := etcdDistGF) γtw) -∗
      notCrashed -∗ Perennial.EtcdGrove.Robust.walUnbornH n.γbn -∗ Perennial.EtcdGrove.Robust.walSaved γwf md ={E}=∗
      False := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hws Hnc Hub #Hsv
  iunfold walStore at Hws
  imod inv_acc hE $$ Hws with ⟨Hi, -⟩
  imod Hi with Hi
  icases Hi with (⟨%w, -, -, Hlife⟩ | ⟨Hcr, -⟩)
  · iunfold compWalLife at Hlife
    icases Hlife with (Hu | ⟨%md', -, -, #Hbg⟩)
    · iunfold compWalLifeU at Hu
      icases Hu with ⟨%k, -, Hwf, -⟩
      unfold Perennial.EtcdGrove.Robust.walFresh Perennial.EtcdGrove.Robust.walSaved
      icases dghostVar_agree γwf _ _ _ _ $$ Hwf Hsv with %hh
      cases hh
    · iexfalso
      iapply Perennial.EtcdGrove.Robust.walBornG_unbornH n.γbn
      iframe Hbg Hub
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

/-- **The WAL store refutes a born member** at code's half of its state at a fresh phase (`walRWF`'s, or the open
arm's after `Create`): the store's lifecycle half at that state is its not-born arm. -/
theorem compStore_notBornW (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) (γwf γtw : GName) (md : WalMeta)
    (w : WalAbs) (k : WalFresh) (hk : w.fresh? = some k) (E : CoPset) (hE : (↑walStoreN : CoPset) ⊆ E) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w ∗
          compWalLife γwf n.γbn n.γpn n.g.γwt w)) (token (GF := etcdDistGF) γtw) -∗
      notCrashed -∗ ghostVar n.γw (1 : Qp).half w -∗ Perennial.EtcdGrove.Robust.walSaved γwf md ={E}=∗ False := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hws Hnc Hγ #Hsv
  iunfold walStore at Hws
  imod inv_acc hE $$ Hws with ⟨Hi, -⟩
  imod Hi with Hi
  icases Hi with (⟨%w', Hγ', -, Hlife⟩ | ⟨Hcr, -⟩)
  · icases ghostVar_agree n.γw _ _ _ _ $$ Hγ Hγ' with %hw
    subst hw
    iunfold compWalLife at Hlife
    icases Hlife with (Hu | ⟨%md', %hb, -, -⟩)
    · iunfold compWalLifeU at Hu
      icases Hu with ⟨%k', -, Hwf, -⟩
      unfold Perennial.EtcdGrove.Robust.walFresh Perennial.EtcdGrove.Robust.walSaved
      icases dghostVar_agree γwf _ _ _ _ $$ Hwf Hsv with %hh
      cases hh
    · exact absurd hb (lend_walAbs_fresh_not_born hk)
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

/-- **The slot's half of the not-born mark back to the WAL store** (at `newRaftNode`, before raft's first `Save`:
`compWalLifeU`'s second half the store's again, so that `walFresh_pend`/`walFresh_birth` find the mark whole). -/
theorem compStore_giveUnborn (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) (γwf γtw : GName) (E : CoPset)
    (hE : (↑walStoreN : CoPset) ⊆ E) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w ∗
          compWalLife γwf n.γbn n.γpn n.g.γwt w)) (token (GF := etcdDistGF) γtw) -∗
      notCrashed -∗ Perennial.EtcdGrove.Robust.walUnbornH n.γbn ={E}=∗ notCrashed := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hws Hnc Hub
  iunfold walStore at Hws
  imod inv_acc hE $$ Hws with ⟨Hi, Hcl⟩
  imod Hi with Hi
  icases Hi with (⟨%w, Hγ, Hrep, Hlife⟩ | ⟨Hcr, -⟩)
  · iunfold compWalLife at Hlife
    icases Hlife with (Hu | ⟨%md', -, -, #Hbg⟩)
    · iunfold compWalLifeU at Hu
      icases Hu with ⟨%k, %hk, Hwf, Hun, Hpk⟩
      iunfold compUnbornK at Hun
      icases Hun with ⟨Hu1, -⟩
      imod Hcl $$ [Hγ Hrep Hwf Hu1 Hub Hpk] with -
      · inext
        ileft
        iexists w
        isplitl [Hγ]
        · iexact Hγ
        isplitl [Hrep]
        · iexact Hrep
        iunfold compWalLife
        ileft
        iunfold compWalLifeU
        iexists k
        isplitr
        · ipureintro; exact hk
        isplitl [Hwf]
        · iexact Hwf
        isplitl [Hu1 Hub]
        · iunfold compUnbornK
          isplitl [Hu1]
          · iexact Hu1
          · ileft; iexact Hub
        · iexact Hpk
      imodintro
      iexact Hnc
    · iexfalso
      iapply Perennial.EtcdGrove.Robust.walBornG_unbornH n.γbn
      iframe Hbg Hub
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

/-- **The component lender's read** (`StartNode`'s, `bootstrap.go:654`): the member invariant opened (raft's state in
its not-born arm: the born arm refuted by the WAL store at the slot's not-born half, the crashed arm by `notCrashed`,
the lent form by the slot's receipt, whole and `false` at arm (iii′)); the slot read and closed unchanged; the member
invariant closed with the state given back. No credit: the laters are kept or stripped off timeless rows.
(#92 7607355847, P7) At code's phase witness `s0PhL` (`s0_at3`), handed on unchanged. -/
theorem compLendRead (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (Cc : Perennial.EtcdGrove.Robust.CoupleCtx)
    (KBn KBs : IProp etcdDistGF) (γtm γtw : GName) (γr : SrvRaft) (x : CrashNames) (h : WalH etcdDistGF)
    (hγ : γr.cl = C.γ.cl) (hh : h.toWalA = n.a) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗
      memberInvR (compX C id N.c n.g n.γrl) Cc KBn KBs N.γwf N.c.γf γtm n.γnm n.γhw n.γds -∗
      walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w ∗
          compWalLife N.γwf n.γbn n.γpn n.g.γwt w)) (token (GF := etcdDistGF) γtw) -∗
      □ rnLendRead γr id (s0PhL L n x h) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hsl #Hmi #Hws
  imodintro
  iunfold rnLendRead
  iintro Hph Hnc
  unfold memberInvR compX s0SrvK
  dsimp only
  imod inv_acc lendMask_memberRead $$ Hmi with ⟨Hm, Hclm⟩
  imod inv_acc lendMask_slotRead $$ Hsl with ⟨Hs, Hcls⟩
  icases Hs with (⟨Hlc, Hs⟩ | ⟨>Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  ihave Hs : iprop(▷ (s0PhL L n x h ∗ token (GF := etcdDistGF) (s0CrN n.γs) ∗
      ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.fresh x) ∗ s0Arm3 C id L n x h)) $$ [Hph Hs]
  · inext
    iapply s0_at3 C id walA L N n x h hh
    iframe Hph Hs
  icases Hs with ⟨>Hph, Hc, Hp, Ha⟩
  unfold s0Arm3
  icases Ha with ⟨Htk, Hcrt, >Hub, >Hrl⟩
  icases Hm with (Hm | Hm | ⟨>Hcr, -⟩)
  · -- not born: raft's state, or the receipt's lent half (refuted)
    imod later_exists_except0 $$ Hm with ⟨%k, Hm⟩
    imod later_exists_except0 $$ Hm with ⟨%b, Hm⟩
    imod later_exists_except0 $$ Hm with ⟨%s, Hm⟩
    icases Hm with ⟨Hwf, Hdf, Hpo, Hrs, Hti, Hpc, Hr, Hmap⟩
    icases Hr with (Hr | >Hl)
    · imod Hcls $$ [Hlc Hc Hp Htk Hcrt Hub Hrl] with -
      · inext
        ileft
        isplitl [Hlc]
        · iexact Hlc
        iapply s0Body_of3 C id walA L N n x h
        iframe Hc Hp
        unfold s0Arm3
        iframe Htk Hcrt Hub Hrl
      iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑srvClusterN) \ ↑memberN from
        Iris.Std.LawfulSet.empty_subset)
      iintro Hclm0
      rw [hγ]
      iframe Hr
      iintro Hr
      imod Hclm0 with -
      imod Hclm $$ [Hwf Hdf Hpo Hrs Hti Hpc Hr Hmap] with -
      · inext
        ileft
        iexists k, b, s
        isplitl [Hwf]
        · iexact Hwf
        isplitl [Hdf]
        · iexact Hdf
        isplitl [Hpo]
        · iexact Hpo
        isplitl [Hrs]
        · iexact Hrs
        isplitl [Hti]
        · iexact Hti
        isplitl [Hpc]
        · iexact Hpc
        isplitl [Hr]
        · ileft; iexact Hr
        · iexact Hmap
      imodintro
      iframe Hnc Hph
    · iexfalso
      iapply compX_receipt_lent n.γrl
      iframe Hrl Hl
  · -- born: refuted by the WAL store at the slot's not-born half
    imod later_exists_except0 $$ Hm with ⟨%md, Hm⟩
    icases Hm with ⟨>#Hsv, -⟩
    imod compStore_notBorn L n N.γwf γtw md _ lendMask_storeRead $$ Hws Hnc Hub Hsv with %hF
    exact hF.elim
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

/-- **The component lender's give** (the allocation's step, `bootstrap.go:656`): the slot opened at arm (iii′) (its
`walHdlS`, `srvWalKeep`, the arm's crash token, `Create`'s history `walHistH h [] true` and its not-born half and
receipt), the member invariant opened at its not-born arm with raft's state; the receipt set `true`, a half into
`compX.unborn` in place of the state (the member invariant closed), the not-born half back to the WAL store; raft's
state and the history out; given the durability's names, the slot closed at arm (i), not born (the receipt's other
half), with `srvDurKeep` from the allocation's invariant and tokens and the arm's crash token (`νk.x = x`).
(#92 7607355847, P7) The phase moves from `.fresh x` to `.raft` with both halves: code's comes back as the custody's
`run` writer `s0SW'`. -/
theorem compLendGive (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (Cc : Perennial.EtcdGrove.Robust.CoupleCtx)
    (KBn KBs : IProp etcdDistGF) (γtm γtw : GName) (γr : SrvRaft) (x : CrashNames) (h : WalH etcdDistGF)
    (sd : w64 → IProp etcdDistGF) (hγ : γr.cl = C.γ.cl) (hwa : walA L n.a) (hh : h.toWalA = n.a)
    (hγs : γr.snapLoc id = C.γ.snapLoc id) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗
      memberInvR (compX C id N.c n.g n.γrl) Cc KBn KBs N.γwf N.c.γf γtm n.γnm n.γhw n.γds -∗
      walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w ∗
          compWalLife N.γwf n.γbn n.γpn n.g.γwt w)) (token (GF := etcdDistGF) γtw) -∗
      rnLendGive γr id h x sd (s0PhL L n x h)
        (fun νk => iprop(rnWalViewKF νk rnViewK0 true ∗ s0SW' C id walA L n.γs)) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hsl #Hmi #Hws
  iunfold rnLendGive
  iintro Hph Hnc
  unfold memberInvR compX s0SrvK
  dsimp only
  imod inv_acc CoPset.subseteq_top $$ Hsl with ⟨Hs, Hcls⟩
  icases Hs with (⟨Hlc, Hs⟩ | ⟨>Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  ihave Hs : iprop(▷ (s0PhL L n x h ∗ token (GF := etcdDistGF) (s0CrN n.γs) ∗
      ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.fresh x) ∗ s0Arm3 C id L n x h)) $$ [Hph Hs]
  · inext
    iapply s0_at3 C id walA L N n x h hh
    iframe Hph Hs
  icases Hs with ⟨>Hph, Hc, >Hp, Ha⟩
  unfold s0PhL
  icases Hph with ⟨Hph, -⟩
  unfold s0Arm3 compArmCreated
  icases Ha with ⟨Htk, ⟨>%ha, >#Hhs, Hq2, Hwk, Hhist⟩, >Hub, >Hrl⟩
  imod inv_acc lendMask_memberGive $$ Hmi with ⟨Hm, Hclm⟩
  icases Hm with (Hm | Hm | ⟨>Hcr, -⟩)
  · -- not born: raft's state (the lent form refuted by the receipt)
    imod later_exists_except0 $$ Hm with ⟨%k, Hm⟩
    imod later_exists_except0 $$ Hm with ⟨%b, Hm⟩
    imod later_exists_except0 $$ Hm with ⟨%s, Hm⟩
    icases Hm with ⟨Hwf, Hdf, Hpo, Hrs, Hti, Hpc, Hr, Hmap⟩
    icases Hr with (Hr | >Hl)
    · imod compStore_giveUnborn L n N.γwf γtw _ lendMask_storeGive $$ Hws Hnc Hub with Hnc
      imod ghostVar_update true n.γrl false $$ Hrl with Hrl
      icases (ghostVar_split_half (GF := etcdDistGF) n.γrl (1 : Qp) true).1 $$ Hrl with ⟨Hr1, Hr2⟩
      imod ghostVar_update_halves S0Ph.raft (s0PhN n.γs) _ _ $$ Hph Hp with ⟨Hph, Hp⟩
      imod Hclm $$ [Hwf Hdf Hpo Hrs Hti Hpc Hr1 Hmap] with -
      · inext
        ileft
        iexists k, b, s
        isplitl [Hwf]
        · iexact Hwf
        isplitl [Hdf]
        · iexact Hdf
        isplitl [Hpo]
        · iexact Hpo
        isplitl [Hrs]
        · iexact Hrs
        isplitl [Hti]
        · iexact Hti
        isplitl [Hpc]
        · iexact Hpc
        isplitl [Hr1]
        · iright; iexact Hr1
        · iexact Hmap
      iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑s0SlotN from Iris.Std.LawfulSet.empty_subset)
      iintro Hclm0
      iframe Hnc
      rw [hγ]
      iframe Hr Hhist
      iintro %νk %Hνk #Hdur Hwv Htk' Hstop
      imod Hclm0 with -
      imod Hcls $$ [Hlc Hc Hp Htk Hq2 Hwk Hr2 Htk' Hstop] with -
      · inext
        ileft
        isplitl [Hlc]
        · iexact Hlc
        unfold s0Body
        iright
        iframe Hc
        iexists S0Ph.raft
        iframe Hp
        unfold s0ArmAt s0Arm1
        iexists γr, νk, h
        isplitr
        · ipureintro
          refine ⟨hγ, hγs, ?_⟩
          rw [ha]; exact hwa
        isplitr
        · ipureintro; exact ha
        isplitl [Hq2]
        · iapply Perennial.EtcdGrove.Robust.walHdlCur_first
          iframe Hhs Hq2
        isplitl [Htk Htk' Hstop]
        · iunfold srvDurKeep
          isplitr
          · iexact Hdur
          isplitl [Htk']
          · iexact Htk'
          isplitl [Htk]
          · rw [hγ, Hνk.1]; iexact Htk
          · iexact Hstop
        isplitl [Hwk]
        · iexact Hwk
        iright; iframe Hhs Hr2
      imodintro
      iframe Hwv
      unfold s0SW'
      iexact Hph
    · iexfalso
      iapply compX_receipt_lent n.γrl
      iframe Hrl Hl
  · -- born: refuted by the WAL store at the slot's not-born half
    imod later_exists_except0 $$ Hm with ⟨%md, Hm⟩
    icases Hm with ⟨>#Hsv, -⟩
    imod compStore_notBorn L n N.γwf γtw md _ lendMask_storeGive $$ Hws Hnc Hub Hsv with %hF
    exact hF.elim
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

/-- **The component lend** (`bootstrappedRaft.newRaftNode.spec`'s `ln = some (compRNLend L n x h)`): `Qr` code's phase
witness `s0PhL`, `Qa νk` the loop's half of the view at `rnViewK0` and fresh (what `rnStartOwn`'s `rnLoopTokPreK`
lacks) and (P7) code's half of the phase at `.raft`, the custody's `run` writer `s0SW'`. -/
def compRNLend (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) (x : CrashNames) (h : WalH etcdDistGF) :
    RNLend etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  ⟨x, s0PhL L n x h, fun νk => iprop(rnWalViewKF νk rnViewK0 true ∗ s0SW' C id walA L n.γs)⟩

/-- **The lend at the component lender** (deliverable 2): the slot `s0SrvK … n` at arm (iii′), the member invariant
at the not-born arm and the WAL store, all at the custody's names `n` (what P1 gives code), make `rnFreshLendK` at
the arm `x` and `Create`'s handle `h`. Premises: `γr.cl = C.γ.cl` (raft's names the member's), `walA L n.a`
(`compKeep`'s pure facts), `h.toWalA = n.a` (`Create`'s handle is the area's). (#92 7607355847, P7) It consumes
code's phase witness `s0PhL L n x h` (in place of a `Ph` with `s0At3.law`, now proved: `s0_at3`) and gives back code's
half at `.raft` (`s0SW' … n.γs`, what the custody's `run` holds). -/
theorem compLend (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (Cc : Perennial.EtcdGrove.Robust.CoupleCtx)
    (KBn KBs : IProp etcdDistGF) (γtm γtw : GName) (γr : SrvRaft) (x : CrashNames) (h : WalH etcdDistGF)
    (sd : w64 → IProp etcdDistGF) (hγ : γr.cl = C.γ.cl) (hwa : walA L n.a) (hh : h.toWalA = n.a)
    (hγs : γr.snapLoc id = C.γ.snapLoc id) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗
      memberInvR (compX C id N.c n.g n.γrl) Cc KBn KBs N.γwf N.c.γf γtm n.γnm n.γhw n.γds -∗
      walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w ∗
          compWalLife N.γwf n.γbn n.γpn n.g.γwt w)) (token (GF := etcdDistGF) γtw) -∗
      s0PhL L n x h -∗
      rnFreshLendK γr id h x sd (s0PhL L n x h)
        (fun νk => iprop(rnWalViewKF νk rnViewK0 true ∗ s0SW' C id walA L n.γs)) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hsl #Hmi #Hws Hph
  ihave #Hrd := compLendRead C id walA L N n Cc KBn KBs γtm γtw γr x h hγ hh $$ Hsl Hmi Hws
  ihave Hgv := compLendGive C id walA L N n Cc KBn KBs γtm γtw γr x h sd hγ hwa hh hγs $$ Hsl Hmi Hws
  iapply rnFreshLendK_of γr id h x sd (s0PhL L n x h) _ $$ Hrd Hgv Hph

/-- **`compLend` as `newRaftNode`'s WAL row** (`rnBootWal … (some (compRNLend …)) .fresh`). -/
theorem compLend_bootWal (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (Cc : Perennial.EtcdGrove.Robust.CoupleCtx)
    (KBn KBs : IProp etcdDistGF) (γtm γtw : GName) (γr : SrvRaft) (x : CrashNames) (h : WalH etcdDistGF)
    (sd : w64 → IProp etcdDistGF) (hγ : γr.cl = C.γ.cl) (hwa : walA L n.a) (hh : h.toWalA = n.a)
    (hγs : γr.snapLoc id = C.γ.snapLoc id) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗
      memberInvR (compX C id N.c n.g n.γrl) Cc KBn KBs N.γwf N.c.γf γtm n.γnm n.γhw n.γds -∗
      walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w ∗
          compWalLife N.γwf n.γbn n.γpn n.g.γwt w)) (token (GF := etcdDistGF) γtw) -∗
      s0PhL L n x h -∗ rnBootWal γr id h sd (some (compRNLend C id walA L n x h)) .fresh :=
  compLend C id walA L N n Cc KBn KBs γtm γtw γr x h sd hγ hwa hh hγs

/-! ## P7's providers at a first start (#92 7607355847) -/

theorem s0SlotN_sub_walMask : (↑s0SlotN : CoPset) ⊆ WalFs.walAuMask \ ↑walStoreN := by
  have h1 : (↑s0SlotN : CoPset) ## ↑Fs.osN := ndot_ne_disjoint nroot (by decide)
  have h2 : (↑s0SlotN : CoPset) ## ↑Fs.osShN := ndot_ne_disjoint nroot (by decide)
  have h3 : (↑s0SlotN : CoPset) ## ↑WalFs.walN := ndot_ne_disjoint nroot (by decide)
  have h4 : (↑s0SlotN : CoPset) ## ↑walStoreN := ndot_ne_disjoint nroot (by decide)
  intro p hp
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h1 p ⟨hp, hn⟩⟩, fun hn => h2 p ⟨hp, hn⟩⟩,
    fun hn => h3 p ⟨hp, hn⟩⟩, fun hn => h4 p ⟨hp, hn⟩⟩

/-- (#92 7607355847, P7) **A first start's writer is at the fresh phase**: the custody's `.fresh` `dir` gives code
`s0SW … n.γs` (the image or the fresh form) beside the slot at `n` (`compKCtx`), the WAL store and code's WAL witness
at a fresh state (`walRWF … w p`); the image form is refuted (its slot holds the member's saved mark `walSaved`, which
the store at code's fresh state refutes, `compStore_notBornW`). Out: code's half at `.fresh x` and the creation token
(what `s0_btfSlotAcc` takes). Any mask holding the slot and the store. -/
theorem s0SW_fresh (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (γtw : GName) (w : WalAbs)
    (p : Option (Nat × Bool × (w64 × w64))) (E : CoPset) (hS : (↑s0SlotN : CoPset) ⊆ E)
    (hW : (↑walStoreN : CoPset) ⊆ E \ ↑s0SlotN) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗
      walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w ∗
          compWalLife N.γwf n.γbn n.γpn n.g.γwt w)) (token (GF := etcdDistGF) γtw) -∗
      notCrashed (hC := L.goose_crashGS) -∗
      Perennial.EtcdGrove.Robust.walRWF n.γw n.γk n.γhw n.γhw2 w p -∗
      s0SW C id walA L n.γs ={E}=∗
      notCrashed (hC := L.goose_crashGS) ∗ Perennial.EtcdGrove.Robust.walRWF n.γw n.γk n.γhw n.γhw2 w p ∗
        ∃ x : CrashNames, ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.fresh x) ∗ token (GF := etcdDistGF) (s0CrN n.γs) ∗
          s0ArmMark n.γs x := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hsl #Hws Hnc Hw Hsw
  unfold s0SW
  icases Hsw with (⟨%S, Hph, -⟩ | Hf)
  rotate_left
  · imodintro; iframe Hnc Hw Hf
  unfold s0SrvK
  imod inv_acc hS $$ Hsl with ⟨Hs, -⟩
  icases Hs with (⟨-, Hs⟩ | ⟨>Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  unfold s0Body
  icases later_or.1 $$ Hs with (Hs | Hs)
  · imod later_exists_except0 $$ Hs with ⟨%x, Hs⟩
    icases Hs with ⟨>Hp, -⟩
    icases ghostVar_agree (s0PhN n.γs) _ _ _ _ $$ Hph Hp with %he
    cases he
  · icases Hs with ⟨-, Hs⟩
    imod later_exists_except0 $$ Hs with ⟨%ph, Hs⟩
    icases Hs with ⟨>Hp, Ha⟩
    icases ghostVar_agree (s0PhN n.γs) _ _ _ _ $$ Hph Hp with %he
    subst he
    unfold s0ArmAt
    icases Ha with ⟨-, Hsv⟩
    imod later_exists_except0 $$ Hsv with ⟨%md, >#Hsv⟩
    unfold Perennial.EtcdGrove.Robust.walRWF
    icases Hw with ⟨Hγ, -, -, %hk, -⟩
    obtain ⟨k, hk⟩ := hk
    imod compStore_notBornW L n N.γwf γtw md w k hk _ hW $$ Hws Hnc Hγ Hsv with %hF
    exact hF.elim

/-- (#92 7607355847, P2 and P7) **The provider of `btfSlotAcc`** (`BtFCreateC.lean`; its docstring is the contract),
from the slot at `n` and code's creation token: the token refutes every content but arm (iii) (the slot holds it
otherwise), so the slot is at arm (iii), whose quarter `walHdlQ n.γhw` the accessor hands out; it takes back `Create`'s
shot, the WAL keep and history, and closes the slot at arm (iii′), the token the slot's. The inner mask is
`(walAuMask \ walStoreN) \ s0SlotN`; no credit (the slot's own credit is put back). Code keeps its half of the phase
(`.fresh x`, `s0SW_fresh`'s output with the token taken) for `newRaftNode`'s lend (`s0PhL`). -/
theorem s0_btfSlotAcc (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗ token (GF := etcdDistGF) (s0CrN n.γs) -∗ btfSlotAcc n.a n.γhw := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hsl Hc
  iunfold btfSlotAcc
  iexists (WalFs.walAuMask \ ↑walStoreN) \ ↑s0SlotN
  iintro Hnc
  unfold s0SrvK
  imod inv_acc s0SlotN_sub_walMask $$ Hsl with ⟨Hs, Hcls⟩
  icases Hs with (⟨>Hlc, Hs⟩ | ⟨>Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  unfold s0Body
  icases later_or.1 $$ Hs with (Hs | Hs)
  rotate_left
  · icases Hs with ⟨>Hc', -⟩
    iexfalso; iapply token_exclusive $$ Hc Hc'
  imod later_exists_except0 $$ Hs with ⟨%x, Hs⟩
  unfold s0ArmU
  icases Hs with ⟨Hp, Hct, >Hq, Hq2, Hub, Hrl⟩
  imodintro
  iframe Hnc Hq
  iintro %h %ha #Hhs Hwk Hhist
  imod Hcls $$ [Hlc Hc Hp Hct Hq2 Hub Hrl Hwk Hhist] with -
  · inext
    ileft
    iframe Hlc
    iright
    iframe Hc
    iexists S0Ph.fresh x
    iframe Hp
    unfold s0ArmAt s0Arm3 compArmCreated
    iexists h
    iframe Hct Hhs Hq2 Hwk Hhist Hub Hrl
    ipureintro; exact ha
  imodintro
  iempintro

/-- **The snapshot map out of the member invariant** (deliverable 3), at the step that sets the snapshot directory's
pin `g.γps` (`bootstrapSnapshot`'s return at the data store, route (A): `dataReturnS`, after the `member/snap` mkdir; both unset halves `dataPinNone`, the body's and the handles'
registry's): `compX.unborn`'s `ghostMapAuth γd 1 ∅` out, the pin set at `γk` and its receipt `dataPin g.γps γk` in its
place, which keeps the not-born arm valid (the crash then takes the authority from the data body, `dataUnbornOut`, so
the caller puts it there). The unset halves refute an earlier take (the receipt's arm); code's half of the WAL store's
state at a fresh phase refutes a born member, `notCrashed` a crashed one. Not at `NewServer`'s `snapDir_init`
(`NewServer.lean:1417`) with a set pin: `dataPin` is persistent and refutes nothing, so a second take could not be
excluded. -/
theorem compX_takeSnapMap (C : MemberCl) (id : w64) (L : GooseLocalGS etcdDistGF) (N : CompN)
    (n : CompRN etcdDistGF) (Cc : Perennial.EtcdGrove.Robust.CoupleCtx)
    (KBn KBs : IProp etcdDistGF) (γtm γtw : GName) (w : WalAbs) (k : WalFresh) (hk : w.fresh? = some k) (γk : GName) (E : CoPset)
    (hM : (↑memberN : CoPset) ⊆ E) (hW : (↑walStoreN : CoPset) ⊆ E) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ memberInvR (compX C id N.c n.g n.γrl) Cc KBn KBs N.γwf N.c.γf γtm n.γnm n.γhw n.γds -∗
      walStore (L := atCtx L) walStoreN n.γw (fun w0 => iprop(walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w0 ∗
          compWalLife N.γwf n.γbn n.γpn n.g.γwt w0)) (token (GF := etcdDistGF) γtw) -∗
      notCrashed -∗ ghostVar n.γw (1 : Qp).half w -∗
      Perennial.EtcdGrove.Robust.dataPinNone GName n.g.γps -∗ Perennial.EtcdGrove.Robust.dataPinNone GName n.g.γps ={E}=∗
      notCrashed ∗ ghostVar n.γw (1 : Qp).half w ∗ Perennial.EtcdGrove.Robust.dataPin n.g.γps γk ∗
        ∃ γd : GName, ⌜C.γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hmi #Hws Hnc Hγ Hn1 Hn2
  unfold memberInvR compX
  dsimp only
  imod inv_acc hM $$ Hmi with ⟨Hm, Hclm⟩
  icases Hm with (Hm | Hm | ⟨>Hcr, -⟩)
  · imod later_exists_except0 $$ Hm with ⟨%k', Hm⟩
    imod later_exists_except0 $$ Hm with ⟨%b, Hm⟩
    imod later_exists_except0 $$ Hm with ⟨%s, Hm⟩
    icases Hm with ⟨Hwf, Hdf, Hpo, Hrs, Hti, Hpc, Hr, Hmap⟩
    imod later_exists_except0 $$ Hmap with ⟨%γd, Hmap⟩
    icases Hmap with ⟨>%hd, (>Ha | >Hp)⟩
    · unfold Perennial.EtcdGrove.Robust.dataPinNone
      imod dghostVar_update_halves (some γk) n.g.γps (none : Option GName) (none : Option GName) $$ Hn1 Hn2
        with ⟨Hn1, -⟩
      imod dghostVar_persist n.g.γps (1 : Qp).half (some γk) $$ Hn1 with #Hp
      imod Hclm $$ [Hwf Hdf Hpo Hrs Hti Hpc Hr] with -
      · inext
        ileft
        iexists k', b, s
        isplitl [Hwf]
        · iexact Hwf
        isplitl [Hdf]
        · iexact Hdf
        isplitl [Hpo]
        · iexact Hpo
        isplitl [Hrs]
        · iexact Hrs
        isplitl [Hti]
        · iexact Hti
        isplitl [Hpc]
        · iexact Hpc
        isplitl [Hr]
        · iexact Hr
        iexists γd
        isplitr
        · ipureintro; exact hd
        iright
        iexists γk
        unfold Perennial.EtcdGrove.Robust.dataPin
        iexact Hp
      imodintro
      iframe Hnc Hγ
      isplitr
      · unfold Perennial.EtcdGrove.Robust.dataPin; iexact Hp
      iexists γd
      iframe Ha
      ipureintro; exact hd
    · icases Hp with ⟨%γk', Hp⟩
      unfold Perennial.EtcdGrove.Robust.dataPin Perennial.EtcdGrove.Robust.dataPinNone
      icases dghostVar_agree n.g.γps _ _ _ _ $$ Hp Hn1 with %hh
      cases hh
  · imod later_exists_except0 $$ Hm with ⟨%md, Hm⟩
    icases Hm with ⟨>#Hsv, -⟩
    imod compStore_notBornW L n N.γwf γtw md w k hk _ (lendMask_storeMember E hW) $$ Hws Hnc Hγ Hsv with %hF
    exact hF.elim
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

end comp

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
