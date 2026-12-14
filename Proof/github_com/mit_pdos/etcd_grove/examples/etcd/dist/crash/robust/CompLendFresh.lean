/- Lean-first (no Rocq counterpart).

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
* **The phase witness `Ph`** (`s0At3.law`): code must know the slot is at arm (iii′) at the lend's arm `x` and handle
  `h`. **S0's slot has no such witness** (gap, reported to the lead): its arms (i) and (iii′) share every exclusive
  resource code could hold before `newRaftNode` (the handle's shot `walHdlS` is persistent and in both; arm (i)'s
  receipt half `true` with the member invariant's lent half is exactly the post-`newRaftNode` state), so neither the
  read nor the write can refute arm (i). A slot with a code-side phase half (as `srvKeepInv`'s `srvKeepPh`,
  `SrvKeepFlip.lean`) discharges it.
* **The snapshot map** (`compX_takeSnapMap`): `compX.unborn`'s `ghostMapAuth γd 1 ∅` out, `dataPin g.γps γk` in its
  place, at the step that sets the snapshot directory's pin (both unset halves `dataPinNone`: they refute an earlier
  take, which `dataPin`, persistent, cannot), with code's half of the WAL store's state at a fresh phase refuting a born
  member. The crash then gets the authority from the data body (`dataUnbornOut`), so the taker must put it there.

Defs tier: definitions and lemmas (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.S0Witness
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvNodeStart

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
theorem walAbs_fresh_not_born {w : WalAbs} {k : WalFresh} (hk : w.fresh? = some k) : ¬ w.born := by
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
      ∃ (γw : GName) (md : Perennial.EtcdGrove.Robust.WalMeta),
        ghostVar γw (1 : Qp).half (Perennial.EtcdGrove.Robust.WalAbs.made md [] 0) ∗
        ghostVar γw (1 : Qp).half (Perennial.EtcdGrove.Robust.WalAbs.made md [] 0) ∗
      ∀ νk : WalNamesK GF, ⌜νk.x = x ∧ νk.sd = sd ∧ νk.ν.h = h⌝ -∗
        ⌜νk.ab = walAbsPartK γw md ∧ νk.rk = 0⌝ -∗ walHandedK νk γw md -∗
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

/-- The member invariant is persistent (an `inv`). -/
instance memberInvR_persistent [GooseExts] [GooseSemantics] [GooseInterp] {GF : BundledGFunctors}
    [HeapGS HasLC.hasLC GF] (X : CompExports GF) (C : Perennial.EtcdGrove.Robust.CoupleCtx) (KBn KBs : IProp GF)
    (γw γd γt γnm γhw γds : GName) : Persistent (memberInvR X C KBn KBs γw γd γt γnm γhw γds) := by
  unfold memberInvR; infer_instance

end gen

/-! ## The component lender -/

section comp

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **Arm (iii′)'s body at the arm `x` and the handle `h`** (`s0Arms`'s fourth disjunct, its existentials fixed). -/
def s0Arm3 (C : MemberCl) (id : w64) (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) (x : CrashNames)
    (h : WalH etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(nodeCrashTok C.γ.cl id x ∗ compArmCreated n h ∗ Perennial.EtcdGrove.Robust.walUnbornH n.γbn ∗
    ghostVar n.γrl (1 : Qp) false)

theorem s0Arm3_arms (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) (x : CrashNames) (h : WalH etcdDistGF) :
    s0Arm3 C id L n x h ⊢ s0Arms C id walA L n := by
  unfold s0Arm3 s0Arms
  iintro ⟨Htk, Hc, Hu, Hr⟩
  iright; iright; iright
  iexists x, h
  iframe Htk Hc Hu Hr

/-- **Code's phase witness: the slot is at arm (iii′), at the arm `x` and the handle `h`** (a named law on `Ph`). Any
`Ph` that refutes arms (i), (ii) and (iii) and pins arm (iii′)'s existentials. Not dischargeable at S0's slot (no
code-side phase: see the file header); a slot whose invariant keeps a phase with code's half (`srvKeepPh`'s pattern)
discharges it with `Ph :=` code's half at (iii′) and the lend's `x`, `h` (`Create`'s shot). -/
abbrev s0At3.law (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) (x : CrashNames) (h : WalH etcdDistGF)
    (Ph : IProp etcdDistGF) : Prop :=
  Ph ∗ s0Arms C id walA L n ⊢ Ph ∗ s0Arm3 C id L n x h

/-- **The WAL store refutes a born member** while the slot holds its half of the not-born mark: the store's lifecycle
half is its not-born arm (its born arm's `walBornG` against the half), whose `walFresh` half refutes `walSaved`. -/
theorem compStore_notBorn (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) (γwf γtw : GName) (md : WalMeta)
    (E : CoPset) (hE : (↑walStoreN : CoPset) ⊆ E) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γnm n.γds w ∗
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
    ⊢ walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γnm n.γds w ∗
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
    · exact absurd hb (walAbs_fresh_not_born hk)
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

/-- **The slot's half of the not-born mark back to the WAL store** (at `newRaftNode`, before raft's first `Save`:
`compWalLifeU`'s second half the store's again, so that `walFresh_pend`/`walFresh_birth` find the mark whole). -/
theorem compStore_giveUnborn (L : GooseLocalGS etcdDistGF) (n : CompRN etcdDistGF) (γwf γtw : GName) (E : CoPset)
    (hE : (↑walStoreN : CoPset) ⊆ E) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γnm n.γds w ∗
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
invariant closed with the state given back. No credit: the laters are kept or stripped off timeless rows. -/
theorem compLendRead (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (Cc : Perennial.EtcdGrove.Robust.CoupleCtx)
    (KBn KBs : IProp etcdDistGF) (γtm γtw : GName) (γr : SrvRaft) (x : CrashNames) (h : WalH etcdDistGF)
    (Ph : IProp etcdDistGF) [Timeless Ph] (hγ : γr.cl = C.γ.cl) (hPh : s0At3.law C id walA L n x h Ph) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗
      memberInvR (compX C id N.c n.g n.γrl) Cc KBn KBs N.γwf N.c.γf γtm n.γnm n.γhw n.γds -∗
      walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γnm n.γds w ∗
          compWalLife N.γwf n.γbn n.γpn n.g.γwt w)) (token (GF := etcdDistGF) γtw) -∗
      □ rnLendRead γr id Ph := by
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
  ihave Hs : iprop(▷ (Ph ∗ s0Arm3 C id L n x h)) $$ [Hph Hs]
  · inext
    iapply hPh
    iframe Hph Hs
  icases Hs with ⟨>Hph, Ha⟩
  unfold s0Arm3
  icases Ha with ⟨Htk, Hcrt, >Hub, >Hrl⟩
  icases Hm with (Hm | Hm | ⟨>Hcr, -⟩)
  · -- not born: raft's state, or the receipt's lent half (refuted)
    imod later_exists_except0 $$ Hm with ⟨%k, Hm⟩
    imod later_exists_except0 $$ Hm with ⟨%b, Hm⟩
    imod later_exists_except0 $$ Hm with ⟨%s, Hm⟩
    icases Hm with ⟨Hwf, Hdf, Hpo, Hrs, Hti, Hpc, Hr, Hmap⟩
    icases Hr with (Hr | >Hl)
    · imod Hcls $$ [Hlc Htk Hcrt Hub Hrl] with -
      · inext
        ileft
        isplitl [Hlc]
        · iexact Hlc
        iapply s0Arm3_arms C id walA L n x h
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
half), with `srvDurKeep` from the allocation's invariant and tokens and the arm's crash token (`νk.x = x`). -/
theorem compLendGive (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (Cc : Perennial.EtcdGrove.Robust.CoupleCtx)
    (KBn KBs : IProp etcdDistGF) (γtm γtw : GName) (γr : SrvRaft) (x : CrashNames) (h : WalH etcdDistGF)
    (sd : w64 → IProp etcdDistGF) (Ph : IProp etcdDistGF) [Timeless Ph] (hγ : γr.cl = C.γ.cl) (hwa : walA L n.a)
    (hPh : s0At3.law C id walA L n x h Ph) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗
      memberInvR (compX C id N.c n.g n.γrl) Cc KBn KBs N.γwf N.c.γf γtm n.γnm n.γhw n.γds -∗
      walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γnm n.γds w ∗
          compWalLife N.γwf n.γbn n.γpn n.g.γwt w)) (token (GF := etcdDistGF) γtw) -∗
      -- (ruling (C), WAL lead 6, 2026-12-13) the two halves of the WAL's abstract state the handed allocation takes
      (∃ (γw : GName) (md : Perennial.EtcdGrove.Robust.WalMeta),
        ghostVar (GF := etcdDistGF) γw (1 : Qp).half (Perennial.EtcdGrove.Robust.WalAbs.made md [] 0) ∗
        ghostVar (GF := etcdDistGF) γw (1 : Qp).half (Perennial.EtcdGrove.Robust.WalAbs.made md [] 0)) -∗
      rnLendGive γr id h x sd Ph (fun νk => iprop(rnWalViewKF νk rnViewK0 true ∗ Ph)) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hsl #Hmi #Hws Hab
  icases Hab with ⟨%γw, %md, Hab1, Hab2⟩
  iunfold rnLendGive
  iintro Hph Hnc
  unfold memberInvR compX s0SrvK
  dsimp only
  imod inv_acc CoPset.subseteq_top $$ Hsl with ⟨Hs, Hcls⟩
  icases Hs with (⟨Hlc, Hs⟩ | ⟨>Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  ihave Hs : iprop(▷ (Ph ∗ s0Arm3 C id L n x h)) $$ [Hph Hs]
  · inext
    iapply hPh
    iframe Hph Hs
  icases Hs with ⟨>Hph, Ha⟩
  unfold s0Arm3 compArmCreated
  icases Ha with ⟨Htk, ⟨>%ha, Hhs, Hwk, Hhist⟩, >Hub, >Hrl⟩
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
      iexists γw, md
      iframe Hab1 Hab2
      iintro %νk %Hνk %- - #Hdur Hwv Htk' Hstop
      imod Hclm0 with -
      imod Hcls $$ [Hlc Htk Hhs Hwk Hr2 Htk' Hstop] with -
      · inext
        ileft
        isplitl [Hlc]
        · iexact Hlc
        unfold s0Arms
        ileft
        iexists γr, νk, h
        isplitr
        · ipureintro
          refine ⟨hγ, ?_⟩
          rw [ha]; exact hwa
        isplitr
        · ipureintro; exact ha
        isplitl [Hhs]
        · iexact Hhs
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
        iright; iexact Hr2
      imodintro
      iframe Hwv Hph
    · iexfalso
      iapply compX_receipt_lent n.γrl
      iframe Hrl Hl
  · -- born: refuted by the WAL store at the slot's not-born half
    imod later_exists_except0 $$ Hm with ⟨%md, Hm⟩
    icases Hm with ⟨>#Hsv, -⟩
    imod compStore_notBorn L n N.γwf γtw md _ lendMask_storeGive $$ Hws Hnc Hub Hsv with %hF
    exact hF.elim
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

/-- **The component lend** (`bootstrappedRaft.newRaftNode.spec`'s `ln = some (compRNLend L x Ph)`): `Qr` the phase
witness, `Qa νk` the loop's half of the view at `rnViewK0` and fresh (what `rnStartOwn`'s `rnLoopTokPreK` lacks) and
the phase witness. -/
def compRNLend (L : GooseLocalGS etcdDistGF) (x : CrashNames) (Ph : IProp etcdDistGF) : RNLend etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  ⟨x, Ph, fun νk => iprop(rnWalViewKF νk rnViewK0 true ∗ Ph)⟩

/-- **The lend at the component lender** (deliverable 2): the slot `s0SrvK … n` at arm (iii′) (`s0At3.law`), the member
invariant at the not-born arm and the WAL store, all at the custody's names `n` (what P1 gives code), make
`rnFreshLendK` at the arm `x` and `Create`'s handle `h`. Premises: `γr.cl = C.γ.cl` (raft's names the member's),
`walA L n.a` (`compKeep`'s pure facts), `s0At3.law` (code's phase witness: open at S0, see the file header). -/
theorem compLend (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (Cc : Perennial.EtcdGrove.Robust.CoupleCtx)
    (KBn KBs : IProp etcdDistGF) (γtm γtw : GName) (γr : SrvRaft) (x : CrashNames) (h : WalH etcdDistGF)
    (sd : w64 → IProp etcdDistGF) (Ph : IProp etcdDistGF) [Timeless Ph] (hγ : γr.cl = C.γ.cl) (hwa : walA L n.a)
    (hPh : s0At3.law C id walA L n x h Ph) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗
      memberInvR (compX C id N.c n.g n.γrl) Cc KBn KBs N.γwf N.c.γf γtm n.γnm n.γhw n.γds -∗
      walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γnm n.γds w ∗
          compWalLife N.γwf n.γbn n.γpn n.g.γwt w)) (token (GF := etcdDistGF) γtw) -∗
      -- (ruling (C), WAL lead 6, 2026-12-13) the two halves of the WAL's abstract state the handed allocation takes
      (∃ (γw : GName) (md : Perennial.EtcdGrove.Robust.WalMeta),
        ghostVar (GF := etcdDistGF) γw (1 : Qp).half (Perennial.EtcdGrove.Robust.WalAbs.made md [] 0) ∗
        ghostVar (GF := etcdDistGF) γw (1 : Qp).half (Perennial.EtcdGrove.Robust.WalAbs.made md [] 0)) -∗
      Ph -∗
      rnFreshLendK γr id h x sd Ph (fun νk => iprop(rnWalViewKF νk rnViewK0 true ∗ Ph)) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hsl #Hmi #Hws Hab Hph
  ihave #Hrd := compLendRead C id walA L N n Cc KBn KBs γtm γtw γr x h Ph hγ hPh $$ Hsl Hmi Hws
  ihave Hgv := compLendGive C id walA L N n Cc KBn KBs γtm γtw γr x h sd Ph hγ hwa hPh $$ Hsl Hmi Hws Hab
  iapply rnFreshLendK_of γr id h x sd Ph _ $$ Hrd Hgv Hph

/-- **`compLend` as `newRaftNode`'s WAL row** (`rnBootWal … (some (compRNLend L x Ph)) .fresh`). -/
theorem compLend_bootWal (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (Cc : Perennial.EtcdGrove.Robust.CoupleCtx)
    (KBn KBs : IProp etcdDistGF) (γtm γtw : GName) (γr : SrvRaft) (x : CrashNames) (h : WalH etcdDistGF)
    (sd : w64 → IProp etcdDistGF) (Ph : IProp etcdDistGF) [Timeless Ph] (hγ : γr.cl = C.γ.cl) (hwa : walA L n.a)
    (hPh : s0At3.law C id walA L n x h Ph) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗
      memberInvR (compX C id N.c n.g n.γrl) Cc KBn KBs N.γwf N.c.γf γtm n.γnm n.γhw n.γds -∗
      walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γnm n.γds w ∗
          compWalLife N.γwf n.γbn n.γpn n.g.γwt w)) (token (GF := etcdDistGF) γtw) -∗
      -- (ruling (C), WAL lead 6, 2026-12-13) the two halves of the WAL's abstract state the handed allocation takes
      (∃ (γw : GName) (md : Perennial.EtcdGrove.Robust.WalMeta),
        ghostVar (GF := etcdDistGF) γw (1 : Qp).half (Perennial.EtcdGrove.Robust.WalAbs.made md [] 0) ∗
        ghostVar (GF := etcdDistGF) γw (1 : Qp).half (Perennial.EtcdGrove.Robust.WalAbs.made md [] 0)) -∗
      Ph -∗ rnBootWal γr id h sd (some (compRNLend L x Ph)) .fresh :=
  compLend C id walA L N n Cc KBn KBs γtm γtw γr x h sd Ph hγ hwa hPh

/-- **The snapshot map out of the member invariant** (deliverable 3), at the step that sets the snapshot directory's
pin `g.γps` (the data store's `member/snap` mkdir; both unset halves `dataPinNone`, the body's and the handles'
registry's): `compX.unborn`'s `ghostMapAuth γd 1 ∅` out, the pin set at `γk` and its receipt `dataPin g.γps γk` in its
place, which keeps the not-born arm valid (the crash then takes the authority from the data body, `dataUnbornOut`, so
the caller puts it there). The unset halves refute an earlier take (the receipt's arm); code's half of the WAL store's
state at a fresh phase refutes a born member, `notCrashed` a crashed one. Not at `NewServer`'s `snapDir_init`
(`NewServer.lean:1417`) with a set pin: `dataPin` is persistent and refutes nothing, so a second take could not be
excluded. -/
theorem compX_takeSnapMap (C : MemberCl) (id : w64) (L : GooseLocalGS etcdDistGF) (N : CompN)
    (n : CompRN etcdDistGF) (Cc : Perennial.EtcdGrove.Robust.CoupleCtx) (KBn KBs : IProp etcdDistGF)
    (γtm γtw : GName) (w : WalAbs) (k : WalFresh) (hk : w.fresh? = some k) (γk : GName) (E : CoPset)
    (hM : (↑memberN : CoPset) ⊆ E) (hW : (↑walStoreN : CoPset) ⊆ E) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ memberInvR (compX C id N.c n.g n.γrl) Cc KBn KBs N.γwf N.c.γf γtm n.γnm n.γhw n.γds -∗
      walStore (L := atCtx L) walStoreN n.γw (fun w0 => iprop(walRepR n.a n.γk n.γhw n.γnm n.γds w0 ∗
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
