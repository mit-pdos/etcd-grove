/-
Lean-first (no Rocq counterpart).

# #68 H2b: `antSrvLaws.law` from the proved laws and the open ones (helper lw, 2026-11-30)

The hypothesis of tp's composition (`Deploy.lean`'s `antSrvLaws.law`: the laws' prover chooses `LawCh`, and
from the drawn invariants every server's caller laws hold), discharged as far as the laws proved so far allow,
the rest an explicit bundle `antOpenLaws`:

* **the concrete choices** (`antCh`): the leader facts `antLF` (all raft's `setState(Leader)` gives: `obsArg`'s
  leader case), no per-request hook (`req`/`flight`/`done`/`flightR` are `True`), the wire `antWa` (helper sr),
  the report state `antRV` (helper tv), `roleMu`'s ghost `antRoleR` over per-server names `γr`/`γo` (helper rp),
  no `fired` evidence, the σ link's mask `gprotN`, and per server the one-shot piece `rcInit` (the role
  invariant's quarter of the role reported, its half of the sync record, its empty deposit map);
* **the allocation at the start** (`antRole_alloc`): those per-server names, and each server's first state from
  its halves of the report protocol (`chInit`, `ant_chInit`);
* **the per-raft-context step** (`srvLaws`' shape, `ServerDefs.lean`): the boot's law gives the node's readiness
  (`Tok.ready`: the boot report mints it, every other law needs it); from it, `rcInit` and the generation's crash
  token, the role invariant `roleSI` of the server's raft context (`roleSI_init`) and the crash token's invariant
  (`antCrN`, which `ant_winView` reads) are allocated, and the other laws hold;
* **proved** at every server: `respLaw` (no per-request hook), `roleLaw` (`ant_roleLaw`), `syncLaw`
  (`ant_syncLaw`), `obsLaw` (`ant_obsLaw`, the role reports' fit by `repFits_role`), `rvLaw`/`pvLaw`/`tnLaw`
  (`ant_rvLaw`, `ant_pvLaw`, `ant_tnLaw`, their fail laws `ant_failLawsV`), raft's image law (`ant_imgLaw`, in
  `ant_srvLaws`), the arm (`ant_srvArm`);
* **open** (`AntOpenAt`, one field per law, each stated in the form its prover discharges, at the concrete
  choices, per server and raft context, from the deployment's persistent context `antLawCtx`): `LeadAcc` and
  the hypothesis `TnSendH` (helper rl; `RvSendH`, `PvSendH` replaced by raft's transport premises, helpers ev, la),
  `AeSendH` (helper ae: `aeLaw` is
  `ant_aeLaw` over it), `rxLaws`, `AppFolH` (helper fa: `applyLaw` is `ant_applyLaw` over it; was helper
  ap), `bootLaw` (at the readiness token), and the store laws `stWriteLaw`/`logWriteLaw`/`logDelLaw` (helper rp's
  route: `ant_syncDep`, `roleSI_withdraw`, `antV_write`, over rl's `winRole` per write kind).

`antSrvLaws_of : antOpenLaws → antSrvLaws.law`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Deploy
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerTx
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerAe
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerApply
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerBoot
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerStores

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.antithesis

open EtcdGrove EtcdGrove.HraftTrace EtcdGrove.HraftAnt EtcdGrove.HraftCheck EtcdGrove.HraftSim
open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.examples.hraftnet (HK sidOf sidsUpTo sidsUpTo_nodup)

attribute [local instance] GooseGlobalGS.gooseInvGS

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [tsem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]

/-- The deployment's raft hooks without the role mirror and the image hooks (the tracer's network hooks, no
per-request hook): what the leader's facts are stated over. -/
abbrev antNetHooks (N : AntNm) : RaftHooks GF :=
  tracerHooks N.γ (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ _ _ _ => iprop(True))

/-- **The leader's facts** (`LawCh.LF`, what the role mirror holds at `Leader`): everything raft's
`setState(Leader)` gives its observers (`obsArg`'s leader case: the election won, `leaderIs`, `voteQuorum`). -/
def antLF (N : AntNm) (i : SID) : IProp GF :=
  iprop(∃ s : SState, obsArg N.γg (antNetHooks N) i s leaderObs)

/-- The report protocol's context of the concrete choices (no `fired` evidence, the link's mask `gprotN`). -/
abbrev antACc (D : hraft_ant.Deployment) (N : AntNm) (h : N.γg.cfgFixed = true) : AntCtx GF :=
  antCtxOf N.γ (hraft_ant.checkCfg D) N.γg N.γa (fun _ _ => iprop(True)) ↑gprotN h

/-- **The per-raft-context step's piece** of server `i` (`LawCh.rcInit`): the role invariant's quarter of the
role reported (at `follower`), its half of the sync record (closed), its deposit map (empty); (helper rxa) the tie
of raft's pending-write name, not yet set (`γt`, set by the per-raft-context step to raft's `rc.dur.pw`). -/
def antRcInit (γr γo γd γt : SID → GName) (i : SID) : IProp GF :=
  iprop(roleQ γr i follower ∗ ghostVar (γo i) (1 : Qp).half ((false, (0 : w32)) : Bool × w32) ∗
    ghostMapAuth (γd i) 1 (∅ : GMap Nat Nat) ∗ dghostVar (γt i) (DFrac.own 1) (none : Option GName))

/-- **The concrete `LawCh`**, over the per-server names `γr` (the role reported), `γo` (the sync record),
`γd` (the deposits). -/
def antCh (D : hraft_ant.Deployment) (N : AntNm) (h : N.γg.cfgFixed = true) (γr γo γd γt : SID → GName) :
    LawCh GF where
  LF := antLF N
  req := fun _ _ => iprop(True)
  flight := fun _ _ => iprop(True)
  done := fun _ _ _ _ => iprop(True)
  wa := antWa N.γ
  flightR := fun _ _ => iprop(True)
  cellR := fun _ => iprop(True)
  R := antRV (antACc D N h) N.γa γr
  roleR := fun i => antRoleR γr (γo i) i
  fired := fun _ _ => iprop(True)
  linkMask := ↑gprotN
  ext := iprop(True)
  rcInit := fun i => iprop(antRcInit γr γo γd γt i ∗ monoNatAuthOwn (N.γ.tk i) (1 : Qp).half 0)
  wa_ch := antWa_ch N.γ
  chan := fun _ _ _ => iprop(True)
  tie := fun i g => dghostVar (γt i) DFrac.discard (some g)

/-- The start's choices at the concrete `LawCh`. -/
abbrev antTc (K : HK GF) (D : hraft_ant.Deployment) (N : AntNm) (h : N.γg.cfgFixed = true)
    (γr γo γd γt : SID → GName) : SrvT GF :=
  antT K D N (antCh D N h γr γo γd γt) h

/-- **The deployment's persistent context at server `i` and raft context `rc`**, which the open laws are proved
in: the report protocol's invariant, raft's, the node's readiness (`Tok.ready`, minted by its boot), its role
invariant (`roleSI`, helper rp) and raft's crash token's invariant (`antCrN`, helper rw's `ant_winView`), (helper sl)
with raft's crash invariant (`srvDurInvRaw`, which `ant_winView` opens). -/
def antLawCtx (T : SrvT GF) (γr γo γd γt : SID → GName) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(antInv T.ac ∗ gprot.Inv T.γ ∗ tokF T.ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI γr (γo i) (γd i) rc i) ∗
    inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw T.γ rc i)

instance antLawCtx_persistent T γr γo γd γt rc i : Persistent (antLawCtx (GF := GF) T γr γo γd γt rc i) := by
  unfold antLawCtx; infer_instance

variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- **The open laws at server `k + 1` and raft context `rc`** (one field per law, each in the form its prover
discharges; `T` the concrete choices, `i` the server, `tc` its tracer's context, `ctx` the context `antLawCtx`):
* `lead`: `LeadAcc` (the leader report's acceptance, helper rl);
* `tnSend`: helper sr's hypothesis `TnSendH` (`RvRetH` proved, `antRvRetH`; helper la: `PvSendH` replaced by
  raft's transport premise `pvOwn`, with the step's `rc.pvd = !preVote`; helper ev: `RvSendH` replaced by raft's
  transport premises, the election's term and vote tokens, `hk.net.term`/`hk.net.vote`, which raft gets back from
  its term write's window, `winPost`) (raft's transport exports, helper rl);
* `aeSend`: helper ae's `AeSendH` (`aeLaw` is `ant_aeLaw` over it: the tracer's leadership and term tokens for a
  request raft sends; "Helper ae");
* `aeFol`: helper mx's `AeFolH`, narrowed by helper fo (a follower commit index such a request carries, learnt from a
  request of `Tf ≤ T`: the record `Tok.reci Tf c'` its success reply mints, carried to the send; the commit index's
  other cases are proved, `ant_aeWhy`; "Helper mx", "Helper fo");
* `rx`: `rxLaws` (the flight design: "Helper sr" 3; it may change the per-request hooks, now `True`);
* `appFol`: helper fa's `AppFolH` (`applyLaw` is `ant_applyLaw` over it: a follower commit applied is already
  reported or within the request in flight; the leader case and the rest are proved, "Helper fa");
* `stWrite`, `logWrite`: the store laws at the windows `TracerStores.lean` leaves (helper sl; helper ev: `stWinRest`,
  only the election's term write started by a leadership transfer, which needs the view's `xfer`, the flight
  design; `logWinRest`, the follower's append), the rest proved there
  (`ant_stWriteLaw`, `ant_logWriteLaw`); `logDel`: the delete law (the follower's truncation needs the request in
  flight, as the follower's append; the install's discard and the compaction need raft's `noSnap` in their
  windows). -/
structure AntOpenAt (K : HK GF) (D : hraft_ant.Deployment) (N : AntNm) (h : N.γg.cfgFixed = true)
    (γr γo γd γt : SID → GName) (k : Nat) (rc : RCtx GF) : Prop where
  lead : LeadAcc (antTc K D N h γr γo γd γt).ac γr (γo (sidOf (W64 ((k + 1 : Nat) : Int))))
    (γd (sidOf (W64 ((k + 1 : Nat) : Int)))) rc (sidOf (W64 ((k + 1 : Nat) : Int))) (antLF N)
  tnSend : antLawCtx (antTc K D N h γr γo γd γt) γr γo γd γt rc (sidOf (W64 ((k + 1 : Nat) : Int))) ⊢
    TnSendH (antTc K D N h γr γo γd γt).ac (sidOf (W64 ((k + 1 : Nat) : Int)))
  aeSend : antLawCtx (antTc K D N h γr γo γd γt) γr γo γd γt rc (sidOf (W64 ((k + 1 : Nat) : Int))) ⊢
    AeSendH (antTc K D N h γr γo γd γt).ac rc (sidOf (W64 ((k + 1 : Nat) : Int)))
  aeFol : antLawCtx (antTc K D N h γr γo γd γt) γr γo γd γt rc (sidOf (W64 ((k + 1 : Nat) : Int))) ⊢
    AeFolH (antTc K D N h γr γo γd γt).ac rc (sidOf (W64 ((k + 1 : Nat) : Int)))
  rx : antLawCtx (antTc K D N h γr γo γd γt) γr γo γd γt rc (sidOf (W64 ((k + 1 : Nat) : Int))) ⊢
    rxLaws (tcOf (antTc K D N h γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) rc) (antWa N.γ)
  appFol : antLawCtx (antTc K D N h γr γo γd γt) γr γo γd γt rc (sidOf (W64 ((k + 1 : Nat) : Int))) ⊢
    AppFolH (antTc K D N h γr γo γd γt).ac rc (sidOf (W64 ((k + 1 : Nat) : Int)))
  stWrite : antLawCtx (antTc K D N h γr γo γd γt) γr γo γd γt rc (sidOf (W64 ((k + 1 : Nat) : Int))) ⊢
    stWriteLaw (tcOf (antTc K D N h γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) rc) (W64 1)
      (stWinRest N.γg rc (sidOf (W64 ((k + 1 : Nat) : Int)))) (stWinB N.γg rc (sidOf (W64 ((k + 1 : Nat) : Int))))
      (fun op => rc.hk.img.ar (sidOf (W64 ((k + 1 : Nat) : Int))) op.w)
      (fun op => rc.hk.img.cl (sidOf (W64 ((k + 1 : Nat) : Int))) op.w)
  logWrite : antLawCtx (antTc K D N h γr γo γd γt) γr γo γd γt rc (sidOf (W64 ((k + 1 : Nat) : Int))) ⊢
    logWriteLaw (tcOf (antTc K D N h γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) rc)
      (logWinRest N.γg rc (sidOf (W64 ((k + 1 : Nat) : Int))))
      (fun op => rc.hk.img.ar (sidOf (W64 ((k + 1 : Nat) : Int))) op.w)
      (fun op => rc.hk.img.cl (sidOf (W64 ((k + 1 : Nat) : Int))) op.w)
  logDel : antLawCtx (antTc K D N h γr γo γd γt) γr γo γd γt rc (sidOf (W64 ((k + 1 : Nat) : Int))) ⊢
    logDelLaw (tcOf (antTc K D N h γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) rc)
      (logWin N.γg rc (sidOf (W64 ((k + 1 : Nat) : Int))))
      (fun op => rc.hk.img.ar (sidOf (W64 ((k + 1 : Nat) : Int))) op.w)
      (fun op => rc.hk.img.cl (sidOf (W64 ((k + 1 : Nat) : Int))) op.w)

instance aeLaw_persistent' (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : Persistent (aeLaw (GF := GF) tc wa) := by
  unfold aeLaw; infer_instance
instance rvLaw_persistent' (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : Persistent (rvLaw (GF := GF) tc wa) := by
  unfold rvLaw; infer_instance
instance pvLaw_persistent' (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : Persistent (pvLaw (GF := GF) tc wa) := by
  unfold pvLaw; infer_instance
instance tnLaw_persistent' (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : Persistent (tnLaw (GF := GF) tc wa) := by
  unfold tnLaw; infer_instance

end defs

/-- **The open laws** (the bundle `antOpenLaws`): at every well-formed deployment `D`, kit names `K` (the run's
protocol `N.γg`, commands of at most 1000 bytes), per-server names, every server `k + 1` and every raft context
`rc` of it with the deployment's hooks, no snapshot and the kit's snapshots' `snapP`, the fields of
`AntOpenAt`. -/
def antOpenLaws : Prop :=
  ∀ {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
    [GoGlobalContext] [hG : HeapGS HasLC.hasLC GF] [go.Semantics] [NetProtoGS]
    [github_com.hashicorp.raft.Assumptions] [github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
    [ReceiptBoundLe GF (2 ^ 62)]
    (K : HK GF) (D : hraft_ant.Deployment) (N : AntNm) (h : RunNames D N.γg) (γr γo γd γt : SID → GName)
    (k : Nat) (rc : RCtx GF),
    hraft_ant.wellFormed D → D.kit = K.D → N.γg = K.γs K.D.ns → N.γg.cp = antCp → k < K.D.ns →
    rc.hk = (antTc K D N h.2.2.2 γr γo γd γt).hk → rc.ownSS = tracer.noSnapsOwn →
    rc.snapP = (antTc K D N h.2.2.2 γr γo γd γt).snapP →
    AntOpenAt K D N h.2.2.2 γr γo γd γt k rc

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [tsem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-! ## The allocation -/

/-- One server's role names, fully owned at their first values (the role reported `follower`, the sync
record closed, no deposit). -/
def antRoleG3 (a b c t : GName) : IProp GF :=
  iprop(ghostVar a 1 follower ∗ ghostVar b 1 ((false, (0 : w32)) : Bool × w32) ∗
    ghostMapAuth (K := Nat) (V := Nat) c 1 ∅ ∗ dghostVar t (DFrac.own 1) (none : Option GName))

/-- The same, of a triple of names. -/
def antRoleG (n : GName × GName × GName × GName) : IProp GF := antRoleG3 n.1 n.2.1 n.2.2.1 n.2.2.2

theorem antRole_alloc (vs : List SID) (hnd : vs.Nodup) :
    ⊢ |==> ∃ M : SID → GName × GName × GName × GName, [∗list] i ∈ vs, antRoleG (GF := GF) (M i) := by
  induction vs with
  | nil =>
    iexists (fun _ => (0, 0, 0, 0))
    imodintro
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  | cons j rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hj, hrest⟩ := hnd
    imod ghostVar_alloc (GF := GF) follower with ⟨%a, Ha⟩
    imod ghostVar_alloc (GF := GF) ((false, (0 : w32)) : Bool × w32) with ⟨%b, Hb⟩
    imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Nat) with ⟨%c, Hc⟩
    imod dghostVar_alloc (GF := GF) (none : Option GName) with ⟨%d, Hd⟩
    imod (ih hrest) with ⟨%M, HM⟩
    iexists (fun y => if y = j then (a, b, c, d) else M y)
    imodintro
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ha Hb Hc Hd]
    · simp only [if_true]; unfold antRoleG antRoleG3; iframe
    · iapply bigSepL_congr_mem rest (fun i => antRoleG (GF := GF) (M i)) _ ?_ $$ HM
      intro i hi
      have : i ≠ j := fun h => hj (h ▸ hi)
      simp only [if_neg this]

/-- **Server `i`'s first tracer state** (`chInit` at the concrete choices), from its role names. -/
theorem ant_chInit (D : hraft_ant.Deployment) (N : AntNm) (h : N.γg.cfgFixed = true) (γr γo γd γt : SID → GName)
    (i : SID) :
    antRoleG3 (GF := GF) (γr i) (γo i) (γd i) (γt i) ⊢ chInit N (antCh D N h γr γo γd γt) i := by
  unfold antRoleG3 chInit
  iintro ⟨Hr, Ho, Hd, Ht⟩ ⟨Hv, Hs, Ha, Hbt, Happ⟩
  ihave ⟨Hr1, Hr2⟩ := (ghostVar_split_half (γr i) 1 follower).1 $$ Hr
  ihave ⟨Hq1, Hq2⟩ := (ghostVar_split_half (γr i) (1 : Qp).half follower).1 $$ Hr2
  ihave ⟨Ho1, Ho2⟩ := (ghostVar_split_half (γo i) 1 ((false, (0 : w32)) : Bool × w32)).1 $$ Ho
  dsimp only [antCh]
  isplitl [Hv Hs Ha Hr1 Happ]
  · unfold antRV
    iexists HraftSim.bootV N.γg.g
    unfold idleTok
    isplitl [Hs Hv]
    · isplitl [Hs]; · iexact Hs
      iexact Hv
    isplitr; · iapply receipt_zero'
    isplitl [Ha]; · iexact Ha
    isplitl [Hr1]; · unfold roleG; rw [show (HraftSim.bootV N.γg.g).role = follower from rfl]; iexact Hr1
    isplitr; · ipureintro; rfl
    isplitr; · ipureintro; exact ⟨Nat.le_refl 1, by show (1 : Nat) < 2 ^ 63; decide⟩
    isplitr
    · rw [viewToks_boot]
      unfold tokSet
      iintro !> %t %ht
      simp at ht
    iapply (show appH (GF := GF) N.γ i 0 ⊢ appH (antACc D N h).γ i (HraftSim.bootV N.γg.g).applied from .rfl)
    iexact Happ
  isplitl [Hq1 Ho1]
  · unfold antRoleR roleQ
    unfold follower at *
    isplitl [Hq1]; · iexact Hq1
    iexists _; iexact Ho1
  isplitr; · itrivial
  isplitl [Hq2 Ho2 Hd Ht]
  · unfold antRcInit roleQ
    isplitl [Hq2]; · iexact Hq2
    isplitl [Ho2]; · iexact Ho2
    iframe Hd Ht
  iexact Hbt

/-! ## The per-raft-context step -/

/-- (the body of `roleSI_init`) -/
theorem roleSI_body (γr : SID → GName) (γo γd : GName) (rc : RCtx GF) (i : SID) :
    roleQ γr i follower ∗ ghostVar γo (1 : Qp).half ((false, (0 : w32)) : Bool × w32) ∗
      ghostMapAuth γd 1 (∅ : GMap Nat Nat) ⊢ roleSI γr γo γd rc i := by
  iintro ⟨Hq, Ho, Hd⟩
  unfold roleSI
  iexists follower, false, (0 : w32), 0, (∅ : GMap Nat Nat)
  iframe Hq Ho Hd
  isplitr
  · iapply BigSepM.bigSepM_empty.2; iempintro
  ipureintro
  intro j s h
  simp at h

/-- **The role invariant at raft's context `rc`** (helper rp's `roleSI`), from the piece `rcInit`. -/
theorem roleSI_init (γr : SID → GName) (γo γd : GName) (rc : RCtx GF) (i : SID) (E : CoPset) :
    roleQ γr i follower ∗ ghostVar γo (1 : Qp).half ((false, (0 : w32)) : Bool × w32) ∗
      ghostMapAuth γd 1 (∅ : GMap Nat Nat) ⊢ |={E}=> inv roleRN (roleSI γr γo γd rc i) := by
  iintro ⟨Hq, Ho, Hd⟩
  imod inv_alloc roleRN E (roleSI γr γo γd rc i) $$ [Hq Ho Hd] with #Hi
  · inext
    iapply roleSI_body γr γo γd rc i
    iframe Hq Ho Hd
  imodintro
  iexact Hi

theorem antRcInit_open (γr γo γd γt : SID → GName) (i : SID) :
    antRcInit (GF := GF) γr γo γd γt i ⊢
      (roleQ γr i follower ∗ ghostVar (γo i) (1 : Qp).half ((false, (0 : w32)) : Bool × w32) ∗
        ghostMapAuth (γd i) 1 (∅ : GMap Nat Nat)) ∗ dghostVar (γt i) (DFrac.own 1) (none : Option GName) := by
  unfold antRcInit
  iintro ⟨Hq, Ho, Hd, Ht⟩
  iframe

/-- The concrete hooks' response law: no per-request hook. -/
theorem antCh_respLaw (rc : RCtx GF) (i : SID)
    (hdone : rc.hk.net.done = fun _ _ _ _ => iprop(True)) (γ : GNames) : respLaw γ rc i := by
  intro m ok rt A B im γc _ _
  rw [hdone]
  iintro ⟨-, -, -, HL, HS, Hq, Hpw⟩
  imodintro
  isplitr; · itrivial
  iframe HL HS Hq
  iintro %r -
  imodintro
  iexact Hpw

theorem antTc_wa (K : HK GF) (D : hraft_ant.Deployment) (N : AntNm) (h : N.γg.cfgFixed = true)
    (γr γo γd γt : SID → GName) : (antTc K D N h γr γo γd γt).wa = antWa N.γ := rfl

theorem tcOf_rc (T : SrvT GF) (j : w64) (rc : RCtx GF) : (tcOf T j rc).rc = rc := rfl

theorem gprotN_antN : (↑gprotN : CoPset) ⊆ ⊤ \ ↑antN := by
  unfold gprotN antN; solve_ndisj

/-- (helper sl) The store laws' hypotheses at server `k + 1` and raft context `rc` with the deployment's hooks. -/
theorem antSlHyp (K : HK GF) (D : hraft_ant.Deployment) (N : AntNm) (h : RunNames D N.γg) (γr γo γd γt : SID → GName)
    (k : Nat) (rc : RCtx GF) (hhk : rc.hk = (antTc K D N h.2.2.2 γr γo γd γt).hk)
    (hLead : LeadAcc (antTc K D N h.2.2.2 γr γo γd γt).ac γr (γo (sidOf (W64 ((k + 1 : Nat) : Int))))
      (γd (sidOf (W64 ((k + 1 : Nat) : Int)))) rc (sidOf (W64 ((k + 1 : Nat) : Int))) (antLF N))
    (hik : (antTc K D N h.2.2.2 γr γo γd γt).ac.ids[k]? = some (sidOf (W64 ((k + 1 : Nat) : Int))))
    (hk64 : k + 1 < 2 ^ 64) (hsz : AntSizes (antTc K D N h.2.2.2 γr γo γd γt).ac)
    (hpvd : rc.pvd = !(antTc K D N h.2.2.2 γr γo γd γt).ac.cfg.preVote) :
    SlHyp (antTc K D N h.2.2.2 γr γo γd γt).ac N.γa γr (γo (sidOf (W64 ((k + 1 : Nat) : Int))))
      (γd (sidOf (W64 ((k + 1 : Nat) : Int)))) k (sidOf (W64 ((k + 1 : Nat) : Int))) (antLF N)
      (tcOf (antTc K D N h.2.2.2 γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) rc) where
  hs := sim_sync
  hL := lkC_linkSync _ N.γa rfl rfl (fun _ hp => hp)
  hE' := gprotN_antN
  hlk := rfl
  hik := hik
  hk := hk64
  hsc := rfl
  hrR := rfl
  hmir := by show rc.hk.elect.role = _; rw [hhk]; rfl
  hi := rfl
  hγ := rfl
  hsz := hsz
  hLead := hLead
  hvote := by show rc.hk.net.vote = _; rw [hhk]; rfl
  hterm := by show rc.hk.net.term = _; rw [hhk]; rfl
  hran := by show rc.hk.elect.ran = _; rw [hhk]
  har := by show rc.hk.img.ar = _; rw [hhk]
  hcl := by show rc.hk.img.cl = _; rw [hhk]
  hresp := by show rc.hk.net.resp = _; rw [hhk]; rfl
  hpvd := hpvd

/-- **The laws at server `k + 1`** (`antRcLaws` at the concrete choices), from the open ones: the boot's law at
the readiness token; from it, `rcInit` and the crash token, the role invariant and the crash token's invariant
allocated, and every other law, proved or open. -/
theorem ant_rcLawsC (HO : antOpenLaws) (K : HK GF) (D : hraft_ant.Deployment) (N : AntNm) (h : RunNames D N.γg)
    (γr γo γd γt : SID → GName) (hD : hraft_ant.wellFormed D) (hkit : D.kit = K.D) (hγK : N.γg = K.γs K.D.ns)
    (hcp : N.γg.cp = antCp) (k : Nat) (hk : k < K.D.ns) :
    antInv (antTc K D N h.2.2.2 γr γo γd γt).ac ∗ gprot.Inv N.γg ⊢
      antRcLaws (antTc K D N h.2.2.2 γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) := by
  iintro #⟨Hai, HI⟩
  have hns : D.kit.ns ≤ 255 := hD.1.ns_le
  have hkn : k < D.kit.ns := by rw [hkit]; exact hk
  have hik : (antTc K D N h.2.2.2 γr γo γd γt).ac.ids[k]? = some (sidOf (W64 ((k + 1 : Nat) : Int))) := by
    show N.γg.srvs[k]? = _
    rw [h.1]
    have := sidsUpTo_get D.kit.ns (k + 1) ⟨by omega, by omega⟩
    simpa using this
  have hk64 : k + 1 < 2 ^ 64 := by omega
  have hL : LinkSync (antTc K D N h.2.2.2 γr γo γd γt).ac :=
    lkC_linkSync _ N.γa rfl rfl (fun _ hp => hp)
  have hsz : AntSizes (antTc K D N h.2.2.2 γr γo γd γt).ac := antSizes_of _ D.kit.ns h.1 rfl hcp
  unfold antRcLaws
  iintro !> %rc %hrc
  obtain ⟨hhk, hss, hsp, hpvd⟩ := hrc
  have O := HO K D N h γr γo γd γt k rc hD hkit hγK hcp hk hhk hss hsp
  have hg1 : N.γg.g.term = 1 := by rw [h.2.1]; rfl
  iexists iprop(tokF N.γ (.ready (nameOf (sidOf (W64 ((k + 1 : Nat) : Int))))) ∗
    antRcInit γr γo γd γt (sidOf (W64 ((k + 1 : Nat) : Int))))
  have hbl : antInv (antTc K D N h.2.2.2 γr γo γd γt).ac ⊢
      bootLaw (tcOf (antTc K D N h.2.2.2 γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) rc)
        (bootP (antTc K D N h.2.2.2 γr γo γd γt).γ.g)
        ((antTc K D N h.2.2.2 γr γo γd γt).rcInit (sidOf (W64 ((k + 1 : Nat) : Int))))
        iprop(tokF N.γ (.ready (nameOf (sidOf (W64 ((k + 1 : Nat) : Int))))) ∗
          antRcInit γr γo γd γt (sidOf (W64 ((k + 1 : Nat) : Int)))) :=
    ant_bootLaw (antTc K D N h.2.2.2 γr γo γd γt).ac N.γa γr k _ hik hk64 hsz hg1
      (tcOf (antTc K D N h.2.2.2 γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) rc) rfl
      (antRcInit γr γo γd γt (sidOf (W64 ((k + 1 : Nat) : Int))))
  isplitr
  · iapply hbl
    iexact Hai
  iintro ⟨#Hrd, HrcI⟩ Hctok #Hdi
  ihave ⟨⟨Hq, Ho, Hd⟩, Htie⟩ := antRcInit_open γr γo γd γt (sidOf (W64 ((k + 1 : Nat) : Int))) $$ HrcI
  imod roleSI_init γr (γo (sidOf (W64 ((k + 1 : Nat) : Int)))) (γd (sidOf (W64 ((k + 1 : Nat) : Int)))) rc
    (sidOf (W64 ((k + 1 : Nat) : Int))) ⊤ $$ [Hq Ho Hd] with #Hsi
  · iframe Hq Ho Hd
  imod dghostVar_update (some rc.dur.pw) (γt (sidOf (W64 ((k + 1 : Nat) : Int)))) none $$ Htie with Htie
  imod dghostVar_persist (γt (sidOf (W64 ((k + 1 : Nat) : Int)))) 1 (some rc.dur.pw) $$ Htie with #Htie
  imod inv_alloc antCrN ⊤ (srvCrashTok rc) $$ [Hctok] with #Hcr
  · inext; iexact Hctok
  ihave #Hctx : antLawCtx (antTc K D N h.2.2.2 γr γo γd γt) γr γo γd γt rc (sidOf (W64 ((k + 1 : Nat) : Int))) $$ []
  · unfold antLawCtx
    isplitr; · iexact Hai
    isplitr; · iexact HI
    isplitr; · iexact Hrd
    isplitr; · iexact Hsi
    isplitr; · iexact Hcr
    iexact Hdi
  imodintro
  have hmir : rc.hk.elect.role = antMirror (antLF N) := by rw [hhk]; rfl
  have hready : rc.hk.elect.ready = fun _ => iprop(True) := by rw [hhk]
  have hdue : rc.hk.elect.due = fun _ _ _ => iprop(True) := by rw [hhk]
  have hLF : ∀ s : SState, obsArg N.γg rc.hk (sidOf (W64 ((k + 1 : Nat) : Int))) s
      (interface.mkOk RaftState.ty #stLeader) ⊢ antLF (GF := GF) N (sidOf (W64 ((k + 1 : Nat) : Int))) := by
    intro s
    rw [hhk]
    have e : obsArg N.γg (antTc K D N h.2.2.2 γr γo γd γt).hk (sidOf (W64 ((k + 1 : Nat) : Int))) s
        (interface.mkOk RaftState.ty #stLeader) ⊢
        obsArg N.γg (antNetHooks N) (sidOf (W64 ((k + 1 : Nat) : Int))) s leaderObs := .rfl
    iintro #H
    unfold antLF
    iexists s
    iapply e
    iexact H
  have hfit : ∀ (role : Str) (r : Nat), (role = follower ∨ role = candidate ∨ role = leader) →
      repFits (repOf (antSCV (antTc K D N h.2.2.2 γr γo γd γt).ac N.γa γr k (sidOf (W64 ((k + 1 : Nat) : Int))))
        (r + 1) (evRoleV role)) := by
    intro role r hr
    apply repFits_role _ _ _ (antSCV_name _ hsz N.γa γr k _ hik)
    rcases hr with rfl | rfl | rfl <;> first | decide | simp [follower, candidate, leader]
  unfold rcLaws
  isplitr
  · ipureintro
    exact ⟨antCh_respLaw rc _ (by rw [hhk]; rfl) _,
      ant_roleLaw N.γg rc _ (antLF N) hmir hready hdue hLF⟩
  ihave #Hsync := ant_syncLaw _ sim_sync hL gprotN_antN N.γa γr (γo (sidOf (W64 ((k + 1 : Nat) : Int))))
    (γd (sidOf (W64 ((k + 1 : Nat) : Int)))) k _ hik hk64 (antLF N)
    (tcOf (antTc K D N h.2.2.2 γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) rc) rfl rfl hmir rfl hsz O.lead $$ [Hai HI Hrd Hsi]
  · isplitr; · iexact Hai
    isplitr; · iexact HI
    isplitr; · iexact Hrd
    rw [tcOf_rc]
    iexact Hsi
  ihave #Hobs := ant_obsLaw _ sim_sync hL gprotN_antN N.γa γr (γo (sidOf (W64 ((k + 1 : Nat) : Int))))
    (γd (sidOf (W64 ((k + 1 : Nat) : Int)))) k _ hik hk64 (antLF N)
    (tcOf (antTc K D N h.2.2.2 γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) rc) rfl rfl rfl rfl hLF hfit O.lead hdue
    $$ [Hai HI Hrd Hsi]
  · isplitr; · iexact Hai
    isplitr; · iexact HI
    isplitr; · iexact Hrd
    rw [tcOf_rc]
    iexact Hsi
  have hnet : (tcOf (antTc K D N h.2.2.2 γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) rc).rc.hk.net =
      (tracerHooks N.γ (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ _ _ _ => iprop(True))
        (antCh D N h.2.2.2 γr γo γd γt).chan (antCh D N h.2.2.2 γr γo γd γt).tie).net := by
    show rc.hk.net = _
    rw [hhk]; rfl
  ihave #Hts := O.tnSend $$ Hctx
  ihave #Hrv := ant_rvLaw _ hL gprotN_antN N.γa γr k _ hik hk64 hsz
    (tcOf (antTc K D N h.2.2.2 γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) rc) rfl rfl _ _ _ hnet rfl $$ [Hai HI Hrd]
  · isplitr; · iexact Hai
    isplitr; · iexact HI
    iexact Hrd
  ihave #Hpv := ant_pvLaw _ hL gprotN_antN N.γa γr k _ hik hk64 hsz
    (tcOf (antTc K D N h.2.2.2 γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) rc) rfl rfl _ _ _ hnet hpvd $$ [Hai HI Hrd]
  · isplitr; · iexact Hai
    isplitr; · iexact HI
    iexact Hrd
  ihave #Htn := ant_tnLaw _ hL gprotN_antN N.γa γr k _ hik hk64 hsz
    (tcOf (antTc K D N h.2.2.2 γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) rc) rfl rfl $$ [Hai HI Hrd Hts]
  · isplitr; · iexact Hai
    isplitr; · iexact HI
    isplitr; · iexact Hrd
    iexact Hts
  ihave #Has := O.aeSend $$ Hctx
  have hns : (tcOf (antTc K D N h.2.2.2 γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) rc).rc.hk.noSnap = true := by
    show rc.hk.noSnap = _
    rw [hhk]; rfl
  ihave #Haf := O.aeFol $$ Hctx
  have hboot : ∀ c, (tcOf (antTc K D N h.2.2.2 γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) rc).rc.hk.commit.boot c ⊢
      iprop(False) := by
    intro c
    show rc.hk.commit.boot c ⊢ _
    rw [hhk]; exact .rfl
  have hn2 : 2 ≤ (antTc K D N h.2.2.2 γr γo γd γt).ac.γg.srvs.length := by
    show 2 ≤ N.γg.srvs.length
    rw [h.1, github_com.hashicorp.raft.examples.hraftnet.sidsUpTo_length]
    have := hD.2.1; omega
  ihave #Hae := ant_aeLaw _ hL gprotN_antN N.γa γr k _ hik hk64 hsz
    (tcOf (antTc K D N h.2.2.2 γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) rc) rfl rfl _ _ _ hnet hns rfl hboot hn2
    $$ [Hai HI Hrd Has Haf]
  · isplitr; · iexact Hai
    isplitr; · iexact HI
    isplitr; · iexact Hrd
    rw [tcOf_rc]
    iframe Has Haf
  ihave #Hrx := O.rx $$ Hctx
  ihave #HapF := O.appFol $$ Hctx
  ihave #Hap := ant_applyLaw _ hL gprotN_antN N.γa γr rfl rfl k _ hik hk64 hsz
    (tcOf (antTc K D N h.2.2.2 γr γo γd γt) (W64 ((k + 1 : Nat) : Int)) rc) rfl rfl rfl
    (fun j m ok rt => by show rc.hk.net.resp j m ok rt = _; rw [hhk]; rfl) hns hboot hn2 $$ [Hai HI Hrd HapF]
  · isplitr; · iexact Hai
    isplitr; · iexact HI
    isplitr; · iexact Hrd
    rw [tcOf_rc]
    iexact HapF
  have HS := antSlHyp K D N h γr γo γd γt k rc hhk O.lead hik hk64 hsz hpvd
  have hsw := ant_stWriteLaw _ N.γa γr _ _ k _ (antLF N) _ HS
  have hlw := ant_logWriteLaw _ N.γa γr _ _ k _ (antLF N) _ HS
  unfold slCtx at hsw hlw
  rw [show (antTc K D N h.2.2.2 γr γo γd γt).ac.γg = N.γg from rfl, tcOf_rc] at hsw hlw
  ihave #Hswr := O.stWrite $$ Hctx
  ihave #Hlwr := O.logWrite $$ Hctx
  ihave #Hld := O.logDel $$ Hctx
  iunfold antLawCtx at Hctx
  icases Hctx with ⟨#Hc1, #Hc2, #Hc3, #Hc4, #Hc5, #Hc6⟩
  ihave #Hsw := hsw $$ [Hswr]
  · iframe Hc1 Hc2 Hc3 Hc4 Hc5 Hc6 Hswr
  ihave #Hlw := hlw $$ [Hlwr]
  · iframe Hc1 Hc2 Hc3 Hc4 Hc5 Hc6 Hlwr
  isplitr; · iexact Hsync
  isplitr; · iexact Hobs
  isplitr; · iexact Hap
  rw [antTc_wa]
  isplitr
  · unfold txLaws
    isplitr; · iexact Hsync
    isplitr; · iexact Hae
    isplitr; · iexact Hrv
    isplitr; · iexact Hpv
    iexact Htn
  isplitr; · iexact Hrx
  isplitr; · iexact Hsw
  isplitr; · iexact Hlw
  isplitr; · iexact Hld
  rw [hhk]; simp only [antTc, antT, antHooks, tracerHooks, antCh]; iintro !>; iexact Htie

/-! ## `antSrvLaws.law` -/

end proofs

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [tsem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]

set_option maxHeartbeats 2000000 in
/-- The concrete choices made at the start's heap are those made at any machine's (they name no heap-local
state). -/
theorem antTc_heap (K : HK GF) (D : hraft_ant.Deployment) (N : AntNm) (h : N.γg.cfgFixed = true)
    (γr γo γd γt : SID → GName) (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lheap : NaHeapGS Loc val GF)
    (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF) :
    antTc (hG := heapAt Lexts Lheap Lgs Lthr Lcr) K D N h γr γo γd γt = antTc (hG := hG) K D N h γr γo γd γt := by
  with_unfolding_all rfl

end heap

/-- **`antSrvLaws.law` from the open laws**: the prover allocates the per-server role names (`antRole_alloc`),
chooses `antCh`, gives each server its first state (`ant_chInit`), and at every heap the laws (`ant_rcLawsC`). -/
theorem antSrvLaws_of (HO : antOpenLaws) : antSrvLaws.law := by
  intro GF _ _ _ _ _ hG _ _ _ _ _ K D N h hD hkit hγK hcp
  have hns : D.kit.ns ≤ 255 := hD.1.ns_le
  have hnd : N.γg.srvs.Nodup := by rw [h.1]; exact sidsUpTo_nodup _ (by omega)
  imod (antRole_alloc (GF := GF) N.γg.srvs hnd) with ⟨%M, HM⟩
  iexists antCh D N h.2.2.2 (fun i => (M i).1) (fun i => (M i).2.1) (fun i => (M i).2.2.1) (fun i => (M i).2.2.2)
  imodintro
  isplitl [HM]
  · iapply (BigSepL.bigSepL_impl (Φ := fun _ i => antRoleG (GF := GF) (M i))) $$ HM
    imodintro
    iintro %k %i %hk H
    iapply (ant_chInit D N h.2.2.2 (fun i => (M i).1) (fun i => (M i).2.1) (fun i => (M i).2.2.1) (fun i => (M i).2.2.2) i)
    unfold antRoleG
    iexact H
  isplitr
  · dsimp only [antCh]; imodintro; itrivial
  ipureintro
  intro Lexts Lheap Lgs Lthr Lcr j hj1 hj2
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h1 := ant_rcLawsC (hG := heapAt Lexts Lheap Lgs Lthr Lcr) HO K D N h (fun i => (M i).1) (fun i => (M i).2.1)
    (fun i => (M i).2.2.1) (fun i => (M i).2.2.2) hD hkit hγK hcp k (by omega)
  rw [antTc_heap K D N h.2.2.2 (fun i => (M i).1) (fun i => (M i).2.1) (fun i => (M i).2.2.1) (fun i => (M i).2.2.2) Lexts Lheap Lgs Lthr Lcr]
    at h1
  iintro ⟨#Hai, #HI, -⟩
  iapply h1
  isplitr; · iexact Hai
  iexact HI

end github_com.hashicorp.raft.examples.antithesis
end Perennial
